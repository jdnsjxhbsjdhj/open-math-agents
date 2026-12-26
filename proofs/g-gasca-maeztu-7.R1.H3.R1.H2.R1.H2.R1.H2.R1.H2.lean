import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Gasca-Maeztu for n = 7, step H2 of R1.H3.R1.H2.R1.H2.R1.H2.R1

Three sets of seven numbers other than 0, with five, four and three positive numbers and many solutions of
a*b*c = 1, each defect at most 9. At most three points are on five lines of solutions.

Outline.
* List each set with the positive numbers first, each sign class by absolute value. Two different solutions
  (i, j, m) of the positions with the same signs are not comparable. This bounds the solutions of each number by
  the longest chains in a table of possible cells.
* On a line, the order of a number a and of -1/a give the order of the other two numbers. So the possible sets of
  five solutions on a line are cliques in a table.
* A certificate splits on single cells until the bounds fail or no four sets of five cells with at most one
  common cell are left. The checker is proved correct, and the kernel runs it, in 30 pieces.
The product of the 21 numbers is not needed.

Starts from the statement by @thatoneguy006. Lemmas by @drdedge.
-/
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset
open scoped Classical
def solCount (T : ℝ → ℝ → ℝ → Prop) (B C : Finset ℝ) (a : ℝ) : ℕ := (B.filter fun b => ∃ c ∈ C, T a b c).card
def arithDefect (T : ℝ → ℝ → ℝ → Prop) (Sh : ℝ → ℝ → Prop) (A B C : Finset ℝ) : ℕ :=
  ∑ a ∈ A, (6+(if ∃ x ∈ A, Sh x a then 1 else 0)-solCount T B C a)
structure CarrierNumbers (T : ℝ → ℝ → ℝ → Prop) (Sh : ℝ → ℝ → Prop) (A B C : Finset ℝ) : Prop where
  seven : A.card = 7 ∧ B.card = 7 ∧ C.card = 7
  three : (∀ a ∈ A, 3 ≤ solCount T B C a) ∧ (∀ b ∈ B, 3 ≤ solCount T C A b) ∧ ∀ c ∈ C, 3 ≤ solCount T A B c
  nine : arithDefect T Sh A B C ≤ 9 ∧ arithDefect T Sh B C A ≤ 9 ∧ arithDefect T Sh C A B ≤ 9
end
namespace AddSeven
/-- Two solutions with increasing `a, b, c`: equal, or not comparable. -/
def fit (s t : ℕ × ℕ × ℕ) : Bool :=
  (Nat.beq s.1 t.1 && Nat.beq s.2.1 t.2.1 && Nat.beq s.2.2 t.2.2) ||
  !((Nat.ble s.1 t.1 && Nat.ble s.2.1 t.2.1 && Nat.ble s.2.2 t.2.2) ||
    (Nat.ble t.1 s.1 && Nat.ble t.2.1 s.2.1 && Nat.ble t.2.2 s.2.2))
def bits (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n+1 => bits f n + bif f n then 2^n else 0
/-- The cells that can be solutions beside `t`, as a number with 343 bits. -/
def mask (t : ℕ × ℕ × ℕ) : ℕ := bits (fun p => fit t (p/49,p/7%7,p%7)) 343
/-- The cells `(i,j,m)` with `i ≤ x`, `j ≤ y`, `m ≤ z`, as a number. -/
def box (x y z : ℕ) : ℕ :=
  Nat.mul (Nat.mul (Nat.div (2^(49*(x+1))-1) (2^49-1)) (Nat.div (2^(7*(y+1))-1) 127)) (2^(z+1)-1)
/-- `mask t`, in closed form. -/
def fast (t : ℕ × ℕ × ℕ) : ℕ :=
  2^343-1+2^(49*t.1+7*t.2.1+t.2.2+1)-box t.1 t.2.1 t.2.2-
    Nat.mul (box (6-t.1) (6-t.2.1) (6-t.2.2)) (2^(49*t.1+7*t.2.1+t.2.2))
def masks : List (ℕ × ℕ × ℕ) → ℕ
  | [] => 2^343-1
  | t :: l => Nat.land (fast t) (masks l)
/-- One step of the longest chain: `s` is the set of labels of the new cell. The zeros of `v` count the chain. -/
def step (v s : ℕ) : ℕ := Nat.mod (Nat.lor (v+Nat.land v s) (Nat.land v (127-s))) 128
def bit (v k : ℕ) : ℕ := Nat.mod (Nat.shiftRight v k) 2
def zeros (v : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => zeros v k+(1-bit v k)
def stepOk (v s : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | n+1, x, y => Nat.ble (x+(1-bit v (6-n))) (y+(1-bit (step v s) (6-n))) &&
      (Nat.beq (bit s (6-n)) 0 || Nat.ble (x+1) (y+(1-bit (step v s) (6-n)))) &&
      stepOk v s n (x+(1-bit v (6-n))) (y+(1-bit (step v s) (6-n)))
def upTo (n : ℕ) (f : ℕ → Bool) : Bool := (List.range n).all f
def lab (M i j : ℕ) : ℕ := Nat.mod (Nat.shiftRight M (49*i+7*j)) 128
def row (M i : ℕ) : ℕ :=
  zeros (step (step (step (step (step (step (step 127 (lab M i 6)) (lab M i 5)) (lab M i 4)) (lab M i 3)) (lab M i 2))
    (lab M i 1)) (lab M i 0)) 7
def okRow (r : ℕ → ℕ) : Bool :=
  Nat.ble 3 (r 0) && Nat.ble 3 (r 1) && Nat.ble 3 (r 2) && Nat.ble 3 (r 3) && Nat.ble 3 (r 4) && Nat.ble 3 (r 5) &&
  Nat.ble 3 (r 6) && Nat.ble ((6-r 0)+(6-r 1)+(6-r 2)+(6-r 3)+(6-r 4)+(6-r 5)+(6-r 6)) 9
def upTo2 (i : ℕ) : Bool := (List.range 7).all fun j => (List.range 7).all fun m => Nat.beq (fast (i,j,m)) (mask (i,j,m))
set_option maxRecDepth 100000 in
theorem fast0 : upTo2 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem fast1 : upTo2 1 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem fast2 : upTo2 2 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem fast3 : upTo2 3 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem fast4 : upTo2 4 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem fast5 : upTo2 5 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem fast6 : upTo2 6 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem step_table : (upTo 128 fun v => upTo 128 fun s => stepOk v s 7 0 0) = true := by decide +kernel
end AddSeven
namespace AddSeven
open Finset
theorem upTo_iff {n : ℕ} {f : ℕ → Bool} (h : upTo n f = true) {i : ℕ} (hi : i < n) : f i = true :=
  List.all_eq_true.mp h i (List.mem_range.mpr hi)
open scoped Classical
theorem bit_ne {v k : ℕ} : bit v k ≠ 0 ↔ v.testBit k = true := by
  have e : bit v k = v/2^k%2 := by rw [← Nat.shiftRight_eq_div_pow]; rfl
  rw [e,Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq]; omega
theorem bits_spec (f : ℕ → Bool) : ∀ n, bits f n < 2^n ∧ ∀ p < n, (bits f n).testBit p = f p := by
  intro n
  induction n with
  | zero => exact ⟨by simp [bits],fun p hp => absurd hp (by omega)⟩
  | succ n ih =>
    have e : bits f (n+1) = bits f n+bif f n then 2^n else 0 := rfl
    refine ⟨?_,fun p hp => ?_⟩
    · rw [e,pow_succ]; have := ih.1; cases f n <;> simp <;> omega
    · rcases (Nat.lt_succ_iff_lt_or_eq.mp hp) with hp | rfl
      · rw [e]; cases h : f n
        · simpa using ih.2 p hp
        · rw [cond_true,add_comm,Nat.testBit_two_pow_add_gt hp]; exact ih.2 p hp
      · rw [e]; cases h : f p
        · simpa using Nat.testBit_lt_two_pow ih.1
        · rw [cond_true,add_comm,Nat.testBit_two_pow_add_eq,Nat.testBit_lt_two_pow ih.1]; rfl
theorem fast_eq {t : ℕ × ℕ × ℕ} (h : t.1 < 7 ∧ t.2.1 < 7 ∧ t.2.2 < 7) : fast t = mask t := by
  obtain ⟨i,j,m⟩ := t
  obtain ⟨hi,hj,hm⟩ := h
  have k : upTo2 i = true := by
    simp only at hi
    interval_cases i
    exacts [fast0,fast1,fast2,fast3,fast4,fast5,fast6]
  exact Nat.beq_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp k j (List.mem_range.mpr hj)) m (List.mem_range.mpr hm))
theorem masks_spec {l : List (ℕ × ℕ × ℕ)} {i j m : ℕ} (hi : i < 7) (hj : j < 7) (hm : m < 7)
    (b : ∀ t ∈ l, t.1 < 7 ∧ t.2.1 < 7 ∧ t.2.2 < 7) (h : ∀ t ∈ l, fit t (i,j,m) = true) : (masks l).testBit (49*i+7*j+m) = true := by
  have hp : 49*i+7*j+m < 343 := by omega
  induction l with
  | nil => change (2^343-1).testBit _ = true; rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true hp
  | cons t l ih =>
    change (fast t &&& masks l).testBit _ = true
    rw [Nat.testBit_land,ih (fun t ht => b t (by simp [ht])) fun t ht => h t (by simp [ht]),Bool.and_true,
      fast_eq (b t (by simp))]
    refine ((bits_spec _ 343).2 _ hp).trans ?_
    have e : ((49*i+7*j+m)/49,(49*i+7*j+m)/7%7,(49*i+7*j+m)%7) = (i,j,m) := by
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only <;> omega
    change fit t _ = true
    rw [e]; exact h t (by simp)
theorem step_spec {v s : ℕ} (hv : v < 128) (hs : s < 128) : ∀ k < 7, zeros v (k+1) ≤ zeros (step v s) (k+1) ∧
    (bit s k ≠ 0 → zeros v k+1 ≤ zeros (step v s) (k+1)) := by
  have h := upTo_iff (upTo_iff step_table hv) hs
  simp only [stepOk,Bool.and_eq_true,Bool.or_eq_true,Nat.ble_eq,Nat.beq_eq] at h
  obtain ⟨⟨a0,b0⟩,⟨a1,b1⟩,⟨a2,b2⟩,⟨a3,b3⟩,⟨a4,b4⟩,⟨a5,b5⟩,⟨a6,b6⟩,-⟩ := h
  intro k hk
  interval_cases k <;> simp only [zeros] <;> refine ⟨by assumption,fun n => ?_⟩
  · exact b0.resolve_left n
  · exact b1.resolve_left n
  · exact b2.resolve_left n
  · exact b3.resolve_left n
  · exact b4.resolve_left n
  · exact b5.resolve_left n
  · exact b6.resolve_left n
theorem zeros_mono (v : ℕ) : Monotone (zeros v) := monotone_nat_of_le_succ fun _ => Nat.le_add_right _ _
def Holds (L : ℕ → ℕ → Prop) (v n : ℕ) : Prop := v < 128 ∧ ∀ k ≤ 7, ∀ (S : Finset ℕ) (l : ℕ → ℕ),
  (∀ j ∈ S, n ≤ j ∧ j < 7 ∧ l j < k ∧ L j (l j)) → (∀ i ∈ S, ∀ j ∈ S, i < j → l j < l i) → S.card ≤ zeros v k
theorem Holds.start (L : ℕ → ℕ → Prop) : Holds L 127 7 := by
  refine ⟨by norm_num,fun k _ S l h _ => ?_⟩
  have : S = ∅ := eq_empty_of_forall_notMem fun j hj => by have := h j hj; omega
  simp [this]
theorem Holds.next {L : ℕ → ℕ → Prop} {v n s : ℕ} (h : Holds L v (n+1)) (hs : s < 128)
    (hL : ∀ m < 7, L n m → bit s m ≠ 0) : Holds L (step v s) n := by
  refine ⟨Nat.mod_lt _ (by norm_num),fun k hk S l hS hl => ?_⟩
  by_cases hn : n ∈ S
  · obtain ⟨-,-,q,r⟩ := hS n hn
    have c := h.2 (l n) (by omega) (S.erase n) l (fun j hj => by
      obtain ⟨x,y⟩ := mem_erase.mp hj
      obtain ⟨p,p',-,p''⟩ := hS j y
      exact ⟨by omega,p',hl n hn j y (by omega),p''⟩) fun i hi j hj =>
        hl i (mem_of_mem_erase hi) j (mem_of_mem_erase hj)
    rw [card_erase_of_mem hn] at c
    have := (step_spec h.1 hs (l n) (by omega)).2 (hL _ (by omega) r)
    have := zeros_mono (step v s) (show l n+1 ≤ k by omega)
    omega
  · have c := h.2 k hk S l (fun j hj => by
      obtain ⟨p,p'⟩ := hS j hj
      exact ⟨by have : j ≠ n := fun e => hn (e ▸ hj)
                omega,p'⟩) hl
    rcases k with _ | k
    · exact c
    · exact c.trans (step_spec h.1 hs k (by omega)).1
theorem lab_spec {M i j m : ℕ} (hm : m < 7) (h : M.testBit (49*i+7*j+m) = true) : bit (lab M i j) m ≠ 0 := by
  rw [bit_ne]
  change ((M >>> (49*i+7*j))%2^7).testBit m = true
  rw [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,h]; simp [hm]
variable {a b c : ℕ → ℝ}
theorem inj_of (h : ∀ i j, i < j → j < 7 → a i < a j) {i j : ℕ} (hi : i < 7) (hj : j < 7) (e : a i = a j) : i = j := by
  rcases lt_trichotomy i j with n | n | n
  · exact absurd e (h _ _ n hj).ne
  · exact n
  · exact absurd e (h _ _ n hi).ne'
theorem okRow_of {f r : ℕ → ℕ} (h : ∀ i < 7, f i ≤ r i) (h3 : ∀ i < 7, 3 ≤ f i)
    (h9 : ∑ i ∈ range 7, (6-f i) ≤ 9) : okRow r = true := by
  simp only [sum_range_succ,sum_range_zero,zero_add] at h9
  have a0 := h 0 (by omega); have a1 := h 1 (by omega); have a2 := h 2 (by omega); have a3 := h 3 (by omega)
  have a4 := h 4 (by omega); have a5 := h 5 (by omega); have a6 := h 6 (by omega)
  have b0 := h3 0 (by omega); have b1 := h3 1 (by omega); have b2 := h3 2 (by omega); have b3 := h3 3 (by omega)
  have b4 := h3 4 (by omega); have b5 := h3 5 (by omega); have b6 := h3 6 (by omega)
  simp only [okRow,Bool.and_eq_true,Nat.ble_eq]
  refine ⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩ <;> omega
/-- SevenEach numbers in increasing order. -/
theorem sorted_seven {A : Finset ℝ} (h : A.card = 7) : ∃ f : ℕ → ℝ, (∀ i j, i < j → j < 7 → f i < f j) ∧
    (∀ x, x ∈ A ↔ ∃ j < 7, f j = x) ∧ ∀ F : ℝ → ℕ, ∑ x ∈ A, F x = ∑ i ∈ range 7, F (f i) := by
  let f : ℕ → ℝ := fun n => if x : n < 7 then A.orderEmbOfFin h ⟨n,x⟩ else 0
  have mono : ∀ i j, i < j → j < 7 → f i < f j := fun i j e hj => by
    simp only [f,dif_pos hj,dif_pos (e.trans hj)]
    exact (A.orderEmbOfFin h).strictMono (by simpa using e)
  have mem : ∀ x, x ∈ A ↔ ∃ j < 7, f j = x := fun x => by
    constructor
    · intro hx
      have : x ∈ Set.range (A.orderEmbOfFin h) := by rw [range_orderEmbOfFin]; exact hx
      obtain ⟨⟨j,hj⟩,e⟩ := this
      exact ⟨j,hj,by simp only [f,dif_pos hj]; exact e⟩
    · rintro ⟨j,hj,rfl⟩
      simp only [f,dif_pos hj]; exact orderEmbOfFin_mem _ _ _
  refine ⟨f,mono,mem,fun F => ?_⟩
  symm
  refine sum_bij (fun i _ => f i) (fun i hi => (mem _).mpr ⟨i,mem_range.mp hi,rfl⟩) (fun i hi j hj e =>
    inj_of mono (mem_range.mp hi) (mem_range.mp hj) e) (fun x hx => ?_) fun _ _ => rfl
  obtain ⟨j,hj,e⟩ := (mem x).mp hx
  exact ⟨j,mem_range.mpr hj,e⟩
end AddSeven
namespace AddSeven
open Finset
open scoped Classical
variable {a b c : ℕ → ℝ}
variable {x y z : ℕ → ℝ}
end AddSeven
/-- The conclusion of `MulClaim` for three given sets. -/
def MulFor (A B C : Finset ℝ) : Prop := ∀ Q : Finset (ℝ × ℝ), (∀ p ∈ Q, p.1 ≠ 0 ∧ p.2 ≠ 0 ∧
  5 ≤ ((A ×ˢ B).filter fun t => (∃ c ∈ C, t.1*t.2*c = 1) ∧ t.1*t.2+t.1*p.2+p.1 = 0).card) → Q.card ≤ 3
open Finset
open scoped Classical
/-- The positive and the other elements. -/
noncomputable def posPart (A : Finset ℝ) : Finset ℝ := A.filter (0 < ·)
/-- The signs of the numbers in a solution. -/
theorem sol_signs {a b c : ℝ} (h : a*b*c = 1) : (0 < a ∧ 0 < b ∧ 0 < c) ∨ (0 < a ∧ b < 0 ∧ c < 0) ∨
    (a < 0 ∧ 0 < b ∧ c < 0) ∨ (a < 0 ∧ b < 0 ∧ 0 < c) := by
  have a0 : a ≠ 0 := by rintro rfl; simp at h
  have b0 : b ≠ 0 := by rintro rfl; simp at h
  have c0 : c ≠ 0 := by rintro rfl; simp at h
  rcases lt_or_gt_of_ne a0 with x | x <;> rcases lt_or_gt_of_ne b0 with y | y <;> rcases lt_or_gt_of_ne c0 with z | z
  · have := mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg x y) z; linarith
  · simp [x,y,z]
  · simp [x,y,z]
  · have := mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos x y) z; linarith
  · simp [x,y,z]
  · have := mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg x y) z; linarith
  · have := mul_neg_of_pos_of_neg (mul_pos x y) z; linarith
  · simp [x,y,z]
/-- The conditions of `CarrierNumbers` without the shift. -/
abbrev PlainNumbers (A B C : Finset ℝ) : Prop :=
  CarrierNumbers (fun a b c => a*b*c = 1) (fun _ _ => False) A B C
theorem CarrierNumbers.plain {T : ℝ → ℝ → ℝ → Prop} {Sh : ℝ → ℝ → Prop} {A B C : Finset ℝ}
    (H : CarrierNumbers T Sh A B C) : CarrierNumbers T (fun _ _ => False) A B C := by
  have w : ∀ X Y Z : Finset ℝ, arithDefect T (fun _ _ => False) X Y Z ≤ arithDefect T Sh X Y Z := fun X Y Z =>
    sum_le_sum fun a _ => by simp only [and_false,exists_false,if_false]; omega
  exact ⟨H.seven,H.three,(w _ _ _).trans H.nine.1,(w _ _ _).trans H.nine.2.1,(w _ _ _).trans H.nine.2.2⟩
namespace MixSeven
open AddSeven
/-- The number with position `i` is positive. -/
def cls (p i : ℕ) : Bool := Nat.blt i p
/-- Order of the numbers, and of the numbers `-1/a`. -/
def ra (p i : ℕ) : ℕ := bif cls p i then 7-p+i else 6-i
def ka (p i : ℕ) : ℕ := bif cls p i then i else p+(6-i)
structure Dat where
  p : ℕ
  q : ℕ
  r : ℕ
  nb : List ℕ
  hf : List ℕ
  bs : List ℕ
  tb : List ℕ
def Dat.fst (D : Dat) : ℕ → ℕ | 0 => D.p | 1 => D.q | _ => D.r
def Dat.snd (D : Dat) : ℕ → ℕ | 0 => D.q | 1 => D.r | _ => D.p
def Dat.thd (D : Dat) : ℕ → ℕ | 0 => D.r | 1 => D.p | _ => D.q
/-- The cells in another class than `(x,y)`. -/
def nbS (p q : ℕ) (x y : Bool) (n : ℕ) : Bool := !((cls p (n/49) == x) && (cls q (n/7%7) == y))
/-- The cells whose second number is in class `x`. -/
def hfS (q : ℕ) (x : Bool) (n : ℕ) : Bool := cls q (n/7%7) == x
/-- The cells with a positive product. -/
def bsS (p q r n : ℕ) : Bool := (cls p (n/49) ^^ (cls q (n/7%7) ^^ cls r (n%7)))
/-- Cells before and after a position in one of the orders. -/
def upS (f c : ℕ → ℕ) (i n : ℕ) : Bool := Nat.blt (f i) (f (c n))
def dnS (f c : ℕ → ℕ) (i n : ℕ) : Bool := Nat.blt (f (c n)) (f i)
def Dat.nbT (D : Dat) : List ℕ := (List.range 12).map fun k =>
  bits (nbS (D.fst (k/4)) (D.snd (k/4)) (Nat.beq (k/2%2) 1) (Nat.beq (k%2) 1)) 343
def Dat.hfT (D : Dat) : List ℕ := (List.range 6).map fun k => bits (hfS (D.snd (k/2)) (Nat.beq (k%2) 1)) 343
def Dat.bsT (D : Dat) : List ℕ := (List.range 3).map fun o => bits (bsS (D.fst o) (D.snd o) (D.thd o)) 343
def Dat.tbF (D : Dat) (k i : ℕ) : ℕ → Bool :=
  match k with
  | 0 => upS (ka D.p) (·/49) i | 1 => dnS (ka D.p) (·/49) i
  | 2 => upS (ra D.q) (·/7%7) i | 3 => dnS (ra D.q) (·/7%7) i
  | 4 => upS (ra D.p) (·/49) i | 5 => dnS (ra D.p) (·/49) i
  | 6 => upS (ka D.r) (·%7) i | _ => dnS (ka D.r) (·%7) i
def Dat.tbT (D : Dat) : List ℕ := (List.range 56).map fun k => bits (D.tbF (k/7) (k%7)) 343
/-- The cells that can be solutions beside cell `n`, in cyclic order `o`. -/
def Dat.mk1 (D : Dat) (o i j m : ℕ) : ℕ := Nat.lor (fast (i,j,m))
  (D.nb.getD (4*o+2*(bif cls (D.fst o) i then 1 else 0)+(bif cls (D.snd o) j then 1 else 0)) 0)
/-- The counts of a state in cyclic order `o` are large enough. -/
def Dat.okS (D : Dat) (o M : ℕ) : Bool := okRow fun i =>
  row (Nat.land M (D.hf.getD (2*o) 0)) i+row (Nat.land M (D.hf.getD (2*o+1) 0)) i
def del (M i j m : ℕ) : ℕ := Nat.land M (Nat.sub (2^343) (Nat.add (2^(49*i+7*j+m)) 1))
/-- The cells that can be on a line of type `(s,t)` with cell `n`. -/
def Dat.nbr (D : Dat) (s t : ℕ) (n : ℕ) : ℕ :=
  Nat.land (Nat.lor (Nat.land (D.tb.getD (n/49) 0) (D.tb.getD (14+7*s+n/7%7) 0))
      (Nat.land (D.tb.getD (7+n/49) 0) (D.tb.getD (21-7*s+n/7%7) 0)))
    (Nat.lor (Nat.land (D.tb.getD (28+n/49) 0) (D.tb.getD (42+7*t+n%7) 0))
      (Nat.land (D.tb.getD (35+n/49) 0) (D.tb.getD (49-7*t+n%7) 0)))
/-- At most one common cell. -/
def sep (x y : ℕ) : Bool := Nat.beq (Nat.land (Nat.land x y) (Nat.sub (Nat.land x y) 1)) 0
/-- `g` holds for the members after `x` that are separate from `x`, for each member `x`. -/
def each (g : List ℕ → Bool) : List ℕ → Bool
  | [] => true
  | x :: l => each g l && g (l.filter (sep x))
/-- No `k` members are pairwise separate. -/
def indep : ℕ → List ℕ → Bool
  | 0 => fun _ => false
  | k+1 => each (indep k)
/-- The state after cell `(i,j,m)` is forced or removed. -/
def Dat.yes (D : Dat) (i j m : ℕ) (M : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (Nat.land M.1 (D.mk1 0 i j m),Nat.land M.2.1 (D.mk1 1 j m i),Nat.land M.2.2 (D.mk1 2 m i j))
def no (i j m : ℕ) (M : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ := (del M.1 i j m,del M.2.1 j m i,del M.2.2 m i j)
def Dat.ok (D : Dat) (o : ℕ) (M : ℕ × ℕ × ℕ) : Bool :=
  match o with | 0 => D.okS 0 M.1 | 1 => D.okS 1 M.2.1 | _ => D.okS 2 M.2.2
/-- Equal states. -/
def same (M N : ℕ × ℕ × ℕ) : Bool := Nat.beq M.1 N.1 && Nat.beq M.2.1 N.2.1 && Nat.beq M.2.2 N.2.2
end MixSeven
namespace MixSeven
open AddSeven Finset
open scoped Classical
/-- Positive numbers at the positions below `p`, then negative ones; absolute values increase in each class. -/
structure Ord (p : ℕ) (a : ℕ → ℝ) : Prop where
  pos : ∀ i < 7, i < p → 0 < a i
  neg : ∀ i < 7, p ≤ i → a i < 0
  mono : ∀ i j, i < j → j < 7 → (j < p ∨ p ≤ i) → |a i| < |a j|
variable {p q r : ℕ} {a b c : ℕ → ℝ}
theorem cls_iff {p i : ℕ} : cls p i = true ↔ i < p := by simp [cls,Nat.blt_eq]
theorem Ord.ne (h : Ord p a) {i : ℕ} (hi : i < 7) : a i ≠ 0 := by
  rcases lt_or_ge i p with x | x
  · exact (h.pos i hi x).ne'
  · exact (h.neg i hi x).ne
theorem Ord.lt (h : Ord p a) {i j : ℕ} (hi : i < 7) (k : i < p ↔ j < p) (e : |a i| < |a j|) : i < j := by
  by_contra n
  rcases Nat.lt_or_eq_of_le (not_lt.mp n) with n | rfl
  · have := h.mono j i n hi (by omega); linarith
  · exact lt_irrefl _ e
theorem Ord.le (h : Ord p a) {i j : ℕ} (hj : j < 7) (k : i < p ↔ j < p) (e : i ≤ j) : |a i| ≤ |a j| := by
  rcases Nat.lt_or_eq_of_le e with n | rfl
  · exact (h.mono i j n hj (by omega)).le
  · exact le_rfl
theorem Ord.same (h : Ord p a) {i j : ℕ} (hi : i < 7) (hj : j < 7) (e : 0 < a i ↔ 0 < a j) : i < p ↔ j < p := by
  constructor <;> intro k <;> by_contra n
  · have := h.neg j hj (by omega); have := e.mp (h.pos i hi k); linarith
  · have := h.neg i hi (by omega); have := e.mpr (h.pos j hj k); linarith
theorem Ord.inj (h : Ord p a) {i j : ℕ} (hi : i < 7) (hj : j < 7) (e : a i = a j) : i = j := by
  have s := h.same hi hj (by rw [e])
  rcases lt_trichotomy i j with n | n | n
  · have := h.mono i j n hj (by omega); rw [e] at this; exact absurd this (lt_irrefl _)
  · exact n
  · have := h.mono j i n hi (by omega); rw [e] at this; exact absurd this (lt_irrefl _)
/-- `ra` is the order of the numbers. -/
theorem Ord.ra_lt (h : Ord p a) {i j : ℕ} (hi : i < 7) (hj : j < 7) (e : a i < a j) : ra p i < ra p j := by
  have ci : cls p i = decide (i < p) := by rw [Bool.eq_iff_iff,cls_iff,decide_eq_true_eq]
  have cj : cls p j = decide (j < p) := by rw [Bool.eq_iff_iff,cls_iff,decide_eq_true_eq]
  unfold ra; rw [ci,cj]
  by_cases x : i < p <;> by_cases y : j < p <;> simp only [x,y,decide_true,decide_false,cond_true,cond_false]
  · have := h.lt (j := j) hi (by tauto) (by rwa [abs_of_pos (h.pos i hi x),abs_of_pos (h.pos j hj y)]); omega
  · have := h.pos i hi x; have := h.neg j hj (by omega); linarith
  · omega
  · have := h.lt hj (by tauto) (show |a j| < |a i| by
      rw [abs_of_neg (h.neg i hi (by omega)),abs_of_neg (h.neg j hj (by omega))]; linarith)
    omega
/-- `ka` is the order of the numbers `-1/a`. -/
theorem Ord.ka_lt (h : Ord p a) {i j : ℕ} (hi : i < 7) (hj : j < 7) (e : (a j)⁻¹ < (a i)⁻¹) : ka p i < ka p j := by
  have ci : cls p i = decide (i < p) := by rw [Bool.eq_iff_iff,cls_iff,decide_eq_true_eq]
  have cj : cls p j = decide (j < p) := by rw [Bool.eq_iff_iff,cls_iff,decide_eq_true_eq]
  unfold ka; rw [ci,cj]
  by_cases x : i < p <;> by_cases y : j < p <;> simp only [x,y,decide_true,decide_false,cond_true,cond_false]
  · refine h.lt hi (by tauto) ?_
    rw [abs_of_pos (h.pos i hi x),abs_of_pos (h.pos j hj y)]
    exact (inv_lt_inv₀ (h.pos j hj y) (h.pos i hi x)).mp e
  · omega
  · have := inv_pos.mpr (h.pos j hj y); have := inv_lt_zero.mpr (h.neg i hi (by omega)); linarith
  · have := h.lt hj (by tauto) (show |a j| < |a i| by
      rw [abs_of_neg (h.neg i hi (by omega)),abs_of_neg (h.neg j hj (by omega))]
      have := (inv_lt_inv_of_neg (h.neg j hj (by omega)) (h.neg i hi (by omega))).mp e
      linarith)
    omega
def HasM (a b c : ℕ → ℝ) (i j : ℕ) : Prop := ∃ m < 7, a i*b j*c m = 1
noncomputable def cntM (a b c : ℕ → ℝ) (i : ℕ) : ℕ := ((range 7).filter (HasM a b c i)).card
/-- Three lists of seven numbers with signs, with the conditions on the numbers of solutions. -/
structure Mix (p q r : ℕ) (a b c : ℕ → ℝ) : Prop where
  oa : Ord p a
  ob : Ord q b
  oc : Ord r c
  ra : (∀ i < 7, 3 ≤ cntM a b c i) ∧ ∑ i ∈ range 7, (6-cntM a b c i) ≤ 9
  rb : (∀ i < 7, 3 ≤ cntM b c a i) ∧ ∑ i ∈ range 7, (6-cntM b c a i) ≤ 9
  rc : (∀ i < 7, 3 ≤ cntM c a b i) ∧ ∑ i ∈ range 7, (6-cntM c a b i) ≤ 9
theorem Mix.turn (h : Mix p q r a b c) : Mix q r p b c a := ⟨h.ob,h.oc,h.oa,h.rb,h.rc,h.ra⟩
/-- `M` contains all solutions. -/
def GoodM (a b c : ℕ → ℝ) (M : ℕ) : Prop :=
  ∀ i j m, i < 7 → j < 7 → m < 7 → a i*b j*c m = 1 → M.testBit (49*i+7*j+m) = true
def HasP (P : ℕ → ℕ → Prop) (j : ℕ) : Prop := ∃ m < 7, P j m
/-- Solutions with decreasing last position: their number is at most the longest chain. -/
theorem chain {M i : ℕ} {P : ℕ → ℕ → Prop} (hP : ∀ j < 7, ∀ m < 7, P j m → M.testBit (49*i+7*j+m) = true)
    (anti : ∀ j < 7, ∀ m < 7, ∀ j' < 7, ∀ m' < 7, P j m → P j' m' → j < j' → m' < m) :
    ((range 7).filter (HasP P)).card ≤ row M i := by
  have hs : ∀ j, lab M i j < 128 := fun j => Nat.mod_lt _ (by norm_num)
  have n : ∀ j < 7, ∀ m < 7, P j m → bit (lab M i j) m ≠ 0 := fun j hj m hm e => lab_spec hm (hP j hj m hm e)
  have H := ((((((((Holds.start fun j m => P j m).next (hs 6) (n 6 (by omega))).next (hs 5)
    (n 5 (by omega))).next (hs 4) (n 4 (by omega))).next (hs 3) (n 3 (by omega))).next (hs 2) (n 2 (by omega))).next
    (hs 1) (n 1 (by omega))).next (hs 0) (n 0 (by omega))).2 7 le_rfl
  let l : ℕ → ℕ := fun j => if x : HasP P j then x.choose else 0
  have hl : ∀ j ∈ (range 7).filter (HasP P), l j < 7 ∧ P j (l j) := by
    intro j hj
    have x := (mem_filter.mp hj).2
    simp only [l,dif_pos x]; exact x.choose_spec
  refine H _ l (fun j hj => ⟨Nat.zero_le _,mem_range.mp (mem_filter.mp hj).1,hl j hj⟩) fun j hj k hk e => ?_
  exact anti j (mem_range.mp (mem_filter.mp hj).1) _ (hl j hj).1 k (mem_range.mp (mem_filter.mp hk).1) _
    (hl k hk).1 (hl j hj).2 (hl k hk).2 e
theorem getD_map (f : ℕ → ℕ) {n k : ℕ} (h : k < n) : ((List.range n).map f).getD k 0 = f k := by
  simp [List.getD,h]
/-- A cell as a number. -/
theorem cell_parts {i j m : ℕ} (hj : j < 7) (hm : m < 7) :
    (49*i+7*j+m)/49 = i ∧ (49*i+7*j+m)/7%7 = j ∧ (49*i+7*j+m)%7 = m := by omega
/-- The tables of `D` are right. -/
structure Dat.Right (D : Dat) : Prop where
  nb : D.nb = D.nbT
  hf : D.hf = D.hfT
  bs : D.bs = D.bsT
  tb : D.tb = D.tbT
  le : D.p ≤ 7 ∧ D.q ≤ 7 ∧ D.r ≤ 7
/-- The counts of the solutions in cyclic order `o` pass the test. -/
theorem okS_of {D : Dat} (R : D.Right) {o M : ℕ} (ho : o < 3) (h : Mix (D.fst o) (D.snd o) (D.thd o) a b c)
    (hM : GoodM a b c M) : D.okS o M = true := by
  refine okRow_of (f := cntM a b c) (fun i hi => ?_) h.ra.1 h.ra.2
  have half : ∀ x : Bool, ∀ k < 6, D.snd (k/2) = D.snd o → Nat.beq (k%2) 1 = x →
      ((range 7).filter (HasP fun j m => cls (D.snd o) j = x ∧ a i*b j*c m = 1)).card ≤
        row (Nat.land M (D.hf.getD k 0)) i := by
    intro x k hk e f
    refine chain (fun j hj m hm t => ?_) fun j hj m hm j' hj' m' hm' s t l => ?_
    · change (M &&& _).testBit _ = true
      rw [Nat.testBit_land,hM i j m hi hj hm t.2,R.hf,Dat.hfT,getD_map _ hk,(bits_spec _ 343).2 _ (by omega),e,f]
      simp only [hfS,(cell_parts hj hm).2.1,t.1]; simp
    · have cl : j < D.snd o ↔ j' < D.snd o := by rw [← cls_iff,← cls_iff,s.1,t.1]
      have B := h.ob.mono j j' l hj' (by omega)
      have ea := abs_pos.mpr (h.oa.ne hi)
      have pb := abs_pos.mpr (h.ob.ne hj)
      have pc := abs_pos.mpr (h.oc.ne hm')
      have e1 : |a i| * |b j| * |c m| = 1 := by rw [← abs_mul,← abs_mul,s.2,abs_one]
      have e2 : |a i| * |b j'| * |c m'| = 1 := by rw [← abs_mul,← abs_mul,t.2,abs_one]
      have C : |c m'| < |c m| := by
        by_contra n
        have h1 := mul_le_mul_of_nonneg_left (not_lt.mp n) (mul_pos ea pb).le
        have h2 := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left B ea) pc
        linarith
      refine h.oc.lt hm' (h.oc.same hm' hm ?_) C
      -- the signs of the last numbers agree
      have sb : 0 < b j ↔ 0 < b j' := by
        by_cases k : j < D.snd o
        · exact ⟨fun _ => h.ob.pos j' hj' (cl.mp k),fun _ => h.ob.pos j hj k⟩
        · have x := h.ob.neg j hj (by omega); have y := h.ob.neg j' hj' (by omega)
          exact ⟨fun z => by linarith,fun z => by linarith⟩
      have g1 := sol_signs s.2; have g2 := sol_signs t.2
      constructor <;> intro z
      · rcases g1 with ⟨x,y,w⟩ | ⟨x,y,w⟩ | ⟨x,y,w⟩ | ⟨x,y,w⟩ <;> rcases g2 with ⟨x',y',w'⟩ | ⟨x',y',w'⟩ | ⟨x',y',w'⟩ | ⟨x',y',w'⟩ <;>
          first | exact w | linarith | (have := sb.mp y; linarith) | (have := sb.mpr y'; linarith)
      · rcases g1 with ⟨x,y,w⟩ | ⟨x,y,w⟩ | ⟨x,y,w⟩ | ⟨x,y,w⟩ <;> rcases g2 with ⟨x',y',w'⟩ | ⟨x',y',w'⟩ | ⟨x',y',w'⟩ | ⟨x',y',w'⟩ <;>
          first | exact w' | linarith | (have := sb.mp y; linarith) | (have := sb.mpr y'; linarith)
  have h0 := half false (2*o) (by omega) (by congr 1; omega) (by rw [Nat.mul_mod_right]; rfl)
  have h1 := half true (2*o+1) (by omega) (by congr 1; omega) (by rw [Nat.mul_add_mod]; rfl)
  refine le_trans ?_ (add_le_add h0 h1)
  refine (card_le_card fun j hj => ?_).trans (card_union_le _ _)
  obtain ⟨x,m,hm,e⟩ := mem_filter.mp hj
  cases k : cls (D.snd o) j
  · exact mem_union_left _ (mem_filter.mpr ⟨x,m,hm,k,e⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨x,m,hm,k,e⟩)
theorem GoodM.land {M N : ℕ} (h : GoodM a b c M) (k : GoodM a b c N) : GoodM a b c (Nat.land M N) := by
  intro i j m hi hj hm e
  change (M &&& N).testBit _ = true
  rw [Nat.testBit_land,h i j m hi hj hm e,k i j m hi hj hm e]; rfl
/-- Two solutions in one class are not comparable. -/
theorem Mix.fits (h : Mix p q r a b c) {i j m i' j' m' : ℕ} (hi : i < 7) (hj : j < 7) (hm : m < 7) (hi' : i' < 7)
    (hj' : j' < 7) (hm' : m' < 7) (e : a i*b j*c m = 1) (e' : a i'*b j'*c m' = 1) (ci : i < p ↔ i' < p)
    (cj : j < q ↔ j' < q) : fit (i,j,m) (i',j',m') = true := by
  have sg : ∀ {t : ℕ} {f : ℕ → ℝ} {x y : ℕ}, Ord t f → x < 7 → y < 7 → (x < t ↔ y < t) → (0 < f x ↔ 0 < f y) := by
    intro t f x y o hx hy k
    by_cases z : x < t
    · exact ⟨fun _ => o.pos y hy (k.mp z),fun _ => o.pos x hx z⟩
    · have := o.neg x hx (by omega); have := o.neg y hy (by omega)
      exact ⟨fun _ => by linarith,fun _ => by linarith⟩
  have sa := sg h.oa hi hi' ci
  have sb := sg h.ob hj hj' cj
  have sc : 0 < c m ↔ 0 < c m' := by
    have x : 0 < a i*b j ↔ 0 < c m := ⟨fun k => (mul_pos_iff_of_pos_left k).mp (by rw [e]; norm_num),
      fun k => (mul_pos_iff_of_pos_right k).mp (by rw [e]; norm_num)⟩
    have y : 0 < a i'*b j' ↔ 0 < c m' := ⟨fun k => (mul_pos_iff_of_pos_left k).mp (by rw [e']; norm_num),
      fun k => (mul_pos_iff_of_pos_right k).mp (by rw [e']; norm_num)⟩
    rw [← x,← y,mul_pos_iff,mul_pos_iff]
    have n1 := h.oa.ne hi; have n2 := h.ob.ne hj; have n3 := h.oa.ne hi'; have n4 := h.ob.ne hj'
    have t1 : a i < 0 ↔ ¬0 < a i := ⟨fun k => not_lt.mpr k.le,fun k => lt_of_le_of_ne (not_lt.mp k) n1⟩
    have t2 : b j < 0 ↔ ¬0 < b j := ⟨fun k => not_lt.mpr k.le,fun k => lt_of_le_of_ne (not_lt.mp k) n2⟩
    have t3 : a i' < 0 ↔ ¬0 < a i' := ⟨fun k => not_lt.mpr k.le,fun k => lt_of_le_of_ne (not_lt.mp k) n3⟩
    have t4 : b j' < 0 ↔ ¬0 < b j' := ⟨fun k => not_lt.mpr k.le,fun k => lt_of_le_of_ne (not_lt.mp k) n4⟩
    rw [t1,t2,t3,t4,sa,sb]
  have cm := h.oc.same hm hm' sc
  have E : |a i| * |b j| * |c m| = 1 := by rw [← abs_mul,← abs_mul,e,abs_one]
  have E' : |a i'| * |b j'| * |c m'| = 1 := by rw [← abs_mul,← abs_mul,e',abs_one]
  have pa := abs_pos.mpr (h.oa.ne hi); have pb := abs_pos.mpr (h.ob.ne hj); have pc := abs_pos.mpr (h.oc.ne hm)
  have pa' := abs_pos.mpr (h.oa.ne hi'); have pb' := abs_pos.mpr (h.ob.ne hj'); have pc' := abs_pos.mpr (h.oc.ne hm')
  -- comparable solutions are equal
  have key : ∀ {x y z x' y' z' : ℝ}, 0 < x → 0 < y → 0 < z → 0 < x' → 0 < y' → 0 < z' → x*y*z = 1 → x'*y'*z' = 1 →
      x ≤ x' → y ≤ y' → z ≤ z' → ¬(x < x' ∨ y < y' ∨ z < z') := by
    intro x y z x' y' z' px py pz px' py' pz' e e' h1 h2 h3 n
    have m1 : x*y ≤ x'*y' := mul_le_mul h1 h2 py.le px'.le
    rcases n with n | n | n
    · have := mul_lt_mul_of_pos_right (lt_of_lt_of_le (mul_lt_mul_of_pos_right n py) (mul_le_mul_of_nonneg_left h2 px'.le)) pz
      have := mul_le_mul_of_nonneg_left h3 (mul_pos px' py').le
      linarith
    · have := mul_lt_mul_of_pos_right (lt_of_le_of_lt (mul_le_mul_of_nonneg_right h1 py.le) (mul_lt_mul_of_pos_left n px')) pz
      have := mul_le_mul_of_nonneg_left h3 (mul_pos px' py').le
      linarith
    · have := mul_le_mul_of_nonneg_right m1 pz.le
      have := mul_lt_mul_of_pos_left n (mul_pos px' py')
      linarith
  have strict : ∀ {t : ℕ} {f : ℕ → ℝ} {x y : ℕ}, Ord t f → y < 7 → (x < t ↔ y < t) → x ≤ y → x ≠ y → |f x| < |f y| :=
    fun {t f x y} o hy k l n => o.mono x y (lt_of_le_of_ne l n) hy (by omega)
  by_cases eq : i = i' ∧ j = j' ∧ m = m'
  · obtain ⟨rfl,rfl,rfl⟩ := eq; simp [AddSeven.fit]
  have x : ¬(i ≤ i' ∧ j ≤ j' ∧ m ≤ m') := fun ⟨u,v,w⟩ =>
    key pa pb pc pa' pb' pc' E E' (h.oa.le hi' ci u) (h.ob.le hj' cj v) (h.oc.le hm' cm w) (by
      by_cases n1 : i = i'
      · by_cases n2 : j = j'
        · exact Or.inr (Or.inr (strict h.oc hm' cm w fun n3 => eq ⟨n1,n2,n3⟩))
        · exact Or.inr (Or.inl (strict h.ob hj' cj v n2))
      · exact Or.inl (strict h.oa hi' ci u n1))
  have y : ¬(i' ≤ i ∧ j' ≤ j ∧ m' ≤ m) := fun ⟨u,v,w⟩ =>
    key pa' pb' pc' pa pb pc E' E (h.oa.le hi ci.symm u) (h.ob.le hj cj.symm v) (h.oc.le hm cm.symm w) (by
      by_cases n1 : i' = i
      · by_cases n2 : j' = j
        · exact Or.inr (Or.inr (strict h.oc hm cm.symm w fun n3 => eq ⟨n1.symm,n2.symm,n3.symm⟩))
        · exact Or.inr (Or.inl (strict h.ob hj cj.symm v n2))
      · exact Or.inl (strict h.oa hi ci.symm u n1))
  simp only [AddSeven.fit,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,← Bool.not_eq_true]
  exact Or.inr fun n => n.elim (fun k => x ⟨k.1.1,k.1.2,k.2⟩) fun k => y ⟨k.1.1,k.1.2,k.2⟩
/-- The cells that a solution leaves. -/
theorem mk1_good {D : Dat} (R : D.Right) {o i j m : ℕ} (ho : o < 3) (h : Mix (D.fst o) (D.snd o) (D.thd o) a b c)
    (hi : i < 7) (hj : j < 7) (hm : m < 7) (e : a i*b j*c m = 1) : GoodM a b c (D.mk1 o i j m) := by
  intro i' j' m' hi' hj' hm' e'
  change (fast (i,j,m) ||| _).testBit _ = true
  rw [Nat.testBit_lor,Bool.or_eq_true]
  have hp : 49*i'+7*j'+m' < 343 := by omega
  obtain ⟨p1,p2,p3⟩ := cell_parts (i := i') hj' hm'
  by_cases k : (i < D.fst o ↔ i' < D.fst o) ∧ (j < D.snd o ↔ j' < D.snd o)
  · left
    rw [fast_eq ⟨hi,hj,hm⟩]
    refine ((bits_spec _ 343).2 _ hp).trans ?_
    simp only [p1,p2,p3]
    exact h.fits hi hj hm hi' hj' hm' e e' k.1 k.2
  · right
    have b1 : ∀ x : Bool, (bif x then 1 else 0) < 2 := fun x => by cases x <;> decide
    have b2 : ∀ x : Bool, Nat.beq (bif x then 1 else 0) 1 = x := fun x => by cases x <;> decide
    generalize u : (bif cls (D.fst o) i then 1 else 0) = s
    generalize v : (bif cls (D.snd o) j then 1 else 0) = t
    have hs : s < 2 := u ▸ b1 _
    have ht : t < 2 := v ▸ b1 _
    have es : Nat.beq s 1 = cls (D.fst o) i := u ▸ b2 _
    have et : Nat.beq t 1 = cls (D.snd o) j := v ▸ b2 _
    rw [R.nb,Dat.nbT,getD_map _ (by omega),(bits_spec _ 343).2 _ hp,show (4*o+2*s+t)/4 = o by omega,
      show (4*o+2*s+t)/2%2 = s by omega,show (4*o+2*s+t)%2 = t by omega,es,et]
    simp only [nbS,p1,p2,Bool.not_eq_true',← Bool.not_eq_true,Bool.and_eq_true,beq_iff_eq]
    rintro ⟨x,y⟩
    exact k ⟨by rw [← cls_iff,← cls_iff,x],by rw [← cls_iff,← cls_iff,y]⟩
theorem del_good {M i j m : ℕ} (hM : GoodM a b c M) (hi : i < 7) (hj : j < 7) (hm : m < 7) (n : a i*b j*c m ≠ 1) :
    GoodM a b c (del M i j m) := by
  refine hM.land fun i' j' m' hi' hj' hm' e' => ?_
  have hp : 49*i'+7*j'+m' < 343 := by omega
  change (2^343-(2^(49*i+7*j+m)+1)).testBit _ = true
  rw [Nat.testBit_two_pow_sub_succ (Nat.pow_lt_pow_right (by norm_num) (by omega)),Nat.testBit_two_pow]
  simp only [hp,decide_true,Bool.true_and,Bool.not_eq_true',decide_eq_false_iff_not]
  intro f
  obtain ⟨rfl,rfl,rfl⟩ : i = i' ∧ j = j' ∧ m = m' := by omega
  exact n e'
end MixSeven
namespace MixSeven
open AddSeven Finset
open scoped Classical
variable {p q r : ℕ} {a b c : ℕ → ℝ}
/-- Cell `n` is a solution on the line `(u,v)`. -/
def OnL (a b c : ℕ → ℝ) (u v : ℝ) (n : ℕ) : Prop :=
  a (n/49)*b (n/7%7)*c (n%7) = 1 ∧ a (n/49)*b (n/7%7)+a (n/49)*v+u = 0
theorem tb_get {D : Dat} (R : D.Right) {k i e n : ℕ} (hk : k < 8) (hi : i < 7) (he : e = 7*k+i) (hn : n < 343)
    (h : D.tbF k i n = true) : (D.tb.getD e 0).testBit n = true := by
  rw [R.tb,Dat.tbT,getD_map _ (by omega),(bits_spec _ 343).2 _ hn,show e/7 = k by omega,show e%7 = i by omega,h]
theorem nbr_of {D : Dat} (R : D.Right) (h : Mix D.p D.q D.r a b c) {u v : ℝ} (u0 : u ≠ 0) (v0 : v ≠ 0) {n n' : ℕ}
    (hn : n < 343) (hn' : n' < 343) (o : OnL a b c u v n) (o' : OnL a b c u v n') (ne : n ≠ n') :
    (D.nbr (if 0 < u then 0 else 1) (if 0 < v then 0 else 1) n).testBit n' = true := by
  obtain ⟨e,l⟩ := o
  obtain ⟨e',l'⟩ := o'
  have hi : n/49 < 7 := by omega
  have hj : n/7%7 < 7 := by omega
  have hm : n%7 < 7 := by omega
  have hi' : n'/49 < 7 := by omega
  have hj' : n'/7%7 < 7 := by omega
  have hm' : n'%7 < 7 := by omega
  have a0 := h.oa.ne hi; have a0' := h.oa.ne hi'
  have c0 := h.oc.ne hm; have c0' := h.oc.ne hm'
  have B : b (n'/7%7)-b (n/7%7) = u*((a (n/49))⁻¹-(a (n'/49))⁻¹) := by
    have x : b (n/7%7) = -v-u*(a (n/49))⁻¹ := by field_simp; linarith
    have y : b (n'/7%7) = -v-u*(a (n'/49))⁻¹ := by field_simp; linarith
    rw [x,y]; ring
  have C : (c (n%7))⁻¹-(c (n'%7))⁻¹ = v*(a (n'/49)-a (n/49)) := by
    have x : (c (n%7))⁻¹ = a (n/49)*b (n/7%7) := inv_eq_of_mul_eq_one_left e
    have y : (c (n'%7))⁻¹ = a (n'/49)*b (n'/7%7) := inv_eq_of_mul_eq_one_left e'
    rw [x,y]; linarith
  have na : a (n/49) ≠ a (n'/49) := fun k => by
    have i1 := h.oa.inj hi hi' k
    rw [k,sub_self,mul_zero,sub_eq_zero] at B
    have i2 := h.ob.inj hj' hj B
    rw [k,sub_self,mul_zero,sub_eq_zero] at C
    have i3 := h.oc.inj hm hm' (inv_injective C)
    omega
  have T : ∀ {k i e : ℕ}, k < 8 → i < 7 → e = 7*k+i → D.tbF k i n' = true → (D.tb.getD e 0).testBit n' = true :=
    fun hk hi he => tb_get R hk hi he hn'
  change Nat.testBit (((_ &&& _) ||| (_ &&& _)) &&& ((_ &&& _) ||| (_ &&& _))) n' = true
  simp only [Nat.testBit_land,Nat.testBit_lor,Bool.and_eq_true,Bool.or_eq_true]
  constructor
  · rcases lt_or_gt_of_ne (fun k => na (inv_injective k)) with k | k
    · right
      refine ⟨T (k := 1) (by omega) hi (by omega) (Nat.blt_eq.mpr (h.oa.ka_lt hi' hi k)),?_⟩
      split_ifs with s
      · have : b (n'/7%7) < b (n/7%7) := by nlinarith
        exact T (k := 3) (by omega) hj (by omega) (Nat.blt_eq.mpr (h.ob.ra_lt hj' hj this))
      · have s := lt_of_le_of_ne (not_lt.mp s) u0
        have : b (n/7%7) < b (n'/7%7) := by nlinarith
        exact T (k := 2) (by omega) hj (by omega) (Nat.blt_eq.mpr (h.ob.ra_lt hj hj' this))
    · left
      refine ⟨T (k := 0) (by omega) hi (by omega) (Nat.blt_eq.mpr (h.oa.ka_lt hi hi' k)),?_⟩
      split_ifs with s
      · have : b (n/7%7) < b (n'/7%7) := by nlinarith
        exact T (k := 2) (by omega) hj (by omega) (Nat.blt_eq.mpr (h.ob.ra_lt hj hj' this))
      · have s := lt_of_le_of_ne (not_lt.mp s) u0
        have : b (n'/7%7) < b (n/7%7) := by nlinarith
        exact T (k := 3) (by omega) hj (by omega) (Nat.blt_eq.mpr (h.ob.ra_lt hj' hj this))
  · rcases lt_or_gt_of_ne na with k | k
    · left
      refine ⟨T (k := 4) (by omega) hi (by omega) (Nat.blt_eq.mpr (h.oa.ra_lt hi hi' k)),?_⟩
      split_ifs with s
      · have : (c (n'%7))⁻¹ < (c (n%7))⁻¹ := by nlinarith
        exact T (k := 6) (by omega) hm (by omega) (Nat.blt_eq.mpr (h.oc.ka_lt hm hm' this))
      · have s := lt_of_le_of_ne (not_lt.mp s) v0
        have : (c (n%7))⁻¹ < (c (n'%7))⁻¹ := by nlinarith
        exact T (k := 7) (by omega) hm (by omega) (Nat.blt_eq.mpr (h.oc.ka_lt hm' hm this))
    · right
      refine ⟨T (k := 5) (by omega) hi (by omega) (Nat.blt_eq.mpr (h.oa.ra_lt hi' hi k)),?_⟩
      split_ifs with s
      · have : (c (n%7))⁻¹ < (c (n'%7))⁻¹ := by nlinarith
        exact T (k := 7) (by omega) hm (by omega) (Nat.blt_eq.mpr (h.oc.ka_lt hm' hm this))
      · have s := lt_of_le_of_ne (not_lt.mp s) v0
        have : (c (n'%7))⁻¹ < (c (n%7))⁻¹ := by nlinarith
        exact T (k := 6) (by omega) hm (by omega) (Nat.blt_eq.mpr (h.oc.ka_lt hm hm' this))
/-- Two lines share at most one solution. -/
theorem OnL.eq (h : Mix p q r a b c) {u v u' v' : ℝ} (ne : (u,v) ≠ (u',v')) {n n' : ℕ} (hn : n < 343) (hn' : n' < 343)
    (o1 : OnL a b c u v n) (o2 : OnL a b c u' v' n) (o3 : OnL a b c u v n') (o4 : OnL a b c u' v' n') : n = n' := by
  have hi : n/49 < 7 := by omega
  have hi' : n'/49 < 7 := by omega
  have x : (a (n/49)-a (n'/49))*(v-v') = 0 := by linear_combination o1.2-o2.2-o3.2+o4.2
  have a0 := h.oa.ne hi
  rcases mul_eq_zero.mp x with x | x
  · have x := sub_eq_zero.mp x
    have i1 := h.oa.inj hi hi' x
    have b1 : b (n/7%7) = b (n'/7%7) := mul_left_cancel₀ a0 (by
      have := o1.2; have := o3.2; rw [← x] at this; linarith)
    have i2 := h.ob.inj (show n/7%7 < 7 by omega) (show n'/7%7 < 7 by omega) b1
    have c1 : c (n%7) = c (n'%7) := mul_left_cancel₀ (left_ne_zero_of_mul_eq_one o1.1) (by
      rw [o1.1,x,b1,o3.1])
    have i3 := h.oc.inj (show n%7 < 7 by omega) (show n'%7 < 7 by omega) c1
    omega
  · have x := sub_eq_zero.mp x
    exact absurd (Prod.ext (by have := o1.2; have := o2.2; rw [← x] at this; simp only; linarith) x) ne
theorem sep_of {x y : ℕ} (h : ∀ s t, x.testBit s = true → y.testBit s = true → x.testBit t = true → y.testBit t = true →
    s = t) : sep x y = true := by
  rw [sep,Nat.beq_eq]
  change (x &&& y) &&& ((x &&& y)-1) = 0
  by_cases z : x &&& y = 0
  · rw [z]; rfl
  obtain ⟨s,hs⟩ := Nat.exists_testBit_of_ne_zero z
  have g : ∀ t, (x &&& y).testBit t = true ↔ x.testBit t = true ∧ y.testBit t = true := fun t => by
    rw [Nat.testBit_land,Bool.and_eq_true]
  have : x &&& y = 2^s := Nat.eq_of_testBit_eq fun t => by
    rw [Bool.eq_iff_iff,Nat.testBit_two_pow,decide_eq_true_eq]
    constructor
    · intro k; exact h s t ((g s).mp hs).1 ((g s).mp hs).2 ((g t).mp k).1 ((g t).mp k).2
    · rintro rfl; exact hs
  rw [this]
  refine Nat.eq_of_testBit_eq fun t => ?_
  rw [Nat.testBit_land,Nat.testBit_two_pow,Nat.testBit_two_pow_sub_one,Nat.zero_testBit]
  by_cases k : s = t
  · subst k; simp
  · simp [k]
theorem indep_sound : ∀ (k : ℕ) (l : List ℕ), indep k l = true → ∀ T : Finset ℕ, T.card = k → (∀ x ∈ T, x ∈ l) →
    ¬∀ x ∈ T, ∀ y ∈ T, x ≠ y → sep x y = true := by
  intro k
  induction k with
  | zero => intro l h; simp [indep] at h
  | succ k ih =>
    intro l
    induction l with
    | nil =>
      intro _ T hT hl _
      obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < T.card)
      simpa using hl x hx
    | cons x l il =>
      intro h T hT hl hs
      have h : (indep (k+1) l && indep k (l.filter (sep x))) = true := h
      rw [Bool.and_eq_true] at h
      by_cases hx : x ∈ T
      · refine ih _ h.2 (T.erase x) (by rw [card_erase_of_mem hx,hT]; rfl) (fun y hy => ?_)
          fun y hy z hz => hs y (mem_of_mem_erase hy) z (mem_of_mem_erase hz)
        obtain ⟨u,w⟩ := mem_erase.mp hy
        exact List.mem_filter.mpr ⟨(List.mem_cons.mp (hl y w)).resolve_left u,hs x hx y w u.symm⟩
      · exact il h.1 T hT (fun y hy => (List.mem_cons.mp (hl y hy)).resolve_left fun e => hx (e ▸ hy)) hs
/-- Four lines with five solutions each. -/
def Four (a b c : ℕ → ℝ) : Prop := ∃ T : Finset (ℝ × ℝ), T.card = 4 ∧ ∀ t ∈ T, t.1 ≠ 0 ∧ t.2 ≠ 0 ∧
  5 ≤ ((range 343).filter (OnL a b c t.1 t.2)).card
/-- A state that contains all solutions, for the three cyclic orders. -/
def GoodT (a b c : ℕ → ℝ) (M : ℕ × ℕ × ℕ) : Prop :=
  M.1 < 2^343 ∧ GoodM a b c M.1 ∧ GoodM b c a M.2.1 ∧ GoodM c a b M.2.2
theorem ok_of {D : Dat} (R : D.Right) (h : Mix D.p D.q D.r a b c) {M : ℕ × ℕ × ℕ} (g : GoodT a b c M) {o : ℕ}
    (ho : o < 3) : D.ok o M = true := by
  obtain ⟨-,g0,g1,g2⟩ := g
  interval_cases o
  · exact okS_of R (o := 0) (by omega) h g0
  · exact okS_of R (o := 1) (by omega) h.turn g1
  · exact okS_of R (o := 2) (by omega) h.turn.turn g2
/-- The state `M` is excluded. -/
def Excl (D : Dat) (M : ℕ × ℕ × ℕ) : Prop := ∀ a b c, Mix D.p D.q D.r a b c → Four a b c → ¬GoodT a b c M
theorem yes_good {D : Dat} (R : D.Right) (h : Mix D.p D.q D.r a b c) {M : ℕ × ℕ × ℕ} (g : GoodT a b c M) {i j m : ℕ}
    (hi : i < 7) (hj : j < 7) (hm : m < 7) (e : a i*b j*c m = 1) : GoodT a b c (D.yes i j m M) :=
  ⟨lt_of_le_of_lt Nat.and_le_left g.1,g.2.1.land (mk1_good R (o := 0) (by omega) h hi hj hm e),
    g.2.2.1.land (mk1_good R (o := 1) (by omega) h.turn hj hm hi (by linarith)),
    g.2.2.2.land (mk1_good R (o := 2) (by omega) h.turn.turn hm hi hj (by linarith))⟩
theorem no_good {M : ℕ × ℕ × ℕ} (g : GoodT a b c M) {i j m : ℕ}
    (hi : i < 7) (hj : j < 7) (hm : m < 7) (e : a i*b j*c m ≠ 1) : GoodT a b c (no i j m M) :=
  ⟨lt_of_le_of_lt Nat.and_le_left g.1,del_good g.2.1 hi hj hm e,
    del_good g.2.2.1 hj hm hi fun k => e (by linarith),del_good g.2.2.2 hm hi hj fun k => e (by linarith)⟩
theorem same_eq {M N : ℕ × ℕ × ℕ} (h : same M N = true) : M = N := by
  simp only [same,Bool.and_eq_true,Nat.beq_eq] at h
  exact Prod.ext h.1.1 (Prod.ext h.1.2 h.2)
/-- The first state contains all solutions. -/
theorem base_good {D : Dat} (R : D.Right) (h : Mix D.p D.q D.r a b c) :
    GoodT a b c (D.bs.getD 0 0,D.bs.getD 1 0,D.bs.getD 2 0) := by
  have one : ∀ {o : ℕ} {a b c : ℕ → ℝ}, o < 3 → Mix (D.fst o) (D.snd o) (D.thd o) a b c →
      GoodM a b c (D.bs.getD o 0) := by
    intro o a b c ho h i j m hi hj hm e
    rw [R.bs,Dat.bsT,getD_map _ ho,(bits_spec _ 343).2 _ (by omega)]
    obtain ⟨p1,p2,p3⟩ := cell_parts (i := i) hj hm
    simp only [bsS,p1,p2,p3]
    have pa : ∀ {t : ℕ} {f : ℕ → ℝ} {x : ℕ}, Ord t f → x < 7 → 0 < f x → cls t x = true := fun {t f x} o hx k =>
      cls_iff.mpr (by by_contra n; have := o.neg x hx (by omega); linarith)
    have pn : ∀ {t : ℕ} {f : ℕ → ℝ} {x : ℕ}, Ord t f → x < 7 → f x < 0 → cls t x = false := fun {t f x} o hx k => by
      rw [← Bool.not_eq_true,cls_iff]; intro n; have := o.pos x hx n; linarith
    rcases sol_signs e with ⟨x,y,z⟩ | ⟨x,y,z⟩ | ⟨x,y,z⟩ | ⟨x,y,z⟩
    · rw [pa h.oa hi x,pa h.ob hj y,pa h.oc hm z]; rfl
    · rw [pa h.oa hi x,pn h.ob hj y,pn h.oc hm z]; rfl
    all_goals first
      | (rw [pn h.oa hi x,pa h.ob hj y,pn h.oc hm z]; rfl)
      | (rw [pn h.oa hi x,pn h.ob hj y,pa h.oc hm z]; rfl)
  refine ⟨?_,one (o := 0) (by omega) h,one (o := 1) (by omega) h.turn,one (o := 2) (by omega) h.turn.turn⟩
  change D.bs.getD 0 0 < _
  rw [R.bs,Dat.bsT,getD_map _ (by omega)]
  exact (bits_spec _ 343).1
/-- An initial segment is given by its number of elements. -/
theorem initial {S : Finset ℕ} (h : ∀ i j, i < j → j ∈ S → i ∈ S) (i : ℕ) : i ∈ S ↔ i < S.card := by
  constructor
  · intro hi
    have : range (i+1) ⊆ S := fun j hj => by
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp (mem_range.mp hj)) with k | rfl
      · exact h j i k hi
      · exact hi
    have := card_le_card this; rw [card_range] at this; omega
  · intro hi
    by_contra n
    have : S ⊆ range i := fun j hj => mem_range.mpr (by
      by_contra k
      rcases Nat.lt_or_eq_of_le (not_lt.mp k) with k | rfl
      · exact n (h i j k hj)
      · exact n hj)
    have := card_le_card this; rw [card_range] at this; omega
/-- A set of seven numbers as a list: positive numbers first. -/
theorem sorted_signs {A : Finset ℝ} (h : A.card = 7) (h0 : 0 ∉ A) : ∃ f : ℕ → ℝ, Ord (posPart A).card f ∧
    (∀ x, x ∈ A ↔ ∃ j < 7, f j = x) ∧ ∀ F : ℝ → ℕ, ∑ x ∈ A, F x = ∑ i ∈ range 7, F (f i) := by
  let κ : ℝ → ℝ := fun x => if 0 < x then -x⁻¹ else -x
  let ι : ℝ → ℝ := fun y => if y < 0 then -y⁻¹ else -y
  have ne : ∀ x ∈ A, x ≠ 0 := fun x hx k => h0 (k ▸ hx)
  have back : ∀ x ∈ A, ι (κ x) = x := fun x hx => by
    rcases lt_or_gt_of_ne (ne x hx) with k | k
    · have k' : ¬0 < x := not_lt.mpr k.le
      simp only [κ,ι,if_neg k',if_neg (show ¬-x < 0 by linarith),neg_neg]
    · have : -x⁻¹ < 0 := neg_lt_zero.mpr (inv_pos.mpr k)
      simp only [κ,ι,if_pos k,if_pos this,inv_neg,inv_inv,neg_neg]
  have inj : Set.InjOn κ A := fun x hx y hy e => by rw [← back x hx,← back y hy,e]
  obtain ⟨g,mg,eg,sg⟩ := sorted_seven (A := A.image κ) (by rw [card_image_of_injOn inj,h])
  have mem : ∀ i < 7, ∃ x ∈ A, κ x = g i := fun i hi => mem_image.mp ((eg _).mpr ⟨i,hi,rfl⟩)
  have val : ∀ i < 7, ι (g i) ∈ A ∧ κ (ι (g i)) = g i := fun i hi => by
    obtain ⟨x,hx,e⟩ := mem i hi; rw [← e,back x hx]; exact ⟨hx,rfl⟩
  have eA : ∀ x, x ∈ A ↔ ∃ j < 7, ι (g j) = x := fun x => by
    constructor
    · intro hx
      obtain ⟨j,hj,e⟩ := (eg _).mp (mem_image_of_mem κ hx)
      exact ⟨j,hj,by rw [e,back x hx]⟩
    · rintro ⟨j,hj,rfl⟩; exact (val j hj).1
  have g0 : ∀ i < 7, g i ≠ 0 := fun i hi => by
    obtain ⟨x,hx,e⟩ := mem i hi
    rw [← e]; simp only [κ]
    split_ifs with k
    · exact neg_ne_zero.mpr (inv_ne_zero k.ne')
    · exact neg_ne_zero.mpr (ne x hx)
  have sgn : ∀ i < 7, (0 < ι (g i) ↔ g i < 0) := fun i hi => by
    simp only [ι]
    split_ifs with k
    · exact ⟨fun _ => k,fun _ => neg_pos.mpr (inv_lt_zero.mpr k)⟩
    · exact ⟨fun n => by linarith,fun n => absurd n k⟩
  have cnt : (posPart A).card = ((range 7).filter fun i => g i < 0).card := by
    symm
    refine card_bij (fun i _ => ι (g i)) (fun i hi => ?_) (fun i hi j hj e => ?_) fun x hx => ?_
    · obtain ⟨x,y⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨(val i (mem_range.mp x)).1,(sgn i (mem_range.mp x)).mpr y⟩
    · have hi := mem_range.mp (mem_filter.mp hi).1
      have hj := mem_range.mp (mem_filter.mp hj).1
      have e : ι (g i) = ι (g j) := e
      exact inj_of mg hi hj (by rw [← (val i hi).2,← (val j hj).2,e])
    · obtain ⟨u,w⟩ := mem_filter.mp hx
      obtain ⟨j,hj,rfl⟩ := (eA _).mp u
      exact ⟨j,mem_filter.mpr ⟨mem_range.mpr hj,(sgn j hj).mp w⟩,rfl⟩
  have pos : ∀ i < 7, (i < (posPart A).card ↔ g i < 0) := fun i hi => by
    rw [cnt,← initial (S := (range 7).filter fun i => g i < 0) (fun i j e hj => ?_) i,mem_filter,mem_range]
    · exact ⟨fun k => k.2,fun k => ⟨hi,k⟩⟩
    · obtain ⟨u,w⟩ := mem_filter.mp hj
      have u := mem_range.mp u
      exact mem_filter.mpr ⟨mem_range.mpr (by omega),(mg i j e u).trans w⟩
  refine ⟨fun i => ι (g i),⟨fun i hi k => (sgn i hi).mpr ((pos i hi).mp k),fun i hi k => ?_,fun i j e hj k => ?_⟩,eA,
    fun F => ?_⟩
  · have : ¬0 < ι (g i) := fun n => by have := (pos i hi).mpr ((sgn i hi).mp n); omega
    exact lt_of_le_of_ne (not_lt.mp this) (ne _ (val i hi).1)
  · have hi := e.trans hj
    have m := mg i j e hj
    rcases k with k | k
    · have gj := (pos j hj).mp k
      have gi := m.trans gj
      simp only [ι,if_pos gi,if_pos gj,abs_neg,abs_inv]
      rw [abs_of_neg gi,abs_of_neg gj]
      exact inv_strictAnti₀ (by linarith) (by linarith)
    · have gi : ¬g i < 0 := fun n => by have := (pos i hi).mpr n; omega
      have gj : ¬g j < 0 := fun n => gi (m.trans n)
      simp only [ι,if_neg gi,if_neg gj,abs_neg]
      rw [abs_of_nonneg (not_lt.mp gi),abs_of_nonneg (not_lt.mp gj)]; exact m
  · have : ∑ x ∈ A, F x = ∑ y ∈ A.image κ, F (ι y) := by
      rw [sum_image inj]; exact sum_congr rfl fun x hx => by rw [back x hx]
    rw [this,sg fun y => F (ι y)]
theorem count_signs {B C : Finset ℝ} {f g k : ℕ → ℝ}
    (eB : ∀ x, x ∈ B ↔ ∃ j < 7, g j = x) (eC : ∀ x, x ∈ C ↔ ∃ m < 7, k m = x) (ig : ∀ i < 7, ∀ j < 7, g i = g j → i = j)
    (i : ℕ) : solCount (fun a b c => a*b*c = 1) B C (f i) = cntM f g k i := by
  symm
  refine card_bij (fun j _ => g j) (fun j hj => ?_) (fun i hi j hj e => ?_) fun x hx => ?_
  · obtain ⟨x,m,hm,e⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨(eB _).mpr ⟨j,mem_range.mp x,rfl⟩,k m,(eC _).mpr ⟨m,hm,rfl⟩,e⟩
  · exact ig i (mem_range.mp (mem_filter.mp hi).1) j (mem_range.mp (mem_filter.mp hj).1) e
  · obtain ⟨x,y,hy,e⟩ := mem_filter.mp hx
    obtain ⟨j,hj,rfl⟩ := (eB _).mp x
    obtain ⟨m,hm,rfl⟩ := (eC _).mp hy
    exact ⟨j,mem_filter.mpr ⟨mem_range.mpr hj,m,hm,e⟩,rfl⟩
/-- **The claim for sets with the numbers of positive elements in `D`**, if the first state is excluded. -/
theorem mix_claim {D : Dat} (R : D.Right) (X : Excl D (D.bs.getD 0 0,D.bs.getD 1 0,D.bs.getD 2 0)) {A B C : Finset ℝ}
    (H : PlainNumbers A B C) (hA : 0 ∉ A) (hB : 0 ∉ B) (hC : 0 ∉ C) (p : (posPart A).card = D.p)
    (q : (posPart B).card = D.q) (r : (posPart C).card = D.r) : MulFor A B C := by
  intro Q hQ
  by_contra n
  obtain ⟨a,oa,eA,sA⟩ := sorted_signs H.seven.1 hA
  obtain ⟨b,ob,eB,sB⟩ := sorted_signs H.seven.2.1 hB
  obtain ⟨c,oc,eC,sC⟩ := sorted_signs H.seven.2.2 hC
  rw [p] at oa; rw [q] at ob; rw [r] at oc
  have na : ∀ i, _ := fun i => count_signs (f := a) eB eC (fun i hi j hj => ob.inj hi hj) i
  have nb : ∀ i, _ := fun i => count_signs (f := b) eC eA (fun i hi j hj => oc.inj hi hj) i
  have nc : ∀ i, _ := fun i => count_signs (f := c) eA eB (fun i hi j hj => oa.inj hi hj) i
  have h : Mix D.p D.q D.r a b c := by
    refine ⟨oa,ob,oc,⟨fun i hi => ?_,?_⟩,⟨fun i hi => ?_,?_⟩,⟨fun i hi => ?_,?_⟩⟩
    · rw [← na i]; exact H.three.1 _ ((eA _).mpr ⟨i,hi,rfl⟩)
    · have := H.nine.1
      rw [arithDefect,sA] at this
      refine (sum_le_sum fun i hi => ?_).trans this
      rw [← na i]; omega
    · rw [← nb i]; exact H.three.2.1 _ ((eB _).mpr ⟨i,hi,rfl⟩)
    · have := H.nine.2.1
      rw [arithDefect,sB] at this
      refine (sum_le_sum fun i hi => ?_).trans this
      rw [← nb i]; omega
    · rw [← nc i]; exact H.three.2.2 _ ((eC _).mpr ⟨i,hi,rfl⟩)
    · have := H.nine.2.2
      rw [arithDefect,sC] at this
      refine (sum_le_sum fun i hi => ?_).trans this
      rw [← nc i]; omega
  obtain ⟨T,hT,cT⟩ := exists_subset_card_eq (s := Q) (n := 4) (by omega)
  refine X a b c h ⟨T,cT,fun t ht => ?_⟩ (base_good R h)
  obtain ⟨h0,h1,h5⟩ := hQ t (hT ht)
  refine ⟨h0,h1,h5.trans ((card_le_card fun x hx => ?_).trans
    (card_image_le (f := fun n => (a (n/49),b (n/7%7)))))⟩
  obtain ⟨x1,⟨z,hz,y⟩,w⟩ := mem_filter.mp hx
  obtain ⟨i,hi,e⟩ := (eA _).mp (mem_product.mp x1).1
  obtain ⟨j,hj,f⟩ := (eB _).mp (mem_product.mp x1).2
  obtain ⟨m,hm,g⟩ := (eC _).mp hz
  obtain ⟨p1,p2,p3⟩ := cell_parts (i := i) hj hm
  refine mem_image.mpr ⟨49*i+7*j+m,mem_filter.mpr ⟨mem_range.mpr (by omega),?_,?_⟩,?_⟩
  · rw [p1,p2,p3,e,f,g]; exact y
  · rw [p1,p2,e,f]; exact w
  · simp only [p1,p2,e,f]
end MixSeven
namespace MixSeven
open AddSeven Finset
open scoped Classical
/-- Rows of 343 bits as one number. -/
def join : List ℕ → ℕ
  | [] => 0
  | r :: l => Nat.lor r (Nat.shiftLeft (join l) 343)
theorem join_get : ∀ (l : List ℕ), (∀ x ∈ l, x < 2^343) → ∀ k n, n < 343 →
    (Nat.shiftRight (join l) (343*k)).testBit n = (l.getD k 0).testBit n
  | [], _, k, n, _ => by
    change ((0 : ℕ) >>> (343*k)).testBit n = _
    simp
  | r :: l, h, k, n, hn => by
    have ih := join_get l (fun x hx => h x (List.mem_cons_of_mem _ hx))
    change ((r ||| (join l <<< 343)) >>> (343*k)).testBit n = _
    rw [Nat.testBit_shiftRight,Nat.testBit_lor,Nat.testBit_shiftLeft]
    cases k with
    | zero => simp [show ¬343 ≤ n by omega]
    | succ k =>
      have := ih k n hn
      change ((join l) >>> (343*k)).testBit n = _ at this
      rw [Nat.testBit_shiftRight] at this
      have z : r.testBit (343*(k+1)+n) = false := Nat.testBit_lt_two_pow
        (lt_of_lt_of_le (h r List.mem_cons_self) (Nat.pow_le_pow_right (by norm_num) (by omega)))
      rw [z,show 343*(k+1)+n-343 = 343*k+n by omega,this]
      simp [show 343 ≤ 343*(k+1)+n by omega]
/-- First and last part of the neighbours, by the numbers of the row and the column. -/
def Dat.rowA (D : Dat) (s k : ℕ) : ℕ :=
  Nat.lor (Nat.land (D.tb.getD (k/7) 0) (D.tb.getD (14+7*s+k%7) 0))
    (Nat.land (D.tb.getD (7+k/7) 0) (D.tb.getD (21-7*s+k%7) 0))
def Dat.rowB (D : Dat) (t k : ℕ) : ℕ :=
  Nat.lor (Nat.land (D.tb.getD (28+k/7) 0) (D.tb.getD (42+7*t+k%7) 0))
    (Nat.land (D.tb.getD (35+k/7) 0) (D.tb.getD (49-7*t+k%7) 0))
def Dat.packA (D : Dat) (s : ℕ) : ℕ := join ((List.range 49).map (D.rowA s))
def Dat.packB (D : Dat) (t : ℕ) : ℕ := join ((List.range 49).map (D.rowB t))
structure Pack where
  a0 : ℕ
  a1 : ℕ
  b0 : ℕ
  b1 : ℕ
structure Pack.Right (P : Pack) (D : Dat) : Prop where
  a0 : P.a0 = D.packA 0
  a1 : P.a1 = D.packA 1
  b0 : P.b0 = D.packB 0
  b1 : P.b1 = D.packB 1
/-- The cells of `N` that can be on a line with cell `h`. -/
def near (A B h N : ℕ) : ℕ := Nat.land (Nat.land N (Nat.shiftRight A (343*(h/7))))
  (Nat.shiftRight B (343*(7*(h/49)+h%7)))
theorem near_le (A B h N : ℕ) : near A B h N ≤ N := Nat.and_le_left.trans Nat.and_le_left
theorem tb_lt {D : Dat} (R : D.Right) (e : ℕ) : D.tb.getD e 0 < 2^343 := by
  rw [R.tb,Dat.tbT]
  by_cases h : e < 56
  · rw [getD_map _ h]; exact (bits_spec _ 343).1
  · rw [List.getD_eq_default _ _ (by simp; omega)]; positivity
theorem row_lt {D : Dat} (R : D.Right) {w x y z : ℕ} : Nat.lor (Nat.land (D.tb.getD w 0) (D.tb.getD x 0))
    (Nat.land (D.tb.getD y 0) (D.tb.getD z 0)) < 2^343 :=
  Nat.or_lt_two_pow (lt_of_le_of_lt Nat.and_le_left (tb_lt R _)) (lt_of_le_of_lt Nat.and_le_left (tb_lt R _))
theorem near_get {D : Dat} (R : D.Right) {A B s t : ℕ} (hA : A = D.packA s) (hB : B = D.packB t) {h n N : ℕ}
    (hh : h < 343) (hn : n < 343) (hN : N.testBit n = true) (k : (D.nbr s t h).testBit n = true) :
    (near A B h N).testBit n = true := by
  change Nat.testBit (_ &&& _) n = true at k
  change ((N &&& _) &&& _).testBit n = true
  rw [Nat.testBit_land,Bool.and_eq_true] at k
  rw [Nat.testBit_land,Nat.testBit_land,hN,hA,hB,Dat.packA,Dat.packB,
    join_get _ (fun x hx => by obtain ⟨y,-,rfl⟩ := List.mem_map.mp hx; exact row_lt R) _ _ hn,
    join_get _ (fun x hx => by obtain ⟨y,-,rfl⟩ := List.mem_map.mp hx; exact row_lt R) _ _ hn,
    getD_map _ (by omega),getD_map _ (by omega),Bool.true_and,Bool.and_eq_true]
  unfold Dat.rowA Dat.rowB
  rw [show h/7/7 = h/49 by omega,show (7*(h/49)+h%7)/7 = h/49 by omega,show (7*(h/49)+h%7)%7 = h%7 by omega]
  exact k
/-- All sets of `d` cells in `N` with relation `f`, in different rows, with the cells `acc` added. -/
def cq (f : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ
  | 0, _, d, acc, l => bif Nat.beq d 0 then acc :: l else l
  | n+1, N, d, acc, l => bif Nat.beq d 0 then acc :: l else bif Nat.beq N 0 then l else
      bif Nat.ble d (Nat.log2 N/49+1) then
        cq f n (Nat.sub N (2^Nat.log2 N)) d acc
          (cq f n (f (Nat.log2 N) (Nat.sub N (2^Nat.log2 N))) (d-1) (Nat.lor acc (2^Nat.log2 N)) l)
      else l
theorem cq_mono (f : ℕ → ℕ → ℕ) : ∀ n N d acc l, ∀ K ∈ l, K ∈ cq f n N d acc l
  | 0, N, d, acc, l, K, hK => by
    unfold cq; cases Nat.beq d 0 <;> simp [hK]
  | n+1, N, d, acc, l, K, hK => by
    unfold cq
    cases Nat.beq d 0
    · cases Nat.beq N 0
      · cases Nat.ble d (Nat.log2 N/49+1)
        · exact hK
        · exact cq_mono f n _ _ _ _ K (cq_mono f n _ _ _ _ K hK)
      · exact hK
    · exact List.mem_cons_of_mem _ hK
theorem cq_mem (f : ℕ → ℕ → ℕ) : ∀ (n N d acc : ℕ) (l : List ℕ) (S : Finset ℕ), N < 2^n → S.card = d →
    (∀ x ∈ S, N.testBit x = true) →
    (∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∀ N, N.testBit y = true → (f x N).testBit y = true) →
    (∀ x ∈ S, ∀ y ∈ S, x/49 = y/49 → x = y) → (∀ x N, f x N ≤ N) →
    ∃ K ∈ cq f n N d acc l, ∀ x, K.testBit x = true ↔ acc.testBit x = true ∨ x ∈ S := by
  intro n
  induction n with
  | zero =>
    intro N d acc l S hN hS hb hf hr fl
    have : S = ∅ := eq_empty_of_forall_notMem fun x hx => by
      have := hb x hx; rw [show N = 0 by simpa using hN] at this; simp at this
    subst this
    obtain rfl : d = 0 := by simpa using hS.symm
    exact ⟨acc,by unfold cq; simp,fun x => by simp⟩
  | succ n ih =>
    intro N d acc l S hN hS hb hf hr fl
    by_cases d0 : d = 0
    · subst d0
      have := card_eq_zero.mp hS
      subst this
      exact ⟨acc,by unfold cq; simp,fun x => by simp⟩
    have db : Nat.beq d 0 = false := by rw [← Bool.not_eq_true,Nat.beq_eq]; exact d0
    have n0 : N ≠ 0 := by
      rintro rfl
      obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < S.card)
      have := hb x hx; simp at this
    have nb : Nat.beq N 0 = false := by rw [← Bool.not_eq_true,Nat.beq_eq]; exact n0
    have lo : 2^Nat.log2 N ≤ N := Nat.log2_self_le n0
    have hi : N < 2^(Nat.log2 N+1) := Nat.lt_log2_self
    have hh : Nat.log2 N < n+1 := (Nat.log2_lt n0).mpr hN
    have pw : (2:ℕ)^(Nat.log2 N+1) = 2*2^Nat.log2 N := by rw [pow_succ]; ring
    have rest : N-2^Nat.log2 N < 2^n := lt_of_lt_of_le (by omega : _ < 2^Nat.log2 N)
      (Nat.pow_le_pow_right (by norm_num) (by omega))
    have le : ∀ x ∈ S, x ≤ Nat.log2 N := fun x hx => by
      have t := hb x hx
      by_contra k
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hi (Nat.pow_le_pow_right (by norm_num) (by omega)))] at t
      simp at t
    have rows : Nat.ble d (Nat.log2 N/49+1) = true := by
      rw [Nat.ble_eq,← hS,← card_range (Nat.log2 N/49+1)]
      refine card_le_card_of_injOn (·/49) (fun x hx => ?_) fun x hx y hy e => hr x hx y hy e
      exact mem_coe.mpr (mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.div_le_div_right (le x hx))))
    have get : ∀ x ∈ S, x ≠ Nat.log2 N → (N-2^Nat.log2 N).testBit x = true := fun x hx ne => by
      rw [← Nat.testBit_two_pow_add_gt (lt_of_le_of_ne (le x hx) ne),Nat.add_sub_cancel' lo]; exact hb x hx
    have un : cq f (n+1) N d acc l = cq f n (Nat.sub N (2^Nat.log2 N)) d acc
        (cq f n (f (Nat.log2 N) (Nat.sub N (2^Nat.log2 N))) (d-1) (Nat.lor acc (2^Nat.log2 N)) l) := by
      conv_lhs => unfold cq
      rw [db,nb,rows]; rfl
    rw [un]
    by_cases hS' : Nat.log2 N ∈ S
    · obtain ⟨K,hK,e⟩ := ih (f (Nat.log2 N) (Nat.sub N (2^Nat.log2 N))) (d-1) (Nat.lor acc (2^Nat.log2 N)) l
        (S.erase (Nat.log2 N)) (lt_of_le_of_lt (fl _ _) rest) (by rw [card_erase_of_mem hS',hS]) (fun x hx => by
          obtain ⟨u,w⟩ := mem_erase.mp hx
          exact hf _ hS' x w u.symm _ (get x w u))
        (fun x hx y hy => hf x (mem_of_mem_erase hx) y (mem_of_mem_erase hy))
        (fun x hx y hy => hr x (mem_of_mem_erase hx) y (mem_of_mem_erase hy)) fl
      refine ⟨K,cq_mono f _ _ _ _ _ K hK,fun x => ?_⟩
      rw [e]
      change (acc ||| 2^Nat.log2 N).testBit x = true ∨ _ ↔ _
      rw [Nat.testBit_lor,Nat.testBit_two_pow,mem_erase,Bool.or_eq_true,decide_eq_true_eq]
      constructor
      · rintro ((k | k) | k)
        · exact Or.inl k
        · exact Or.inr (k ▸ hS')
        · exact Or.inr k.2
      · rintro (k | k)
        · exact Or.inl (Or.inl k)
        · by_cases z : Nat.log2 N = x
          · exact Or.inl (Or.inr z)
          · exact Or.inr ⟨fun w => z w.symm,k⟩
    · exact ih _ d acc _ S rest hS (fun x hx => get x hx fun k => hS' (k ▸ hx)) hf hr fl
/-- Two solutions on a line are in different rows. -/
theorem OnL.row {p q r : ℕ} {a b c : ℕ → ℝ} (h : Mix p q r a b c) {u v : ℝ} {n n' : ℕ} (hn : n < 343) (hn' : n' < 343)
    (o : OnL a b c u v n) (o' : OnL a b c u v n') (e : n/49 = n'/49) : n = n' := by
  have a0 := h.oa.ne (show n/49 < 7 by omega)
  have b1 : b (n/7%7) = b (n'/7%7) := mul_left_cancel₀ a0 (by
    have := o.2; have := o'.2; rw [← e] at this; linarith)
  have i2 := h.ob.inj (show n/7%7 < 7 by omega) (show n'/7%7 < 7 by omega) b1
  have c1 : c (n%7) = c (n'%7) := mul_left_cancel₀ (left_ne_zero_of_mul_eq_one o.1) (by rw [o.1,e,b1,o'.1])
  have i3 := h.oc.inj (show n%7 < 7 by omega) (show n'%7 < 7 by omega) c1
  omega
/-- No four different lines with five solutions fit into `M`. -/
def finF (P : Pack) (M : ℕ) : Bool :=
  indep 4 (cq (near P.a0 P.b0) 343 M 5 0 (cq (near P.a0 P.b1) 343 M 5 0 (cq (near P.a1 P.b0) 343 M 5 0
    (cq (near P.a1 P.b1) 343 M 5 0 []))))
variable {a b c : ℕ → ℝ}
theorem finF_sound {D : Dat} (R : D.Right) {P : Pack} (W : P.Right D) (h : Mix D.p D.q D.r a b c) (F : Four a b c) {M : ℕ} (hM : M < 2^343)
    (g : GoodM a b c M) : finF P M ≠ true := by
  intro w
  obtain ⟨T,cT,hT⟩ := F
  have sel : ∀ t : ℝ × ℝ, ∃ K, t ∈ T → K ∈ (cq (near P.a0 P.b0) 343 M 5 0 (cq (near P.a0 P.b1) 343 M 5 0
      (cq (near P.a1 P.b0) 343 M 5 0 (cq (near P.a1 P.b1) 343 M 5 0 [])))) ∧ ∃ S : Finset ℕ, S.card = 5 ∧
        (∀ x ∈ S, x < 343 ∧ OnL a b c t.1 t.2 x) ∧ ∀ x, K.testBit x = true ↔ x ∈ S := by
    intro t
    by_cases ht : t ∈ T
    swap; · exact ⟨0,fun k => absurd k ht⟩
    obtain ⟨u0,v0,h5⟩ := hT t ht
    obtain ⟨S,hS,cS⟩ := exists_subset_card_eq h5
    have mS : ∀ x ∈ S, x < 343 ∧ OnL a b c t.1 t.2 x := fun x hx =>
      ⟨mem_range.mp (mem_filter.mp (hS hx)).1,(mem_filter.mp (hS hx)).2⟩
    have get := fun l => cq_mem (near (if 0 < t.1 then P.a0 else P.a1) (if 0 < t.2 then P.b0 else P.b1)) 343 M 5 0 l S hM cS
      (fun x hx => by
        have k := g (x/49) (x/7%7) (x%7) (by have := (mS x hx).1; omega) (by omega) (by omega) (mS x hx).2.1
        rwa [show 49*(x/49)+7*(x/7%7)+x%7 = x by omega] at k)
      (fun x hx y hy ne N hN => by
        have k := nbr_of R h u0 v0 (mS x hx).1 (mS y hy).1 (mS x hx).2 (mS y hy).2 ne
        split_ifs at k ⊢
        · exact near_get R W.a0 W.b0 (mS x hx).1 (mS y hy).1 hN k
        · exact near_get R W.a0 W.b1 (mS x hx).1 (mS y hy).1 hN k
        · exact near_get R W.a1 W.b0 (mS x hx).1 (mS y hy).1 hN k
        · exact near_get R W.a1 W.b1 (mS x hx).1 (mS y hy).1 hN k)
      (fun x hx y hy e => OnL.row h (mS x hx).1 (mS y hy).1 (mS x hx).2 (mS y hy).2 e)
      (fun _ _ => near_le _ _ _ _)
    simp only [Nat.zero_testBit,Bool.false_eq_true,false_or] at get
    split_ifs at get
    · obtain ⟨K,hK,e⟩ := get _
      exact ⟨K,fun _ => ⟨hK,S,cS,mS,e⟩⟩
    · obtain ⟨K,hK,e⟩ := get _
      exact ⟨K,fun _ => ⟨cq_mono _ _ _ _ _ _ _ hK,S,cS,mS,e⟩⟩
    · obtain ⟨K,hK,e⟩ := get _
      exact ⟨K,fun _ => ⟨cq_mono _ _ _ _ _ _ _ (cq_mono _ _ _ _ _ _ _ hK),S,cS,mS,e⟩⟩
    · obtain ⟨K,hK,e⟩ := get _
      exact ⟨K,fun _ => ⟨cq_mono _ _ _ _ _ _ _ (cq_mono _ _ _ _ _ _ _ (cq_mono _ _ _ _ _ _ _ hK)),S,cS,mS,e⟩⟩
  choose K hK using sel
  have sp : ∀ s ∈ T, ∀ t ∈ T, s ≠ t → ∀ x y, (K s).testBit x = true → (K t).testBit x = true →
      (K s).testBit y = true → (K t).testBit y = true → x = y := by
    intro s hs t ht ne x y x1 x2 y1 y2
    obtain ⟨-,S,-,m,e⟩ := hK s hs
    obtain ⟨-,S',-,m',e'⟩ := hK t ht
    exact OnL.eq h ne (m x ((e x).mp x1)).1 (m y ((e y).mp y1)).1 (m x ((e x).mp x1)).2 (m' x ((e' x).mp x2)).2
      (m y ((e y).mp y1)).2 (m' y ((e' y).mp y2)).2
  have inj : Set.InjOn K T := fun s hs t ht e => by
    by_contra ne
    obtain ⟨-,S,cS,-,f⟩ := hK s hs
    obtain ⟨x,hx,y,hy,xy⟩ := one_lt_card.mp (by omega : 1 < S.card)
    exact xy (sp s hs t ht ne x y ((f x).mpr hx) (e ▸ (f x).mpr hx) ((f y).mpr hy) (e ▸ (f y).mpr hy))
  refine indep_sound 4 _ w (T.image K) (by rw [card_image_of_injOn inj,cT]) (fun x hx => ?_) fun x hx y hy ne => ?_
  · obtain ⟨t,ht,rfl⟩ := mem_image.mp hx; exact (hK t ht).1
  · obtain ⟨s,hs,rfl⟩ := mem_image.mp hx
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hy
    exact sep_of (sp s hs t ht fun e => ne (by rw [e]))
/-- As `Dat.run`, with a test `F` at the ends. -/
def Dat.runF (D : Dat) (F : ℕ → ℕ × ℕ × ℕ → Bool) : List ℕ → List (ℕ × ℕ × ℕ) → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | t :: l, M :: s =>
    match t%5 with
    | 0 => !D.ok (t/5%3) M && D.runF F l s
    | 1 => !D.ok (t/5%3) (D.yes (t/15/49%7) (t/15/7%7) (t/15%7) M) && D.runF F l (no (t/15/49%7) (t/15/7%7) (t/15%7) M :: s)
    | 2 => !D.ok (t/5%3) (no (t/15/49%7) (t/15/7%7) (t/15%7) M) && D.runF F l (D.yes (t/15/49%7) (t/15/7%7) (t/15%7) M :: s)
    | 3 => D.runF F l (D.yes (t/15/49%7) (t/15/7%7) (t/15%7) M :: no (t/15/49%7) (t/15/7%7) (t/15%7) M :: s)
    | _ => F (t/5) M && D.runF F l s
theorem runF_all {D : Dat} (R : D.Right) {E : ℕ → ℕ × ℕ × ℕ → Bool} (hE : ∀ k M, E k M = true → Excl D M)
    (h : Mix D.p D.q D.r a b c) (F : Four a b c) : ∀ (l : List ℕ) (s : List (ℕ × ℕ × ℕ)), D.runF E l s = true →
    ∀ M ∈ s, ¬GoodT a b c M := by
  intro l
  induction l with
  | nil => intro s w M hM; cases s with
    | nil => simp at hM
    | cons _ _ => simp [Dat.runF] at w
  | cons t l ih =>
    intro s w
    cases s with
    | nil => intro M hM; simp at hM
    | cons N s =>
      have o3 : t/5%3 < 3 := Nat.mod_lt _ (by norm_num)
      have hj : t/15/7%7 < 7 := Nat.mod_lt _ (by norm_num)
      have hm : t/15%7 < 7 := Nat.mod_lt _ (by norm_num)
      -- it is enough to exclude the first state
      have key : (∀ M ∈ s, ¬GoodT a b c M) → ¬GoodT a b c N → ∀ M ∈ N :: s, ¬GoodT a b c M := fun x y M hM => by
        rcases List.mem_cons.mp hM with rfl | k
        · exact y
        · exact x M k
      have hi : t/15/49%7 < 7 := Nat.mod_lt _ (by norm_num)
      have bad : ∀ {X}, D.ok (t/5%3) X = false → ¬GoodT a b c X := fun k g => by
        rw [ok_of R h g o3] at k; exact Bool.noConfusion k
      unfold Dat.runF at w
      split at w
      · rw [Bool.and_eq_true,Bool.not_eq_true'] at w
        exact key (ih _ w.2) (bad w.1)
      · rw [Bool.and_eq_true,Bool.not_eq_true'] at w
        have x := ih _ w.2
        refine key (fun M hM => x M (List.mem_cons_of_mem _ hM)) fun g => ?_
        exact x _ List.mem_cons_self (no_good g hi hj hm fun e => bad w.1 (yes_good R h g hi hj hm e))
      · rw [Bool.and_eq_true,Bool.not_eq_true'] at w
        have x := ih _ w.2
        refine key (fun M hM => x M (List.mem_cons_of_mem _ hM)) fun g => ?_
        refine x _ List.mem_cons_self (yes_good R h g hi hj hm ?_)
        by_contra e
        exact bad w.1 (no_good g hi hj hm e)
      · have x := ih _ w
        refine key (fun M hM => x M (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hM))) fun g => ?_
        by_cases e : a (t/15/49%7)*b (t/15/7%7)*c (t/15%7) = 1
        · exact x _ List.mem_cons_self (yes_good R h g hi hj hm e)
        · exact x _ (List.mem_cons_of_mem _ List.mem_cons_self) (no_good g hi hj hm e)
      · rw [Bool.and_eq_true] at w
        exact key (ih _ w.2) (hE _ _ w.1 a b c h F)
/-- **An accepted certificate excludes its state.** -/
theorem runF_sound {D : Dat} (R : D.Right) {E : ℕ → ℕ × ℕ × ℕ → Bool} (hE : ∀ k M, E k M = true → Excl D M) {l : List ℕ}
    {M : ℕ × ℕ × ℕ} (h : D.runF E l [M] = true) : Excl D M := fun _ _ _ m F =>
  runF_all R hE m F l [M] h M List.mem_cons_self
/-- The test at the ends: token 4 finishes, the others refer to states in `G`. -/
def ends (P : Pack) (G : List (ℕ × ℕ × ℕ)) (k : ℕ) (M : ℕ × ℕ × ℕ) : Bool :=
  bif Nat.beq k 0 then finF P M.1 else G.any (same M)
theorem ends_sound {D : Dat} (R : D.Right) {P : Pack} (W : P.Right D) {G : List (ℕ × ℕ × ℕ)}
    (hG : ∀ g ∈ G, Excl D g) (k : ℕ) (M : ℕ × ℕ × ℕ) (y : ends P G k M = true) : Excl D M := fun a b c h F g => by
  unfold ends at y
  cases z : Nat.beq k 0
  · rw [z,cond_false] at y
    obtain ⟨N,hN,e⟩ := List.any_eq_true.mp y
    rw [same_eq e] at g
    exact hG N hN a b c h F g
  · rw [z,cond_true] at y
    exact finF_sound R W h F g.1 g.2.1 y
theorem exc0 {D : Dat} : ∀ g ∈ ([] : List (ℕ × ℕ × ℕ)), Excl D g := fun g h => by simp at h
theorem exc1 {D : Dat} {M : ℕ × ℕ × ℕ} {G : List (ℕ × ℕ × ℕ)} (h : Excl D M) (k : ∀ g ∈ G, Excl D g) :
    ∀ g ∈ M :: G, Excl D g := fun g hg => by
  rcases List.mem_cons.mp hg with rfl | x
  · exact h
  · exact k g x
end MixSeven
namespace MixSeven
def d543 : Dat := ⟨5,4,3,
  [0x3ffffffc00001ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
    0x7ffffc0000003ffffe0000001fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
    0x7fffffffffffffffffffffffe00000fffffff000007ffffff800003ffffffc00001ffffffe00000fffffff,
    0x7fffffffffffffffffffffffffffff0000000fffff80000007ffffc0000003ffffe0000001fffff0000000,
    0x7ffffc0000003ffffe0000001ffffffffffffffffffffffffffffffffffffffffffffffffffffff,
    0x7ffffff800003ffffffc00001ffffffe00000fffffffffffffffffffffffffffffffffffffffffffffffff,
    0x7ffffffffffffffffffffffffffffffffffff0000000fffff80000007ffffc0000003ffffe0000001fffff,
    0x7fffffffffffffffffffffffffffffffffffffffffff000007ffffff800003ffffffc00001ffffffe00000,
    0x1ffffffffc000ffffffffe0007ffffffff0003fffffffffffffffffffffffffffffffffffffffffffff,
    0x7ffe000000003fff000000001fff800000000fffc000000007ffffffffffffffffffffffffffffffffffff,
    0x7ffffffffffffffffffffffffffffffffffffffffffffffff8001ffffffffc000ffffffffe0007ffffffff,
    0x7fffffffffffffffffffffffffffffffffffffffffffffffffffe000000003fff000000001fff800000000],
  [0x7ffffc0000003ffffe0000001fffff0000000fffff80000007ffffc0000003ffffe0000001fffff0000000,
    0x3ffffffc00001ffffffe00000fffffff000007ffffff800003ffffffc00001ffffffe00000fffffff,
    0x7ffffff800003ffffffc00001ffffffe00000fffffff000007ffffff800003ffffffc00001ffffffe00000,
    0x7ffffc0000003ffffe0000001fffff0000000fffff80000007ffffc0000003ffffe0000001fffff,
    0x7ffe000000003fff000000001fff800000000fffc000000007ffe000000003fff000000001fff800000000,
    0x1ffffffffc000ffffffffe0007ffffffff0003ffffffff8001ffffffffc000ffffffffe0007ffffffff],
  [0x70e1fc78f1e03870fe3c78f1e3c780e1c387f1e3c070e1c3f8f1e03870e1fc78f01c3870fe3c780e1c387,
    0x1f3e7cfe0c180f9f3e7f060c07cf9f3f83060c1830603e7cfe0c18301f3e7f060c180f9f3f83060c07cf9f,
    0xf1fc3870e1c078fe1c3870e03c7f0e1c38701e3f870e1c3870e03c78f1e3f8701e3c78f1fc380f1e3c78f],
  [0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe000000000000,
    0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc000000000000000000000000,
    0x7ffffffffffffffffffffffffffffffffffffffffffffffff8000000000000000000000000000000000000,
    0x7ffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000,
    0x7fffffffffffffffffffffffe0000000000000000000000000000000000000000000000000000000000000,
    0x0,
    0x3fffffffffffe0000000000000000000000000000000000000000000000000000000000000,
    0x0,
    0x1ffffffffffff,
    0x3ffffffffffffffffffffffff,
    0x7ffffffffffffffffffffffffffffffffffff,
    0xfffffffffffffffffffffffffffffffffffffffffffffffff,
    0x7fffffffffffc000000000001fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
    0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
    0x3ffffe0000001fffff0000000fffff80000007ffffc0000003ffffe0000001fffff0000000fffff80,
    0x3fff000000001fff800000000fffc000000007ffe000000003fff000000001fff800000000fffc000,
    0x3f80000000001fc0000000000fe00000000007f00000000003f80000000001fc0000000000fe00000,
    0x0,
    0x3ffffffc00001ffffffe00000fffffff000007ffffff800003ffffffc00001ffffffe00000fffffff,
    0x1ffffffffc000ffffffffe0007ffffffff0003ffffffff8001ffffffffc000ffffffffe0007ffffffff,
    0xffffffffffc07fffffffffe03ffffffffff01ffffffffff80ffffffffffc07fffffffffe03ffffffffff,
    0x7ffffc0000003ffffe0000001fffff0000000fffff80000007ffffc0000003ffffe0000001fffff0000000,
    0x7ffffc00001ffffffe00000fffffff000007ffffff800003ffffffc00001ffffffe00000fffffff000007f,
    0x7ffffc000ffffffffe0007ffffffff0003ffffffff8001ffffffffc000ffffffffe0007ffffffff0003fff,
    0x7ffffc07fffffffffe03ffffffffff01ffffffffff80ffffffffffc07fffffffffe03ffffffffff01fffff,
    0x7ffe000000003fff000000001fff800000000fffc000000007ffe000000003fff000000001fff800000000,
    0x7f00000000003f80000000001fc0000000000fe00000000007f00000000003f80000000001fc0000000000,
    0x0,
    0x1ffffffffffffffffffffffffffffffffffffffffffffffffe000000000000,
    0x1ffffffffffffffffffffffffffffffffffffc000000000000000000000000,
    0x1ffffffffffffffffffffffff8000000000000000000000000000000000000,
    0x1ffffffffffff0000000000000000000000000000000000000000000000000,
    0x0,
    0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
    0x3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
    0x7fffffffffffffffffffffffe0000000000000000000000000000000000000000000000000000000000000,
    0x7fffffffffffffffffffffffe0000000000000000000000000000000000000000000000001ffffffffffff,
    0x7fffffffffffffffffffffffe0000000000000000000000000000000000003ffffffffffffffffffffffff,
    0x7fffffffffffffffffffffffe0000000000000000000000007ffffffffffffffffffffffffffffffffffff,
    0x7fffffffffffffffffffffffe000000000000fffffffffffffffffffffffffffffffffffffffffffffffff,
    0x7fffffffffffc0000000000000000000000000000000000000000000000000000000000000000000000000,
    0x0,
    0x7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7e,
    0x7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7c,
    0x78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78,
    0x0,
    0x8102040810204081020408102040810204081020408102040810204081020408102040810204081020408,
    0x183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c18,
    0x3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c38,
    0x0,
    0x1020408102040810204081020408102040810204081020408102040810204081020408102040810204081,
    0x3060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183,
    0x77efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7,
    0x67cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7,
    0x478f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c7,
    0x70e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c387]⟩
theorem d543_right : d543.Right := by
  refine ⟨?_,?_,?_,?_,by decide⟩ <;> decide +kernel
end MixSeven
namespace MixSeven
def p543 : Pack := ⟨0x7fffffffffe00000000000000000000000000000000000000000000000000000000000000000000000000001ffffffffff80000000001fc0000000000fe00000000007f00000000003f80000000000000000000000000007fffffffffe000000003fff000000001fff800000000fffc000000007ffe000000000000000000000000000000000fffff80ffffffffffc07fffffffffe03ffffffffff01ffffffffff80fffff800000000000000001fc00001fffff0003ffffffff8001ffffffffc000ffffffffe0007ffffffff0003fff000000000000000003fff0003ffffe00000fffffff000007ffffff800003ffffffc00001ffffffe00000fe000000000000000007ffffc07ffffc0000003ffffe0000001fffff0000000fffff80000007ffffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007f00000000000000000000001fc0000000000fe00000000007f00000000003f80000000001fc0000000000fffc000000000000000000003fff000000001fff800000000fffc000000007ffe000000003fff000000001fffff01fffff0000000000007ffffc07fffffffffe03ffffffffff01ffffffffff80ffffffffffc07fffffffffe0007ffe000000000000fffff8001ffffffffc000ffffffffe0007ffffffff0003ffffffff8001ffffffffc00001fc000000000001fffff000007ffffff800003ffffffc00001ffffffe00000fffffff000007ffffff80000000000000000003ffffe0000001fffff0000000fffff80000007ffffc0000003ffffe000000003ffffffffff01ffffffffff80000000000000000000000000000000000000000000000000000000000000000ffffffffe0007ffffffff0000000000007f00000000003f80000000001fc0000000000fe0000000000000003ffffffc00001ffffffe000000000000fffc000000007ffe000000003fff000000001fff8000000000000000000000000000000000000000000001fffff01ffffffffff80ffffffffffc07fffffffffe03ffffe00000fe00000000007f000000000000000003ffffe0007ffffffff0003ffffffff8001ffffffffc000fffc00001fff800000000fffc0000000000000007ffffc00001ffffffe00000fffffff000007ffffff800003f800003ffffe0000001fffff00000000000000fffff80000007ffffc0000003ffffe0000001fffff000000001ffffffffff80ffffffffffc07fffffffffe00000000000000000000000000000000000000000000000000007ffffffff0003ffffffff8001ffffffffc000000000001fc0000000000fe00000000007f0000000000000001ffffffe00000fffffff000007ffffff8000000000003fff000000001fff800000000fffc0000000000000000000000000000000000000000000000000000000007ffffc07fffffffffe03ffffffffff01fffff000007f00000000003f80000000001fc00000000000000000fffff8001ffffffffc000ffffffffe0007ffe00000fffc000000007ffe000000003fff0000000000000001fffff000007ffffff800003ffffffc00001fc00001fffff0000000fffff80000007ffffc00000000000003ffffe0000001fffff0000000fffff800000000ffffffffffc07fffffffffe03ffffffffff01ffffffffff80000000000000000000000000000000000000003ffffffff8001ffffffffc000ffffffffe0007ffffffff0000000000007f00000000003f8000000000000000fffffff000007ffffff800003ffffffc00001ffffffe000000000000fffc000000007ffe0000000000000000000000000000000000000000000000000000000000000000000001fffff01ffffffffff80fffff800003f80000000001fc0000000000fe00000000007f000000000000000003ffffe0007ffffffff0003fff000007ffe000000003fff000000001fff800000000fffc0000000000000007ffffc00001ffffffe00000fe00000fffff80000007ffffc0000003ffffe0000001fffff00000000000000fffff80000007ffffc000000007fffffffffe03ffffffffff01ffffffffff80ffffffffffc07fffffffffe0000000000000000000000000001ffffffffc000ffffffffe0007ffffffff0003ffffffff8001ffffffffc000000000001fc0000000000000007ffffff800003ffffffc00001ffffffe00000fffffff000007ffffff8000000000003fff00000000000000000000000000000000000000000000000000000000000000000000000000000000007ffffc07ffffc00001fc0000000000fe00000000007f00000000003f80000000001fc00000000000000000fffff8001fff800003fff000000001fff800000000fffc000000007ffe000000003fff0000000000000001fffff000007f000007ffffc0000003ffffe0000001fffff0000000fffff80000007ffffc00000000000003ffffe000000003ffffffffff01ffffffffff80ffffffffffc07fffffffffe03ffffffffff01ffffffffff8000000000000000ffffffffe0007ffffffff0003ffffffff8001ffffffffc000ffffffffe0007ffffffff000000000000000003ffffffc00001ffffffe00000fffffff000007ffffff800003ffffffc00001ffffffe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fe00000000007f00000000003f80000000001fc0000000000fe00000000007f00000000000000000000001fff800000000fffc000000007ffe000000003fff000000001fff800000000fffc000000000000000000003ffffe0000001fffff0000000fffff80000007ffffc0000003ffffe0000001fffff00000000000000,
  0x3ffffffffff01ffffffffff80ffffffffffc07fffffffffe03ffffffffff0000000000007f00000000000000ffffffffe0007ffffffff0003ffffffff8001ffffffffc000ffffffffe000000000000fffc00000000000003ffffffc00001ffffffe00000fffffff000007ffffff800003ffffffc000000000001fffff01fffff00000000000000000000000000000000000000000000000000000000000000000000000003ffffe0007ffe00000fe00000000007f00000000003f80000000001fc0000000000fe000000000000000007ffffc00001fc00001fff800000000fffc000000007ffe000000003fff000000001fff8000000000000000fffff8000000000003ffffe0000001fffff0000000fffff80000007ffffc0000003ffffe0007fffffffffe00000000000001ffffffffff80ffffffffffc07fffffffffe03ffffffffff01ffffffffff8001ffffffffc0000000000000007ffffffff0003ffffffff8001ffffffffc000ffffffffe0007ffffffff000007ffffff800000000000000001ffffffe00000fffffff000007ffffff800003ffffffc00001ffffffe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fc00000000000000000000007f00000000003f80000000001fc0000000000fe00000000007f00000000003fff000000000000000000000fffc000000007ffe000000003fff000000001fff800000000fffc000000007ffffc0000000000000000001fffff0000000fffff80000007ffffc0000003ffffe0000001fffff00000000000000000000000000000000000000007fffffffffe03ffffffffff01ffffffffff80ffffffffffff80000000001fc00000000000000000000000001ffffffffc000ffffffffe0007ffffffff0003fffffffffffe000000003fff000000000000000000000000007ffffff800003ffffffc00001ffffffe00000ffffffffffff80ffffffffffc07ffffc0000000000000000000000000000000000000000000000000000000000001fffff0003ffffffff8001fff800000000000000001fc0000000000fe00000000007f00000000003f800003ffffe00000fffffff000007f000000000000000003fff000000001fff800000000fffc000000007ffe0007ffffc0000003ffffe0000000000000000000000007ffffc0000003ffffe0000001fffff0000000fffff80000000000000000000000000000000000000000000000000001ffffffffff80ffffffffffc07fffffffffffc0000000000fe00000000007f000000000000000000000000007ffffffff0003ffffffff8001ffffffffffff000000001fff800000000fffc00000000000000000000000001ffffffe00000fffffff000007fffffffffffc07fffffffffe03ffffffffff01fffff0000000000000000000000000000000000000000000000000fffff8001ffffffffc000ffffffffe0007ffe000000000000000007f00000000003f80000000001fc00001fffff000007ffffff800003ffffffc00001fc00000000000000000fffc000000007ffe000000003fff0003ffffe0000001fffff0000000fffff8000000000000000000000001fffff0000000fffff80000007ffffc00000000000000000000000000000000000000000000000000000000000000007fffffffffe03fffffffffffe00000000007f00000000003f80000000001fc00000000000000000000000001ffffffffc000ffffffffffff800000000fffc000000007ffe000000003fff000000000000000000000000007ffffff800003fffffffffffe03ffffffffff01ffffffffff80ffffffffffc07ffffc0000000000000000000000000000000000007ffffc000ffffffffe0007ffffffff0003ffffffff8001fff800000000000000001fc0000000000fe00000fffff800003ffffffc00001ffffffe00000fffffff000007f000000000000000003fff000000001fff8001fffff0000000fffff80000007ffffc0000003ffffe0000000000000000000000007ffffc0000003ffffe00000000000000000000000000000000000000000000000000000000000000000000000000001ffffffffffff00000000003f80000000001fc0000000000fe00000000007f000000000000000000000000007fffffffffffc000000007ffe000000003fff000000001fff800000000fffc00000000000000000000000001ffffffffffff01ffffffffff80ffffffffffc07fffffffffe03ffffffffff01fffff0000000000000000000000003ffffe0007ffffffff0003ffffffff8001ffffffffc000ffffffffe0007ffe000000000000000007f000007ffffc00001ffffffe00000fffffff000007ffffff800003ffffffc00001fc00000000000000000fffc000fffff80000007ffffc0000003ffffe0000001fffff0000000fffff8000000000000000000000001fffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000003f80000000001fc0000000000fe00000000007f00000000003f80000000001fc00000000000000000000007ffe000000003fff000000001fff800000000fffc000000007ffe000000003fff000000000000000000000fffff80ffffffffffc07fffffffffe03ffffffffff01ffffffffff80ffffffffffc07ffffc000000000001fffff0003ffffffff8001ffffffffc000ffffffffe0007ffffffff0003ffffffff8001fff8000000000003ffffe00000fffffff000007ffffff800003ffffffc00001ffffffe00000fffffff000007f0000000000007ffffc0000003ffffe0000001fffff0000000fffff80000007ffffc0000003ffffe0000000000000000000,
  0x1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c38000000000000183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c18300000000000001020408102040810204081020408102040810204081020408102040810204081020408102000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c780000000000007cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf8000000000000fdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdf83870e1c3870e00000000000070e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c478f1e3c78f1c00000000000060c183060c183060c183060c183060c183060c183060c183060c183060c18cf9f3e7cf9f380000000000004081020408102040810204081020408102040810204081020408102040811dfbf7efdfbf700000000000000000000000000000000000000000000000000000000000000000000000000183060c18306000000000000f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c0102040810204000000000001f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7c0000000000000000000000003f7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efc1c3870e1c3870e1c3870e1c380000000000003870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1e3c78f1e3c78f1e3c78f1e3c7000000000000478f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3e7cf9f3e7cf9f3e7cf9f3e7ce000000000000cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7efdfbf7efdfbf7efdfbf7efdc000000000001dfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7ee0c183060c183060c183060c18000000000000183060c183060c183060c183060c183060c183060c183060c0810204081020408102040810000000000000102040810204081020408102040810204081020408102040800000000000000000000000000000000000000000000000000000000000000000000000000000000000000e1c3870e1c3870e1c3870e1dc3870e1c38700000000000000e1c3870e1c3870e1c3870e1c3870e1c3870f1e3c78f1e3c78f1e3c78f1e3983060c1830600000000000011e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1f3e7cf9f3e7cf9f3e7cf9f3e710204081020400000000000033e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3f7efdfbf7efdfbf7efdfbf7ee00000000000000000000000077efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7060c183060c183060c183060fc78f1e3c78f0000000000000060c183060c183060c183060c183060c18306040810204081020408102040fcf9f3e7cf9f00000000000000408102040810204081020408102040810204000000000000000000000000fdfbf7efdfbf0000000000000000000000000000000000000000000000000070e1c3870e1c3870e1c3870ee1c3870e1c3870e1c3870e1c00000000000003870e1c3870e1c3870e1c3878f1e3c78f1e3c78f1e3c78f1cc183060c183060c183060c18000000000000478f1e3c78f1e3c78f1e3c78f9f3e7cf9f3e7cf9f3e7cf9f38810204081020408102040810000000000000cf9f3e7cf9f3e7cf9f3e7cf9fbf7efdfbf7efdfbf7efdfbf70000000000000000000000000000000000001dfbf7efdfbf7efdfbf7efdfb83060c183060c183060c18307e3c78f1e3c78f1e3c78f1e3c0000000000000183060c183060c183060c1830204081020408102040810207e7cf9f3e7cf9f3e7cf9f3e7c00000000000001020408102040810204081020000000000000000000000007efdfbf7efdfbf7efdfbf7efc00000000000000000000000000000000000003870e1c3870e1c3870e1c38770e1c3870e1c3870e1c3870e1c3870e1c38700000000000000e1c3870e1c3c78f1e3c78f1e3c78f1e3c78e60c183060c183060c183060c183060c1830600000000000011e3c78f1e3c7cf9f3e7cf9f3e7cf9f3e7cf9c40810204081020408102040810204081020400000000000033e7cf9f3e7cfdfbf7efdfbf7efdfbf7efdfb800000000000000000000000000000000000000000000000077efdfbf7efdc183060c183060c183060c183f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f0000000000000060c183060c18102040810204081020408103f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f00000000000000408102040810000000000000000000000003f7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf00000000000000000000000001c3870e1c3870e1c3870e1c3b870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c00000000000023c78f1e3c78f1e3c78f1e3c73060c183060c183060c183060c183060c183060c183060c1800000000000067cf9f3e7cf9f3e7cf9f3e7ce2040810204081020408102040810204081020408102040810000000000000efdfbf7efdfbf7efdfbf7efdc00000000000000000000000000000000000000000000000000000000000000c183060c183060c183060c1f8f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c0000000000000081020408102040810204081f9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7c0000000000000000000000000000000000001fbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efc000000000000,
  0x3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c387000000000000478f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78e000000000000cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9c000000000001dfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfb8000000000000183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c1830000000000000102040810204081020408102040810204081020408102040810204081020408102040810200000000000000000000000000000000000000000000000000000000000000000000000000000000000001c3870e1c38700000000000000e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3983060c1830600000000000011e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c710204081020400000000000033e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7ce00000000000000000000000077efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfc78f1e3c78f0000000000000060c183060c183060c183060c183060c183060c183060c183060c183060c1fcf9f3e7cf9f00000000000000408102040810204081020408102040810204081020408102040810204081fdfbf7efdfbf00000000000000000000000000000000000000000000000000000000000000000000000000e1c3870e1c3870e1c3870e1c0000000000001c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e0c183060c183060c183060c18000000000000183060c183060c183060c183060c183060c183060c183060c0810204081020408102040810000000000000102040810204081020408102040810204081020408102040800000000000000000000000000000000000000000000000000000000000000000000000000000000000001e3c78f1e3c78f1e3c78f1e3c0000000000003c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3e7cf9f3e7cf9f3e7cf9f3e7c0000000000007cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7efdfbf7efdfbf7efdfbf7efc000000000000fdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7e70e1c3870e1c3870e1c3870e03870e1c3870e00000000000070e1c3870e1c3870e1c3870e1c3870e1c387060c183060c183060c183060c478f1e3c78f1c00000000000060c183060c183060c183060c183060c183060408102040810204081020408cf9f3e7cf9f380000000000004081020408102040810204081020408102040000000000000000000000001dfbf7efdfbf70000000000000000000000000000000000000000000000000f1e3c78f1e3c78f1e3c78f1e0183060c18306000000000000f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1f3e7cf9f3e7cf9f3e7cf9f3e0102040810204000000000001f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3f7efdfbf7efdfbf7efdfbf7e0000000000000000000000003f7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf3870e1c3870e1c3870e1c38701c3870e1c3870e1c3870e1c38000000000001c3870e1c3870e1c3870e1c383060c183060c183060c1830623c78f1e3c78f1e3c78f1e3c7000000000000183060c183060c183060c183020408102040810204081020467cf9f3e7cf9f3e7cf9f3e7ce0000000000001020408102040810204081020000000000000000000000000efdfbf7efdfbf7efdfbf7efdc00000000000000000000000000000000000078f1e3c78f1e3c78f1e3c78f00c183060c183060c183060c18000000000003c78f1e3c78f1e3c78f1e3c78f9f3e7cf9f3e7cf9f3e7cf9f00810204081020408102040810000000000007cf9f3e7cf9f3e7cf9f3e7cf9fbf7efdfbf7efdfbf7efdfbf0000000000000000000000000000000000000fdfbf7efdfbf7efdfbf7efdf9c3870e1c3870e1c3870e1c380e1c3870e1c3870e1c3870e1c3870e1c3870e00000000000070e1c3870e1c183060c183060c183060c18311e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1c00000000000060c183060c1810204081020408102040810233e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3800000000000040810204081000000000000000000000000077efdfbf7efdfbf7efdfbf7efdfbf7efdfbf70000000000000000000000003c78f1e3c78f1e3c78f1e3c78060c183060c183060c183060c183060c18306000000000000f1e3c78f1e3c7cf9f3e7cf9f3e7cf9f3e7cf80408102040810204081020408102040810204000000000001f3e7cf9f3e7cfdfbf7efdfbf7efdfbf7efdf80000000000000000000000000000000000000000000000003f7efdfbf7efce1c3870e1c3870e1c3870e1c070e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c38000000000000c183060c183060c183060c188f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c700000000000008102040810204081020408119f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7ce0000000000000000000000000000000000003bf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdc000000000001e3c78f1e3c78f1e3c78f1e3c03060c183060c183060c183060c183060c183060c183060c18000000000003e7cf9f3e7cf9f3e7cf9f3e7c02040810204081020408102040810204081020408102040810000000000007efdfbf7efdfbf7efdfbf7efc0000000000000000000000000000000000000000000000000000000000000⟩

theorem p543_right : p543.Right d543 := by constructor <;> decide +kernel

def s543_0 : ℕ × ℕ × ℕ := (0x618410610008608c3860000000800040821020801020820820800820810c20800c20401c20400800000,
    0x1020c70000800820821060800c20821820000081040020872041800020861060800030821000000030800,
    0x10c0000021c010e0000820801860020820401000860810001060000830c21820020820800820061820400)
set_option maxRecDepth 100000 in
theorem r543_0 : d543.runF (ends p543 []) [
    3856,3946,4128,4951,513,1501,1787,2147,2417,3962,4576,4,693,876,1506,2427,2782,3877,3967,4581,4,1503,1787,2147,2417,
    3962,4576,4,4,1501,1787,2147,2417,3962,4576,4] [s543_0] = true := by
  decide +kernel
theorem x543_0 : Excl d543 s543_0 :=
  runF_sound d543_right (ends_sound d543_right p543_right exc0) r543_0

def s543_1 : ℕ × ℕ × ℕ := (0x1041841870c01060861860800000800040861020801020820820800820810c20800c20401c20400800000,
    0x1020c70041000820821060000c20821820000001060020870041820020861060810030820820400070800,
    0x60000021c01860000820801c60020820401c20860810001060040830c21860020820801000061820400)
set_option maxRecDepth 100000 in
theorem r543_1 : d543.runF (ends p543 []) [
    4038,4591,4681,4863,4216,1428,2418,4,1511,2157,2967,3957,4481,4571,3867,4,876,1506,2242,2782,3052,3772,3862,4566,
    4582,2422,4,1787,2147,2237,2417,3857,4471,4561,4,1787,2147,2237,2417,4126,4216,4471,4561,4846,4] [s543_1] = true := by
  decide +kernel
theorem x543_1 : Excl d543 s543_1 :=
  runF_sound d543_right (ends_sound d543_right p543_right exc0) r543_1

def s543_2 : ℕ × ℕ × ℕ := (0x1061c41871c018608e3860800000800040861020801020820820800820810c20800c20401c20400800000,
    0x1020c70041800820821060800c20821820400081060020872041820020861060810030821820400070800,
    0x10e0000021c018e0000820801c60020820401c20860810001060040830c21860020820801c20061820400)
set_option maxRecDepth 100000 in
theorem r543_2 : d543.runF (ends p543 [s543_0,s543_1]) [
    4833,1787,2147,2237,2417,3766,3946,3962,4036,4217,4471,4486,4561,4576,4666,4,4503,2962,4563,4126,0,4308,4773,9,1501,
    1787,2147,2417,3976,4066,4127,4217,4,1411,1427,1501,1787,2147,2417,3976,4066,4,3978,4126,0,4068,4126,0,5043,9,1411,
    1427,1787,2147,2237,2417,4471,4561,4] [s543_2] = true := by
  decide +kernel
theorem x543_2 : Excl d543 s543_2 :=
  runF_sound d543_right (ends_sound d543_right p543_right (exc1 x543_0 (exc1 x543_1 exc0))) r543_2

def s543_3 : ℕ × ℕ × ℕ := (0x1061c41871c038608e3860800000800040861061801020821861800820810c20800c20401c20400800000,
    0x1021c72041800861821060801c60821820400081060020872041820020861060810030821820400070800,
    0x10e0001021c018e0041820801c60061820401c208608100010e0040830c21860020820801c20061820400)
set_option maxRecDepth 100000 in
theorem r543_3 : d543.runF (ends p543 [s543_2]) [
    1968,2161,2793,2146,0,4338,1787,2147,2237,2417,3767,3857,3947,4037,4471,4561,4831,4846,4936,4,9,3768,2793,4047,4136,
    5,5043,2171,4038,4221,4341,4863,696,876,1342,1506,2242,2782,3052,3862,4566,4582,2422,4,1246,0,1246,0,1246,0,2962,
    4836,2058,4308,696,876,1506,2782,3052,3981,4041,4071,4132,4222,4671,4687,2422,3856,4491,4,1246,0,4132,4221,5] [s543_3] = true := by
  decide +kernel
theorem x543_3 : Excl d543 s543_3 :=
  runF_sound d543_right (ends_sound d543_right p543_right (exc1 x543_2 exc0)) r543_3

def s543_4 : ℕ × ℕ × ℕ := (0x1061841871c018608e3860002043000040871063801020821861800820800c20900c20001c20480800000,
    0x1021cf0041800861861060803ce1807820000081060020872041820020861060810020821020400060810,
    0x10c0081021c018e2041820801c61061820401c23060814081060040820821860020820801820071820400)
set_option maxRecDepth 100000 in
theorem r543_4 : d543.runF (ends p543 []) [
    2242,4773,3626,3951,4476,4308,696,1056,2721,3052,3441,3861,3877,3967,4132,4222,4496,4581,1797,4,701,2427,2951,3446,
    4062,4136,4221,4496,4581,4856,4941,2721,3877,4,4132,4221,5] [s543_4] = true := by
  decide +kernel
theorem x543_4 : Excl d543 s543_4 :=
  runF_sound d543_right (ends_sound d543_right p543_right exc0) r543_4

def s543_5 : ℕ × ℕ × ℕ := (0x1061c41871c038608e3860802043000040871063801060c31861800830800c20900c30001c20480800000,
    0x1021cf2041800861861060803ce1807820400081060020872041820021c71060810020831820400060c10,
    0x10e0081021c018e2041820801c61061820401c230608140810e0040820821860021c20c01c20071c30400)
set_option maxRecDepth 100000 in
theorem r543_5 : d543.runF (ends p543 [s543_4]) [
    2313,3772,3862,3951,5,1683,3772,3862,3951,5,2223,3776,4041,10,963,3776,5,2433,3776,4041,10,4338,3776,5,4833,3776,5,
    3768,4038,4596,4691,5043,701,2427,2967,3446,3626,3957,4136,4221,4481,4566,4851,2721,4,696,1056,2242,2721,3052,3441,
    3621,3862,4132,4222,4481,4566,1797,4,4226,4316,10,9] [s543_5] = true := by
  decide +kernel
theorem x543_5 : Excl d543 s543_5 :=
  runF_sound d543_right (ends_sound d543_right p543_right (exc1 x543_4 exc0)) r543_5

def s543_6 : ℕ × ℕ × ℕ := (0x1061c41871c038608e3860800000800040871063801060c31861800830c10c20800c3040bc20400800000,
    0x1021c72041800861821060803c60821820400081060020872041820021c71060810030c31820400078c12,
    0x10e0081021c018e0041820801c60061820401c208608100010e0040830e21860021c30c01c20071c30480)
set_option maxRecDepth 100000 in
theorem r543_6 : d543.runF (ends p543 [s543_3]) [
    2221,2311,2941,768,2796,962,1591,0,2718,966,1337,2056,0,2433,2801,1786,0,1698,9,2793,3776,5,2163,881,1246,0,2073,
    966,1246,0,1608,1247,1411,1427,1681,1787,1967,2147,2237,2417,3976,4066,4336,4471,4561,4831,961,3768,4126,4216,4306,
    4591,4677,4846,4936,3947,4,4127,4217,4307,4592,4682,4772,4,4076,4503,4053,4136,4311,10,877,966,5,4047,4136,4311,10] [s543_6] = true := by
  decide +kernel
theorem x543_6 : Excl d543 s543_6 :=
  runF_sound d543_right (ends_sound d543_right p543_right (exc1 x543_3 exc0)) r543_6

def s543_7 : ℕ × ℕ × ℕ := (0x1041000830c01040021820800043000000011043000020431041000810411040800410409000000610200,
    0x10410400410010410410400038c1001000000000020000438040820010430020810018410820400038410,
    0x20081061000862041040000c21041000000c21040000001040000810619040000410411000010c30408)
set_option maxRecDepth 100000 in
theorem r543_7 : d543.runF (ends p543 []) [
    138,1692,2227,2707,3862,4481,4566,4,1788,1502,1982,2702,3857,4471,4561,4,3438,771,1507,1692,3862,4481,4566,4,873,4,
    1251,1692,1987,2227,3862,4481,4566,4] [s543_7] = true := by
  decide +kernel
theorem x543_7 : Excl d543 s543_7 :=
  runF_sound d543_right (ends_sound d543_right p543_right exc0) r543_7

def s543_8 : ℕ × ℕ × ℕ := (0x608418610008208c3040000043000000011043000020431041000810411040800410409000000610200,
    0x10410400008010410400608038c100082000008104000043a041020010431040800018411000000038410,
    0x10c00810610010c2041040001841041000001801040000000020000810619820000410410820010c30408)
set_option maxRecDepth 100000 in
theorem r543_8 : d543.runF (ends p543 []) [
    4951,873,2703,1053,4668,1246,1502,1682,3962,4,4,1502,3962,4576,4666,4,1507,2317,3877,3967,4671,4687,1687,4,1692,
    2232,3432,4062,4586,4676,2712,3972,4] [s543_8] = true := by
  decide +kernel
theorem x543_8 : Excl d543 s543_8 :=
  runF_sound d543_right (ends_sound d543_right p543_right exc0) r543_8

def s543_9 : ℕ × ℕ × ℕ := (0x1061801871c01860823860802043000000011043000020431041000810411040800410409000000610200,
    0x10410c00418010410410608038c100182000000002000043a041820010431060810018411820400038410,
    0x10e0081061001862041040001c21041000000c23040000001060000810619860000410411820010c30408)
set_option maxRecDepth 100000 in
theorem r543_9 : d543.runF (ends p543 [s543_7]) [
    3978,4126,0,4863,3768,4591,4681,5043,4216,3618,1052,1502,1682,1982,2702,3857,4471,4561,4,9,1052,1502,1682,1982,2702,
    2882,3857,4471,4561,4,1052,1502,1682,1982,2702,2882,4216,4306,4471,4561,4936,4,1052,1502,1682,1982,2702,2882,4471,
    4561,4] [s543_9] = true := by
  decide +kernel
theorem x543_9 : Excl d543 s543_9 :=
  runF_sound d543_right (ends_sound d543_right p543_right (exc1 x543_7 exc0)) r543_9

def s543_10 : ℕ × ℕ × ℕ := (0x1061c41871c018608e3860802043000000011043000020431041000810411040800410409000000610200,
    0x10410c00418010410410608038c100182040008106000043a041820010431060810018411820400038410,
    0x10e00810610018e2041040001c61041000001c23040000001060000810619860000410411c20010c30408)
set_option maxRecDepth 100000 in
theorem r543_10 : d543.runF (ends p543 [s543_9,s543_8]) [
    4833,1052,1502,1682,1982,2702,2882,3766,3946,3962,4036,4217,4471,4486,4561,4576,4666,4,4038,9,2892,4473,4126,0,4563,
    4126,0,4128,4503,3856,3946,4308,9,1052,1502,1682,1982,2702,3962,4576,4666,4,1052,1502,1682,1982,2702,3976,4066,4217,
    4307,4,1052,1502,1682,1982,2702,3976,4066,4] [s543_10] = true := by
  decide +kernel
theorem x543_10 : Excl d543 s543_10 :=
  runF_sound d543_right (ends_sound d543_right p543_right (exc1 x543_9 (exc1 x543_8 exc0))) r543_10

def s543_11 : ℕ × ℕ × ℕ := (0x1061c41871c038608e3860802043000000011043000020430861800810411860900410409000000610200,
    0x10408e20418010618410608038e100582040008106000043a041820010431060810018411820400038410,
    0x10e00810610018e2041860001c61040820001c230408040010e0000810619860000410411c20010c30408)
set_option maxRecDepth 100000 in
theorem r543_11 : d543.runF (ends p543 []) [
    2073,3616,4128,4503,4836,4956,4308,141,771,1507,2317,2707,3981,4041,4071,4671,4687,1687,3856,4,2146,0,2146,0,4566,
    4038,141,771,1507,2317,2707,3772,3862,3952,4221,4237,4311,4476,4941,4957,1687,4,2146,0,3981,4773,3873,4132,4221,5,
    1346,1436,10,4132,4221,5] [s543_11] = true := by
  decide +kernel
theorem x543_11 : Excl d543 s543_11 :=
  runF_sound d543_right (ends_sound d543_right p543_right exc0) r543_11

def s543_12 : ℕ × ℕ × ℕ := (0x1061c41871c038608e3860802043000000011043000060c31861800830811860900410409000000610280,
    0x10418e20418010618410608038e100582040008106000043a041820011c31060810038813820400038410,
    0x10e00810610018e2041860001c61041820001c230408040010e0000830619860001c20411c20010c3040a)
set_option maxRecDepth 100000 in
theorem r543_12 : d543.runF (ends p543 []) [
    1338,3776,5,1968,316,1062,1501,1606,0,2058,766,1507,1696,0,1683,766,872,1502,1982,2146,2162,2222,2702,2882,3976,
    4066,4336,4471,4561,4831,3768,4126,4216,4306,4591,4677,4846,4936,3947,4,4127,4217,4307,4592,4682,4772,4,4038,3768,
    4136,4311,10,2227,2316,5,3776,4136,4311,10] [s543_12] = true := by
  decide +kernel
theorem x543_12 : Excl d543 s543_12 :=
  runF_sound d543_right (ends_sound d543_right p543_right exc0) r543_12

def s543_13 : ℕ × ℕ × ℕ := (0x1061841871c018608c3860802043000000011043000060431861800810411c60900410408c20080610280,
    0x61cf00418018618410608038e100782000008104000043a041820011431060810018413820400038410,
    0x10e00810608018e2041860801c61041820401c03040814081060000810619860001410411820010c3040a)
set_option maxRecDepth 100000 in
theorem r543_13 : d543.runF (ends p543 []) [
    3522,4503,3866,4566,4128,701,776,1692,2232,3432,3956,4062,4317,4586,4671,4852,2721,3877,4,141,321,696,771,1507,2317,
    2721,3427,3877,3951,3967,4221,4311,4586,4671,4856,4941,1062,4,4226,4316,10] [s543_13] = true := by
  decide +kernel
theorem x543_13 : Excl d543 s543_13 :=
  runF_sound d543_right (ends_sound d543_right p543_right exc0) r543_13

def s543_14 : ℕ × ℕ × ℕ := (0x1061c41871c038608e38608020430000000110c3001060c31861800830c11c60900c30408c20080610280,
    0x61cf20418018e18410608038e1007820400081060000c7a041820031c31060810038c13820400038410,
    0x10e00810608018e20c1860801c61041820401c230408140810e0000830e19860001c30c11c20011c3040a)
set_option maxRecDepth 100000 in
theorem r543_14 : d543.runF (ends p543 [s543_13]) [
    2328,3776,5,2523,3776,5,2808,3772,3862,3951,5,1608,3772,3862,3951,5,978,1692,3776,5,1068,3866,3956,4046,10,1698,
    3776,4041,10,4833,3776,5,4338,3776,5,4038,321,3768,4596,4691,4863,141,696,771,1507,2317,2721,3427,3517,3862,4221,
    4311,4481,4566,4941,1062,4,701,776,1692,2232,3432,3522,3957,4317,4481,4566,4852,2721,4132,4,4132,4221,5,9] [s543_14] = true := by
  decide +kernel
theorem x543_14 : Excl d543 s543_14 :=
  runF_sound d543_right (ends_sound d543_right p543_right (exc1 x543_13 exc0)) r543_14

def s543_15 : ℕ × ℕ × ℕ := (0x1061c41870c03860861820802043800040861063801020c31861800830c11c60900c3040b000000610281,
    0x10418f20418010618610608038e1825820400001060000c78041820030c70060810038c32820400078c03,
    0x20081061001862041860001c61061820001c238608140010e0040830e19860020c30c11c20061c3048b)
set_option maxRecDepth 100000 in
theorem r543_15 : d543.runF (ends p543 []) [
    976,1066,2778,1968,4047,4136,5,3862,3951,5,1346,1421,1976,4346,4841,4038,2061,2696,4596,4691,4863,141,771,1251,1431,
    2151,2707,2976,3156,3517,3862,4221,4311,4481,4566,4941,2526,4,776,1256,1436,2156,2531,2892,2981,3161,3432,3957,4317,
    4481,4566,4852,1987,4132,4,4226,4316,10] [s543_15] = true := by
  decide +kernel
theorem x543_15 : Excl d543 s543_15 :=
  runF_sound d543_right (ends_sound d543_right p543_right exc0) r543_15

def s543_16 : ℕ × ℕ × ℕ := (0x1061c41861c038608e3860000000800040821063801020c31861800830c11c60800c3040bc20400610281,
    0x1061c72041801861821060803c60821820400081060000c7a041820030c71060800038c33020400038c03,
    0x10c0081061c018e0041860801c600618204018208608100010e0000830e19860020c30c11c20061c3048b)
set_option maxRecDepth 100000 in
theorem r543_16 : d543.runF (ends p543 []) [
    2221,2311,1353,696,1416,1431,2151,4041,4136,5,2793,621,5,2163,3866,3956,4046,10,2076,4341,4836,4773,1451,3951,4476,
    4308,141,696,771,1972,2782,3052,3861,3877,3967,4132,4222,4496,4581,2526,4,521,701,776,1421,2157,2531,2697,3057,4062,
    4136,4221,4496,4581,4856,4941,1252,3877,4,4132,4221,5] [s543_16] = true := by
  decide +kernel
theorem x543_16 : Excl d543 s543_16 :=
  runF_sound d543_right (ends_sound d543_right p543_right exc0) r543_16

def s543_17 : ℕ × ℕ × ℕ := (0x1061c41871c038608e3860002043800040861063801020c31861800830c11c60900c3040bc20480610281,
    0x1061cf2041801861861060803ce1827820400081060000c7a041820030c71060810038c33020400078c03,
    0x10c0081061c018e2041860801c61061820401c238608140810e0040830e19860020c30c11c20061c3048b)
set_option maxRecDepth 100000 in
theorem r543_17 : d543.runF (ends p543 [s543_16]) [
    2976,4563,516,621,1251,5,3408,9,516,4341,4836,1443,976,1066,2061,2781,4773,3522,3951,4476,4128,776,1256,2156,2531,
    3161,3432,4062,4317,4496,4581,4852,1987,3877,4,141,621,771,1251,2151,2707,3156,3861,3877,3967,4221,4311,4496,4581,
    4856,4941,2526,4,4132,4221,5,4132,4221,5] [s543_17] = true := by
  decide +kernel
theorem x543_17 : Excl d543 s543_17 :=
  runF_sound d543_right (ends_sound d543_right p543_right (exc1 x543_16 exc0)) r543_17

def s543_18 : ℕ × ℕ × ℕ := (0x1061c41871c038608e38608020438000408610e3801060c31861800830c11c60900c3040bc20480610281,
    0x1061cf20418018e1861060803ce1827820400081060000c7a041820031c71060810038c33820400078c03,
    0x10e0081061c018e20c1860801c61061820401c238608140810e0040830e19860021c30c11c20061c3048b)
set_option maxRecDepth 100000 in
theorem r543_18 : d543.runF (ends p543 [s543_15,s543_17]) [
    2808,3772,3862,3951,5,2433,701,1353,316,332,976,1051,1501,1606,0,1421,2157,3776,4041,10,3768,521,4068,1256,1416,
    2151,10,723,9,4346,4841,3408,2171,2221,2311,4038,1446,2076,4596,4691,5043,701,776,1421,2157,2531,2697,2967,3057,
    3957,4136,4221,4481,4566,4851,1252,4,141,696,771,1252,1972,2782,2962,3052,3862,4132,4222,4481,4566,2526,4,4226,4316,
    10,4047,4136,5,9] [s543_18] = true := by
  decide +kernel
theorem x543_18 : Excl d543 s543_18 :=
  runF_sound d543_right (ends_sound d543_right p543_right (exc1 x543_15 (exc1 x543_17 exc0))) r543_18

def s543_19 : ℕ × ℕ × ℕ := (0x1061c41871c038608e38608020438000408710e3801060c31861800830c11c60900c3040bc20480610281,
    0x1061cf20418018e1861060803ce1827820400081060000c7a041820031c71060810038c33820400078c13,
    0x10e0081061c018e20c1860801c61061820401c238608140810e0040830e19860021c30c11c20071c3048b)
set_option maxRecDepth 100000 in
theorem r543_19 : d543.runF (ends p543 [s543_10,s543_11,s543_12,s543_14,s543_18]) [
    2943,2686,2776,3406,513,3776,4041,4136,5,723,976,1066,1413,2331,2521,2716,2792,1246,0,2523,1341,1501,1606,0,2808,
    2331,2716,0,1593,2163,1966,1338,1246,0,4338,1052,1502,1682,1982,2702,2882,3767,3857,3947,4037,4471,4561,4831,4846,
    4936,4,9,9,9,9,9] [s543_19] = true := by
  decide +kernel
theorem x543_19 : Excl d543 s543_19 :=
  runF_sound d543_right (ends_sound d543_right p543_right (exc1 x543_10 (exc1 x543_11 (exc1 x543_12 (exc1 x543_14 (exc1 x543_18 exc0)))))) r543_19

def s543_20 : ℕ × ℕ × ℕ := (0x1061c41871c038608e38608020438000408710e3801060c31861800830c11c70900c3060bc20480e10281,
    0x1061cf20418018e1c61060803ce1827820400081060020c7a041820031c71060810038e33820400078c13,
    0x10e0081061c018e20c1860801c61061830401c238608140810e0040830e39860021c30e11c20071c3048b)
set_option maxRecDepth 100000 in
theorem r543_20 : d543.runF (ends p543 [s543_6,s543_5,s543_19]) [
    858,3408,2221,2311,2726,2801,766,1501,0,2981,1353,2236,2958,766,0,766,0,3866,3956,4046,10,1323,2943,2436,2686,2776,
    2331,2881,1411,0,3621,1068,2881,3513,1411,0,1411,0,3772,3862,3951,5,348,1351,1441,2808,966,1246,1981,0,3408,9,1608,
    9,1698,2958,4038,3768,4136,4311,10,876,5,3776,4136,4311,10,3866,3956,4046,10,3161,2943,1053,3768,4047,4136,5,4041,
    4136,5,3866,3956,4046,10,3776,4041,10,9] [s543_20] = true := by
  decide +kernel
theorem x543_20 : Excl d543 s543_20 :=
  runF_sound d543_right (ends_sound d543_right p543_right (exc1 x543_6 (exc1 x543_5 (exc1 x543_19 exc0)))) r543_20

def s543_21 : ℕ × ℕ × ℕ := (0x30e1c43871c038608e38608020438000408710e3801060c31861800830c11c70900c3060bc20480e10281,
    0x1061cf20c18018e1c63060803ce1827820400081060020c7a0c1820031c71060810038e33820400078c13,
    0x10e0081061c038e20c1860801c61061830401c238608140830e0040830e3b860021c30e11c20071c3048b)
set_option maxRecDepth 100000 in
theorem r543_21 : d543.runF (ends p543 [s543_20]) [
    4698,4968,141,246,511,621,0,5058,141,251,511,626,0,858,516,626,1256,1501,0,1323,141,246,766,876,1411,0,2433,141,251,
    516,626,0,2808,141,246,511,621,0,1068,721,2778,4126,0,4061,10,3408,2221,2311,1356,2171,3876,5,1443,2223,4126,0,3876,
    5,3876,5,4968,2943,2436,2686,2776,1611,2331,1076,1447,3766,0,516,1068,617,2692,3766,0,621,1251,5,5058,3408,2221,
    2311,2726,2801,2171,1356,1617,3776,4036,10,146,326,1353,242,2322,3766,0,341,1061,10,9] [s543_21] = true := by
  decide +kernel
theorem x543_21 : Excl d543 s543_21 :=
  runF_sound d543_right (ends_sound d543_right p543_right (exc1 x543_20 exc0)) r543_21

def s543_22 : ℕ × ℕ × ℕ := (0x30e1c43871c038708e38708020438000408710e3801060c31861800830c11c70900c3060bc20480e10281,
    0x1061cf20c18018e1c63060c03ce1827820400081060020c7a0c1820031c71060c10038e33820400078c13,
    0x10e0081061c038e20c1860801c71061830401c238608140830e0040830e3b860021c30e11c30071c3048b)
set_option maxRecDepth 100000 in
theorem r543_22 : d543.runF (ends p543 [s543_21]) [
    4203,696,3843,141,246,511,621,0,348,707,771,966,1686,2231,2692,3766,0,516,2223,2686,3772,3862,3951,5,621,1251,5,
    3843,321,521,4968,141,246,621,0,5058,141,251,626,0,858,141,621,1251,5,1323,701,1056,10,2433,141,251,626,0,2808,141,
    246,621,0,2223,2686,2776,1353,4126,0,342,4136,4311,10,723,332,2781,1976,4132,4221,5,2688,1068,4126,0,4132,4221,5,
    4132,4221,5,9] [s543_22] = true := by
  decide +kernel
theorem x543_22 : Excl d543 s543_22 :=
  runF_sound d543_right (ends_sound d543_right p543_right (exc1 x543_21 exc0)) r543_22

def s543_23 : ℕ × ℕ × ℕ := (0x30e1cc38f1e03870ce3c70c020438000408710e3801060c31861800830c11c70900c3060bc20480e10281,
    0x1061cf20c18018e1c63060c03ce1827830400083060020c7a0c1830031c73060c10038e33830408078c13,
    0x30e0081061c038f20c1860803c71061830401e338608140830e0040830e3b870021c30e11c30071c3048b)
set_option maxRecDepth 100000 in
theorem r543_23 : d543.runF (ends p543 [s543_22]) [
    4608,2227,2686,516,1068,617,1596,5,621,1251,4126,0,4788,2787,2941,146,701,776,1353,242,716,1436,10,251,881,4126,0,
    3753,701,716,976,1256,2778,766,872,1501,0,2322,4126,0,3933,141,246,721,771,966,2223,1247,1966,0,2692,4126,0,4458,
    521,866,348,617,966,2221,2686,5,2223,1441,1972,2057,2686,0,621,1251,5,4113,146,3843,251,511,626,0,723,242,1326,1346,
    1976,2781,2952,3776,4036,10,326,2778,2221,2311,3776,4041,10,341,1061,10,9] [s543_23] = true := by
  decide +kernel
theorem x543_23 : Excl d543 s543_23 :=
  runF_sound d543_right (ends_sound d543_right p543_right (exc1 x543_22 exc0)) r543_23

def s543_24 : ℕ × ℕ × ℕ := (0x30e1cc38f1e03870de3c70c020438000408730e3801061c31861800830c11c70d00c3060bc20480e10281,
    0x1063cf20c18018e1c63060c03cf1827830404083060020c7a0c1830031c73060c10078e33830408078c13,
    0x31e0081061c038f20c1870803c710e1830401e338608140830e0041830e3b870021c30e11c30071c3048b)
set_option maxRecDepth 100000 in
theorem r543_24 : d543.runF (ends p543 [s543_23]) [
    1233,3761,3776,4091,3618,141,246,0,3423,321,4076,4053,341,1061,10,516,5,2221,1068,1321,0,516,5,2343,3876,3936,3981,
    4086,521,318,621,0,243,4038,621,1251,5,626,1256,1681,1696,1786,0,617,2778,1696,0,2966,10,2898,3761,4061,4076,4091,
    321,513,141,246,0,618,3768,341,1061,10,336,707,1056,1246,1336,0,332,2223,1981,0,3516,5,4083,2943,2686,2776,776,1076,
    1447,1501,5,516,1068,617,1972,2057,2686,0,621,1251,5,9] [s543_24] = true := by
  decide +kernel
theorem x543_24 : Excl d543 s543_24 :=
  runF_sound d543_right (ends_sound d543_right p543_right (exc1 x543_23 exc0)) r543_24

def s543_25 : ℕ × ℕ × ℕ := (0x30e1cc38f1e03870de3c70c020478020408730e3801061c318f1801830c19c70d00c3860be20480e10281,
    0x1063cfa0c18038e1c73060c07cf1827830404083060021cfa0c1830031c7b060c10078e33830408078e13,
    0x31e4083061c038f20c1870803c710e1830401e33860c142830e0041830e3b870021c78e11c300f1c3068b)
set_option maxRecDepth 100000 in
theorem r543_25 : d543.runF (ends p543 [s543_24]) [
    678,4206,4311,326,3408,976,1692,2221,2236,0,341,1061,10,1488,1351,1411,2086,2776,3761,3776,3841,3866,3931,3956,4046,
    10,2043,1066,1351,1801,2221,3761,3772,3846,3862,3951,5,3258,4206,4317,516,348,617,1972,2057,2686,0,621,1251,5,1803,
    721,2776,3761,3776,3841,3866,3931,3956,4046,10,2088,346,2221,2311,2776,3761,3772,3846,3862,3951,5,3453,4121,4132,
    146,326,723,242,1692,2221,2236,0,341,1061,10,948,3936,4041,4086,2973,326,10,2958,516,3981,3873,621,1251,5,326,10,
    2776,1353,766,0,326,10,9] [s543_25] = true := by
  decide +kernel
theorem x543_25 : Excl d543 s543_25 :=
  runF_sound d543_right (ends_sound d543_right p543_right (exc1 x543_24 exc0)) r543_25

def s543_26 : ℕ × ℕ × ℕ := (0x30e1cc38f1e03870de3c70c020c78020408730e3c01061c3b8f1c01870e19c70d00c3860be20480e10285,
    0x10e3cfa0c18038e3c73060c07cf1c37830404083060021cfa0c1830071c7b060c10078e3b83040807ce1b,
    0x31e4083061c038f20c3870803c730e1c30401e33870c142830e0041870e3f870021c78e11c300f1e3868b)
set_option maxRecDepth 100000 in
theorem r543_26 : d543.runF (ends p543 [s543_25]) [
    2671,1953,976,1066,1441,1711,1801,2206,2941,3761,1428,521,3776,5,516,5,3528,36,3761,3936,4047,4116,141,723,242,3772,
    4136,5,246,771,876,1506,5,2206,1578,976,1351,1441,2086,2176,3406,3761,873,321,3776,5,326,10,1713,676,721,1411,2221,
    2311,2686,2776,3761,2418,2242,3776,5,2966,10,2178,31,346,766,2221,2311,2686,2776,3761,2703,2892,3776,5,2886,3431,10,
    33,4121,4136,516,2943,1441,1972,2057,2686,0,621,1251,5,9] [s543_26] = true := by
  decide +kernel
theorem x543_26 : Excl d543 s543_26 :=
  runF_sound d543_right (ends_sound d543_right p543_right (exc1 x543_25 exc0)) r543_26

def s543_27 : ℕ × ℕ × ℕ := (0x70e1dc78f1e03870fe3c70c020c78020418730e3c01061c3b8f1c01870e1bc70d01c3860be30480e18285,
    0x30e3cfe0c18038f3c73060c07cf1c37830604183060061cfe0c1830071e7b060c10079e3b83040807ce1b,
    0x71e40830e1c078f20c3870c03c730e1c30401e33870c142870e0041871e3f870061c78e19c380f1e3868b)
set_option maxRecDepth 100000 in
theorem r543_27 : d543.runF (ends p543 [s543_26]) [
    4713,36,141,231,246,516,606,621,0,4803,36,146,231,251,521,606,626,0,4098,36,141,231,246,516,606,621,0,5073,36,141,
    231,246,516,606,621,0,228,681,2046,3531,3761,3936,4041,4121,521,2206,2943,2686,2776,3776,4136,5,1256,1416,2151,10,
    1456,603,36,951,1496,3066,3761,3776,3846,3866,4116,141,2671,3408,2221,2311,3877,3951,3967,4041,4136,5,246,771,876,
    1506,5,1081,3063,681,3761,3772,3936,4121,521,348,617,4047,4136,5,1256,1416,2151,10,9] [s543_27] = true := by
  decide +kernel
theorem x543_27 : Excl d543 s543_27 :=
  runF_sound d543_right (ends_sound d543_right p543_right (exc1 x543_26 exc0)) r543_27

def s543_28 : ℕ × ℕ × ℕ := (0x70e1dc78f1e03870fe3c78e021c78020c18771e3c030e1c3f8f1e03870e1fc78d01c3860fe38480e18385,
    0x71e3cfe0c18079f3e7b060c07cf1c3f8306041830600e3cfe0c18300f3e7b060c18079f3b83060807cf1f,
    0x71e41870e1c078f61c3870c03c7b0e1c30601e3b870e1c2870e00438f1e3f8700e3c78f1dc380f1e3c68b)
set_option maxRecDepth 100000 in
theorem r543_28 : d543.runF (ends p543 [s543_27]) [
    2448,516,586,606,621,0,2913,31,121,141,231,246,0,1473,41,327,516,586,606,621,0,1938,31,121,141,231,246,0,1818,521,0,
    2193,31,141,0,753,521,586,606,626,1231,1256,0,1308,31,121,141,231,246,766,876,0,2538,521,586,606,626,0,2823,31,121,
    141,231,246,0,123,516,621,1251,5,588,321,1056,10,3168,36,141,246,516,606,621,0,3543,36,141,231,246,511,621,0,3738,
    36,146,231,251,521,606,626,0,3828,36,141,231,246,516,606,621,0,9] [s543_28] = true := by
  decide +kernel
theorem x543_28 : Excl d543 s543_28 :=
  runF_sound d543_right (ends_sound d543_right p543_right (exc1 x543_27 exc0)) r543_28

set_option maxRecDepth 100000 in
theorem r543_29 : d543.runF (ends p543 [s543_28]) [
    21,216,486,506,576,2551,2926,3081,3186,3276,3286,3561,3641,3651,3661,3726,4821,843,516,586,606,621,1231,1251,0,1218,
    31,121,141,231,246,766,876,0,9] [(d543.bs.getD 0 0,d543.bs.getD 1 0,d543.bs.getD 2 0)] = true := by
  decide +kernel
theorem x543_29 : Excl d543 (d543.bs.getD 0 0,d543.bs.getD 1 0,d543.bs.getD 2 0) :=
  runF_sound d543_right (ends_sound d543_right p543_right (exc1 x543_28 exc0)) r543_29

end MixSeven
end OMA.S_g_gasca_maeztu_7

theorem OMA.solution : OMA.R_g_gasca_maeztu_7_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
  classical
  intro A B C Q a0 b0 c0 p q r P N d ne x y z pts
  have H : OMA.S_g_gasca_maeztu_7.CarrierNumbers (fun a b c => a*b*c = 1) (fun x y => y*P = x) A B C :=
    ⟨⟨x.1,y.1,z.1⟩,⟨x.2.1,y.2.1,z.2.1⟩,⟨x.2.2,y.2.2,z.2.2⟩⟩
  exact OMA.S_g_gasca_maeztu_7.MixSeven.mix_claim OMA.S_g_gasca_maeztu_7.MixSeven.d543_right
    OMA.S_g_gasca_maeztu_7.MixSeven.x543_29 H.plain a0 b0 c0 p q r Q pts