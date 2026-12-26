import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Gasca-Maeztu for n = 7, step H3 of R1.H3.R1.H2.R1.H2.R1.H2.R1

Three sets of seven numbers other than 0, with five, four and four positive numbers and many solutions of
a*b*c = 1, each defect at most 9. At most three points are on five lines of solutions.

Outline.
* List each set with the positive numbers first, each sign class by absolute value. Two different solutions
  (i, j, m) of the positions with the same signs are not comparable. This bounds the solutions of each number by
  the longest chains in a table of possible cells.
* On a line, the order of a number a and of -1/a give the order of the other two numbers. So the possible sets of
  five solutions on a line are cliques in a table.
* The logarithms of the absolute values satisfy a linear equation for each known solution. Combinations of these
  equations make two different numbers equal, or give further solutions.
* A certificate splits on single cells until the bounds fail, the equations give a contradiction, or no four sets of
  five cells with at most one common cell are left. The checker is proved correct, and the kernel runs it, in 78 pieces.
* Four complete states are left. There all numbers are powers of one ratio, and four cells of a line give two
  equations for the ratio without a common solution.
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
end MixSeven
namespace MixSeven
open AddSeven Finset
open scoped Classical
abbrev St : Type := (ℕ × ℕ × ℕ) × ℕ
def Dat.yesK (D : Dat) (i j m : ℕ) (S : St) : St := (D.yes i j m S.1,Nat.lor S.2 (2^(49*i+7*j+m)))
def noK (i j m : ℕ) (S : St) : St := (no i j m S.1,S.2)
/-- How often number `v` of the 21 numbers is in cell `n`. -/
def occ (n v : ℕ) : ℕ := (bif Nat.beq (n/49) v then 1 else 0)+(bif Nat.beq (7+n/7%7) v then 1 else 0)+
  (bif Nat.beq (14+n%7) v then 1 else 0)
def co (L : List ℕ) (v : ℕ) : ℕ := L.foldr (fun n s => occ n v+s) 0
def inK (K n : ℕ) : Bool := Nat.blt n 343 && Nat.beq (Nat.land (Nat.shiftRight K n) 1) 1
/-- The equations of the cells `P` and `N` make the numbers `x` and `y` equal. -/
def Dat.sameNum (D : Dat) (S : St) (m x y : ℕ) (P N : List ℕ) : Bool :=
  P.all (inK S.2) && (N.all (inK S.2) && (Nat.blt 0 m && (Nat.blt x 21 && (Nat.blt y 21 && (Nat.beq (x/7) (y/7) &&
    (!Nat.beq x y && ((cls (D.fst (x/7)) (x%7) == cls (D.fst (x/7)) (y%7)) &&
      (List.range 21).all fun v => Nat.beq (co P v+(bif Nat.beq v y then m else 0))
        (co N v+(bif Nat.beq v x then m else 0)))))))))
/-- The equations of the cells `P` and `N` give a solution in cell `n`, which is not in the state. -/
def Dat.newSol (D : Dat) (S : St) (m n : ℕ) (P N : List ℕ) : Bool :=
  P.all (inK S.2) && (N.all (inK S.2) && (Nat.blt 0 m && (Nat.blt n 343 && (bsS D.p D.q D.r n &&
    (Nat.beq (Nat.land (Nat.shiftRight S.1.1 n) 1) 0 &&
      (List.range 21).all fun v => Nat.beq (co P v) (co N v+m*occ n v))))))
variable {p q r : ℕ} {a b c : ℕ → ℝ}
/-- The logarithms of the 21 absolute values. -/
noncomputable def lg (a b c : ℕ → ℝ) (v : ℕ) : ℝ :=
  if v < 7 then Real.log (a v) else if v < 14 then Real.log (b (v-7)) else Real.log (c (v-14))
theorem lg_a (a b c : ℕ → ℝ) {i : ℕ} (h : i < 7) : lg a b c i = Real.log (a i) := by simp [lg,h]
theorem lg_b (a b c : ℕ → ℝ) {i : ℕ} (h : i < 7) : lg a b c (7+i) = Real.log (b i) := by
  simp [lg,show 7+i < 14 by omega]
theorem lg_c (a b c : ℕ → ℝ) (i : ℕ) : lg a b c (14+i) = Real.log (c i) := by
  simp [lg,show ¬14+i < 7 by omega]
/-- Cell `n` is a solution. -/
def SolN (a b c : ℕ → ℝ) (n : ℕ) : Prop := n < 343 ∧ a (n/49)*b (n/7%7)*c (n%7) = 1
theorem cell_log (h : Mix p q r a b c) {n : ℕ} (hn : n < 343) : lg a b c (n/49)+lg a b c (7+n/7%7)+lg a b c (14+n%7) =
    Real.log (a (n/49)*b (n/7%7)*c (n%7)) := by
  have x := h.oa.ne (show n/49 < 7 by omega)
  have y := h.ob.ne (show n/7%7 < 7 by omega)
  have z := h.oc.ne (show n%7 < 7 by omega)
  rw [lg_a _ _ _ (by omega),lg_b _ _ _ (by omega),lg_c,Real.log_mul (mul_ne_zero x y) z,Real.log_mul x y]
theorem sol_log (h : Mix p q r a b c) {n : ℕ} (s : SolN a b c n) :
    lg a b c (n/49)+lg a b c (7+n/7%7)+lg a b c (14+n%7) = 0 := by rw [cell_log h s.1,s.2,Real.log_one]
theorem sum_one (f : ℕ → ℝ) {x : ℕ} (hx : x < 21) (m : ℕ) :
    ∑ v ∈ range 21, ((bif Nat.beq v x then m else 0 : ℕ) : ℝ)*f v = m*f x := by
  rw [sum_eq_single x (fun v _ ne => ?_) fun k => absurd (mem_range.mpr hx) k]
  · rw [show Nat.beq x x = true from Nat.beq_refl x]; rfl
  · rw [show Nat.beq v x = false by rw [← Bool.not_eq_true,Nat.beq_eq]; exact ne]; simp
theorem beq_swap (x v : ℕ) : Nat.beq x v = Nat.beq v x := by
  rw [Bool.eq_iff_iff,Nat.beq_eq,Nat.beq_eq]; exact eq_comm
theorem sum_occ (f : ℕ → ℝ) {n : ℕ} (hn : n < 343) :
    ∑ v ∈ range 21, (occ n v : ℝ)*f v = f (n/49)+f (7+n/7%7)+f (14+n%7) := by
  have e : ∀ v, (occ n v : ℝ)*f v = ((bif Nat.beq v (n/49) then 1 else 0 : ℕ) : ℝ)*f v+
      ((bif Nat.beq v (7+n/7%7) then 1 else 0 : ℕ) : ℝ)*f v+((bif Nat.beq v (14+n%7) then 1 else 0 : ℕ) : ℝ)*f v := by
    intro v
    rw [occ,beq_swap (n/49),beq_swap (7+n/7%7),beq_swap (14+n%7)]; push_cast; ring
  rw [sum_congr rfl fun v _ => e v,sum_add_distrib,sum_add_distrib,sum_one f (by omega),sum_one f (by omega),
    sum_one f (by omega)]
  simp
theorem sum_co (h : Mix p q r a b c) : ∀ L : List ℕ, (∀ n ∈ L, SolN a b c n) →
    ∑ v ∈ range 21, (co L v : ℝ)*lg a b c v = 0
  | [], _ => by simp [co]
  | n :: L, k => by
    have e : ∀ v, (co (n :: L) v : ℝ)*lg a b c v = (occ n v : ℝ)*lg a b c v+(co L v : ℝ)*lg a b c v := fun v => by
      change ((occ n v+co L v : ℕ) : ℝ)*_ = _
      push_cast; ring
    have s := k n List.mem_cons_self
    rw [sum_congr rfl fun v _ => e v,sum_add_distrib,sum_occ _ s.1,sol_log h s,
      sum_co h L fun x hx => k x (List.mem_cons_of_mem _ hx),add_zero]
/-- A state that contains all solutions, and `K` contains only solutions. -/
def GoodK (a b c : ℕ → ℝ) (S : St) : Prop := GoodT a b c S.1 ∧ ∀ n, S.2.testBit n = true → SolN a b c n
def ExclK (D : Dat) (S : St) : Prop := ∀ a b c, Mix D.p D.q D.r a b c → Four a b c → ¬GoodK a b c S
theorem bit_shift (K n : ℕ) : Nat.land (Nat.shiftRight K n) 1 = if K.testBit n then 1 else 0 := by
  change (K >>> n) &&& 1 = _
  rw [Nat.and_one_is_mod,Nat.shiftRight_eq_div_pow,Nat.testBit_eq_decide_div_mod_eq]
  have := Nat.mod_two_eq_zero_or_one (K/2^n)
  rcases this with e | e <;> simp [e]
theorem all_sol {S : St} (g : GoodK a b c S) {L : List ℕ} (h : L.all (inK S.2) = true) : ∀ n ∈ L, SolN a b c n := by
  intro n hn
  have := List.all_eq_true.mp h n hn
  rw [inK,Bool.and_eq_true,Nat.beq_eq,bit_shift] at this
  refine g.2 n ?_
  by_contra k
  rw [if_neg k] at this; exact absurd this.2 (by norm_num)
theorem sameNum_sound {D : Dat} (h : Mix D.p D.q D.r a b c) {S : St} (g : GoodK a b c S) {m x y : ℕ} {P N : List ℕ}
    (k : D.sameNum S m x y P N = true) : False := by
  simp only [Dat.sameNum,Bool.and_eq_true] at k
  obtain ⟨kP,kN,m0,hx,hy,xy,ne,cl,tab⟩ := k
  have m0 : 0 < m := Nat.blt_eq.mp m0
  have hx : x < 21 := Nat.blt_eq.mp hx
  have hy : y < 21 := Nat.blt_eq.mp hy
  have xy : x/7 = y/7 := Nat.eq_of_beq_eq_true xy
  have ne : x ≠ y := fun e => by
    rw [Bool.not_eq_true',← Bool.not_eq_true,Nat.beq_eq] at ne; exact ne e
  have cl := beq_iff_eq.mp cl
  have E : lg a b c x = lg a b c y := by
    have t : ∀ v ∈ range 21, (co P v : ℝ)*lg a b c v+((bif Nat.beq v y then m else 0 : ℕ) : ℝ)*lg a b c v =
        (co N v : ℝ)*lg a b c v+((bif Nat.beq v x then m else 0 : ℕ) : ℝ)*lg a b c v := fun v hv => by
      have := Nat.eq_of_beq_eq_true (List.all_eq_true.mp tab v (List.mem_range.mpr (mem_range.mp hv)))
      rw [← add_mul,← add_mul]; exact congrArg (·*lg a b c v) (by exact_mod_cast this)
    have := sum_congr rfl t
    rw [sum_add_distrib,sum_add_distrib,sum_co h P (all_sol g kP),sum_co h N (all_sol g kN),sum_one _ hx,sum_one _ hy,
      zero_add,zero_add] at this
    exact (mul_left_cancel₀ (by exact_mod_cast m0.ne') this).symm
  have key : ∀ {t : ℕ} {f : ℕ → ℝ} {i j : ℕ}, Ord t f → i < 7 → j < 7 → cls t i = cls t j → i ≠ j →
      Real.log (f i) ≠ Real.log (f j) := by
    intro t f i j o hi hj c n e
    have c : i < t ↔ j < t := by rw [← cls_iff,← cls_iff,c]
    have e : |f i| = |f j| := Real.log_injOn_pos (Set.mem_Ioi.mpr (abs_pos.mpr (o.ne hi)))
      (Set.mem_Ioi.mpr (abs_pos.mpr (o.ne hj))) (by simp only [Real.log_abs]; exact e)
    rcases Nat.lt_or_gt_of_ne n with n | n
    · exact absurd e (o.mono i j n hj (by omega)).ne
    · exact absurd e (o.mono j i n hi (by omega)).ne'
  have t3 : x/7 < 3 := by omega
  have ex : x = 7*(x/7)+x%7 := by omega
  have ey : y = 7*(x/7)+y%7 := by omega
  have n' : x%7 ≠ y%7 := by omega
  have mx : x%7 < 7 := by omega
  have my : y%7 < 7 := by omega
  rw [ex,ey] at E
  generalize x/7 = t at *
  interval_cases t
  · rw [mul_zero,zero_add,zero_add,lg_a _ _ _ mx,lg_a _ _ _ my] at E
    exact key h.oa mx my cl n' E
  · rw [mul_one,lg_b _ _ _ mx,lg_b _ _ _ my] at E
    exact key h.ob mx my cl n' E
  · rw [show 7*2 = 14 from rfl,lg_c,lg_c] at E
    exact key h.oc mx my cl n' E
theorem newSol_sound {D : Dat} (h : Mix D.p D.q D.r a b c) {S : St} (g : GoodK a b c S) {m n : ℕ} {P N : List ℕ}
    (k : D.newSol S m n P N = true) : False := by
  simp only [Dat.newSol,Bool.and_eq_true] at k
  obtain ⟨kP,kN,m0,hn,sg,nb,tab⟩ := k
  have m0 : 0 < m := Nat.blt_eq.mp m0
  have hn : n < 343 := Nat.blt_eq.mp hn
  have E : lg a b c (n/49)+lg a b c (7+n/7%7)+lg a b c (14+n%7) = 0 := by
    have t : ∀ v ∈ range 21, (co P v : ℝ)*lg a b c v = (co N v : ℝ)*lg a b c v+m*((occ n v : ℝ)*lg a b c v) :=
      fun v hv => by
        have := Nat.eq_of_beq_eq_true (List.all_eq_true.mp tab v (List.mem_range.mpr (mem_range.mp hv)))
        rw [this]; push_cast; ring
    have := sum_congr rfl t
    rw [sum_add_distrib,sum_co h P (all_sol g kP),sum_co h N (all_sol g kN),← mul_sum,sum_occ _ hn,zero_add] at this
    exact (mul_eq_zero.mp this.symm).resolve_left (by exact_mod_cast m0.ne')
  rw [cell_log h hn] at E
  have hi : n/49 < 7 := by omega
  have hj : n/7%7 < 7 := by omega
  have hm : n%7 < 7 := by omega
  have sgn : ∀ {t : ℕ} {f : ℕ → ℝ} {i : ℕ}, Ord t f → i < 7 → (cls t i = true ∧ 0 < f i) ∨ (cls t i = false ∧ f i < 0) := by
    intro t f i o hi
    by_cases k : i < t
    · exact Or.inl ⟨cls_iff.mpr k,o.pos i hi k⟩
    · exact Or.inr ⟨by rw [← Bool.not_eq_true,cls_iff]; exact k,o.neg i hi (by omega)⟩
  have pos : 0 < a (n/49)*b (n/7%7)*c (n%7) := by
    unfold bsS at sg
    rcases sgn h.oa hi with ⟨x,x'⟩ | ⟨x,x'⟩ <;> rcases sgn h.ob hj with ⟨y,y'⟩ | ⟨y,y'⟩ <;>
      rcases sgn h.oc hm with ⟨z,z'⟩ | ⟨z,z'⟩ <;> rw [x,y,z] at sg <;> first
      | exact absurd sg (by decide)
      | exact mul_pos (mul_pos x' y') z'
      | exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg x' y') z'
      | exact mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos x' y') z'
      | exact mul_pos (mul_pos_of_neg_of_neg x' y') z'
  have one := Real.eq_one_of_pos_of_log_eq_zero pos E
  have := g.1.2.1 _ _ _ hi hj hm one
  rw [show 49*(n/49)+7*(n/7%7)+n%7 = n by omega] at this
  rw [Nat.beq_eq,bit_shift,if_pos this] at nb
  exact absurd nb (by norm_num)
/-- As `Dat.run`, with the known solutions and a test `F` at the ends. -/
def Dat.runK (D : Dat) (F : ℕ → St → Bool) : List ℕ → List St → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | t :: l, M :: s =>
    match t%5 with
    | 0 => !D.ok (t/5%3) M.1 && D.runK F l s
    | 1 => !D.ok (t/5%3) (D.yes (t/15/49%7) (t/15/7%7) (t/15%7) M.1) && D.runK F l (noK (t/15/49%7) (t/15/7%7) (t/15%7) M :: s)
    | 2 => !D.ok (t/5%3) (no (t/15/49%7) (t/15/7%7) (t/15%7) M.1) && D.runK F l (D.yesK (t/15/49%7) (t/15/7%7) (t/15%7) M :: s)
    | 3 => D.runK F l (D.yesK (t/15/49%7) (t/15/7%7) (t/15%7) M :: noK (t/15/49%7) (t/15/7%7) (t/15%7) M :: s)
    | _ => F (t/5) M && D.runK F l s
theorem yes_goodK {D : Dat} (R : D.Right) (h : Mix D.p D.q D.r a b c) {S : St} (g : GoodK a b c S) {i j m : ℕ}
    (hi : i < 7) (hj : j < 7) (hm : m < 7) (e : a i*b j*c m = 1) : GoodK a b c (D.yesK i j m S) := by
  refine ⟨yes_good R h g.1 hi hj hm e,fun n hn => ?_⟩
  have hn : (S.2 ||| 2^(49*i+7*j+m)).testBit n = true := hn
  rw [Nat.testBit_lor,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq] at hn
  rcases hn with k | rfl
  · exact g.2 n k
  · obtain ⟨p1,p2,p3⟩ := cell_parts (i := i) hj hm
    exact ⟨by omega,by rw [p1,p2,p3]; exact e⟩
theorem no_goodK {S : St} (g : GoodK a b c S) {i j m : ℕ}
    (hi : i < 7) (hj : j < 7) (hm : m < 7) (e : a i*b j*c m ≠ 1) : GoodK a b c (noK i j m S) :=
  ⟨no_good g.1 hi hj hm e,g.2⟩
theorem runK_all {D : Dat} (R : D.Right) {E : ℕ → St → Bool} (hE : ∀ k M, E k M = true → ExclK D M)
    (h : Mix D.p D.q D.r a b c) (F : Four a b c) : ∀ (l : List ℕ) (s : List (St)), D.runK E l s = true →
    ∀ M ∈ s, ¬GoodK a b c M := by
  intro l
  induction l with
  | nil => intro s w M hM; cases s with
    | nil => simp at hM
    | cons _ _ => simp [Dat.runK] at w
  | cons t l ih =>
    intro s w
    cases s with
    | nil => intro M hM; simp at hM
    | cons N s =>
      have o3 : t/5%3 < 3 := Nat.mod_lt _ (by norm_num)
      have hj : t/15/7%7 < 7 := Nat.mod_lt _ (by norm_num)
      have hm : t/15%7 < 7 := Nat.mod_lt _ (by norm_num)
      -- it is enough to exclude the first state
      have key : (∀ M ∈ s, ¬GoodK a b c M) → ¬GoodK a b c N → ∀ M ∈ N :: s, ¬GoodK a b c M := fun x y M hM => by
        rcases List.mem_cons.mp hM with rfl | k
        · exact y
        · exact x M k
      have hi : t/15/49%7 < 7 := Nat.mod_lt _ (by norm_num)
      have bad : ∀ {X}, D.ok (t/5%3) X = false → ¬GoodT a b c X := fun k g => by
        rw [ok_of R h g o3] at k; exact Bool.noConfusion k
      unfold Dat.runK at w
      split at w
      · rw [Bool.and_eq_true,Bool.not_eq_true'] at w
        exact key (ih _ w.2) (fun g => bad w.1 g.1)
      · rw [Bool.and_eq_true,Bool.not_eq_true'] at w
        have x := ih _ w.2
        refine key (fun M hM => x M (List.mem_cons_of_mem _ hM)) fun g => ?_
        exact x _ List.mem_cons_self (no_goodK g hi hj hm fun e => bad w.1 (yes_good R h g.1 hi hj hm e))
      · rw [Bool.and_eq_true,Bool.not_eq_true'] at w
        have x := ih _ w.2
        refine key (fun M hM => x M (List.mem_cons_of_mem _ hM)) fun g => ?_
        refine x _ List.mem_cons_self (yes_goodK R h g hi hj hm ?_)
        by_contra e
        exact bad w.1 (no_good g.1 hi hj hm e)
      · have x := ih _ w
        refine key (fun M hM => x M (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hM))) fun g => ?_
        by_cases e : a (t/15/49%7)*b (t/15/7%7)*c (t/15%7) = 1
        · exact x _ List.mem_cons_self (yes_goodK R h g hi hj hm e)
        · exact x _ (List.mem_cons_of_mem _ List.mem_cons_self) (no_goodK g hi hj hm e)
      · rw [Bool.and_eq_true] at w
        exact key (ih _ w.2) (hE _ _ w.1 a b c h F)
/-- **An accepted certificate excludes its state.** -/
theorem runK_sound {D : Dat} (R : D.Right) {E : ℕ → St → Bool} (hE : ∀ k M, E k M = true → ExclK D M) {l : List ℕ}
    {M : St} (h : D.runK E l [M] = true) : ExclK D M := fun _ _ _ m F =>
  runK_all R hE m F l [M] h M List.mem_cons_self
def sameK (S T : St) : Bool := same S.1 T.1 && Nat.beq S.2 T.2
theorem sameK_eq {S T : St} (h : sameK S T = true) : S = T := by
  rw [sameK,Bool.and_eq_true,Nat.beq_eq] at h; exact Prod.ext (same_eq h.1) h.2
/-- An entry `(m,x,y,P,N)`: two equal numbers `x, y`, or for `x ≥ 21` a solution in cell `y`. -/
def Dat.cert (D : Dat) (S : St) (z : ℕ × ℕ × ℕ × List ℕ × List ℕ) : Bool :=
  bif Nat.blt z.2.1 21 then D.sameNum S z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2
    else D.newSol S z.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2
/-- The tests at the ends: 0 finishes, 1 refers to a state in `G`, the others use an entry of `Z`. -/
def Dat.endsK (D : Dat) (P : Pack) (G : List St) (Z : List (ℕ × ℕ × ℕ × List ℕ × List ℕ)) (k : ℕ) (S : St) : Bool :=
  match k with
  | 0 => finF P S.1.1
  | 1 => G.any (sameK S)
  | k+2 => D.cert S (Z.getD k (0,0,0,[],[]))
theorem endsK_sound {D : Dat} (R : D.Right) {P : Pack} (W : P.Right D) {G : List St}
    {Z : List (ℕ × ℕ × ℕ × List ℕ × List ℕ)} (hG : ∀ g ∈ G, ExclK D g) (k : ℕ) (S : St) (y : D.endsK P G Z k S = true) :
    ExclK D S := fun a b c h F g => by
  match k, y with
  | 0, y => exact finF_sound R W h F g.1.1 g.1.2.1 y
  | 1, y =>
    obtain ⟨N,hN,e⟩ := List.any_eq_true.mp y
    rw [sameK_eq e] at g
    exact hG N hN a b c h F g
  | k+2, y =>
    have y : D.cert S (Z.getD k (0,0,0,[],[])) = true := y
    generalize Z.getD k (0,0,0,[],[]) = z at y
    unfold Dat.cert at y
    cases w : Nat.blt z.2.1 21
    · rw [w,cond_false] at y; exact newSol_sound h g y
    · rw [w,cond_true] at y; exact sameNum_sound h g y
theorem exk0 {D : Dat} : ∀ g ∈ ([] : List St), ExclK D g := fun g h => by simp at h
theorem exk1 {D : Dat} {S : St} {G : List St} (h : ExclK D S) (k : ∀ g ∈ G, ExclK D g) :
    ∀ g ∈ S :: G, ExclK D g := fun g hg => by
  rcases List.mem_cons.mp hg with rfl | x
  · exact h
  · exact k g x
/-- No known solutions at the start. -/
theorem excl_of_start {D : Dat} {M : ℕ × ℕ × ℕ} (h : ExclK D (M,0)) : Excl D M := fun a b c m F g =>
  h a b c m F ⟨g,fun n hn => by simp at hn⟩
/-- As `finF`, for lines that do not contain all cells of `w`. -/
def finB (P : Pack) (w M : ℕ) : Bool :=
  indep 4 ((cq (near P.a0 P.b0) 343 M 5 0 (cq (near P.a0 P.b1) 343 M 5 0 (cq (near P.a1 P.b0) 343 M 5 0
    (cq (near P.a1 P.b1) 343 M 5 0 [])))).filter fun K => !Nat.beq (Nat.land K w) w)
theorem finB_sound {D : Dat} (R : D.Right) {P : Pack} (W : P.Right D) (h : Mix D.p D.q D.r a b c) (F : Four a b c) {w : ℕ}
    (bad : ∀ u v : ℝ, u ≠ 0 → v ≠ 0 → ¬∀ n, w.testBit n = true → OnL a b c u v n) {M : ℕ} (hM : M < 2^343)
    (g : GoodM a b c M) : finB P w M ≠ true := by
  intro ww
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
  refine indep_sound 4 _ ww (T.image K) (by rw [card_image_of_injOn inj,cT]) (fun x hx => ?_) fun x hx y hy ne => ?_
  · obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
    refine List.mem_filter.mpr ⟨(hK t ht).1,?_⟩
    rw [Bool.not_eq_true',← Bool.not_eq_true,Nat.beq_eq]
    intro e
    obtain ⟨-,S,-,m,f⟩ := hK t ht
    refine bad t.1 t.2 (hT t ht).1 (hT t ht).2.1 fun n hn => (m n ((f n).mp ?_)).2
    have e : K t &&& w = w := e
    rw [← e,Nat.testBit_land,Bool.and_eq_true] at hn
    exact hn.1
  · obtain ⟨s,hs,rfl⟩ := mem_image.mp hx
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hy
    exact sep_of (sp s hs t ht fun e => ne (by rw [e]))
end MixSeven
namespace MixSeven
open AddSeven Finset
open scoped Classical
def d544 : Dat := ⟨5,4,4,
  [0x3ffffffc00001ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
    0x7ffffc0000003ffffe0000001fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
    0x7fffffffffffffffffffffffe00000fffffff000007ffffff800003ffffffc00001ffffffe00000fffffff,
    0x7fffffffffffffffffffffffffffff0000000fffff80000007ffffc0000003ffffe0000001fffff0000000,
    0x3ffffffc00001ffffffe00000ffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
    0x7ffffc0000003ffffe0000001fffff0000000fffffffffffffffffffffffffffffffffffffffffffffffff,
    0x7ffffffffffffffffffffffffffffffffffff000007ffffff800003ffffffc00001ffffffe00000fffffff,
    0x7fffffffffffffffffffffffffffffffffffffffff80000007ffffc0000003ffffe0000001fffff0000000,
    0x1ffffffffc000ffffffffe0007fffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
    0x7ffe000000003fff000000001fff800000000fffffffffffffffffffffffffffffffffffffffffffffffff,
    0x7ffffffffffffffffffffffffffffffffffff0003ffffffff8001ffffffffc000ffffffffe0007ffffffff,
    0x7fffffffffffffffffffffffffffffffffffffffc000000007ffe000000003fff000000001fff800000000],
  [0x7ffffc0000003ffffe0000001fffff0000000fffff80000007ffffc0000003ffffe0000001fffff0000000,
    0x3ffffffc00001ffffffe00000fffffff000007ffffff800003ffffffc00001ffffffe00000fffffff,
    0x7ffffc0000003ffffe0000001fffff0000000fffff80000007ffffc0000003ffffe0000001fffff0000000,
    0x3ffffffc00001ffffffe00000fffffff000007ffffff800003ffffffc00001ffffffe00000fffffff,
    0x7ffe000000003fff000000001fff800000000fffc000000007ffe000000003fff000000001fff800000000,
    0x1ffffffffc000ffffffffe0007ffffffff0003ffffffff8001ffffffffc000ffffffffe0007ffffffff],
  [0xf1e3f870e1c078f1fc3870e1c38701e3c78fe1c380f1e3c7f0e1c078f1e3f870e03c78f1fc38701e3c78f,
    0x1f3e7f060c180f9f3f83060c07cf9fc183060c18301f3e7cfe0c180f9f3e7f060c07cf9f3f830603e7cf9f,
    0xf1fc3870e1c078fe1c3870e03c7f0e1c3870e1c078f1e3c7f0e03c78f1e3f8701e3c78f1fc380f1e3c78f],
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
    0x70e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870,
    0x0,
    0x10204081020408102040810204081020408102040810204081020408102040810204081020408102040810,
    0x3060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c1830,
    0x0,
    0x1020408102040810204081020408102040810204081020408102040810204081020408102040810204081,
    0x3060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183,
    0x70e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c387,
    0x6fdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7ef,
    0x4f9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf,
    0xf1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f]⟩
theorem d544_right : d544.Right := by
  refine ⟨?_,?_,?_,?_,by decide⟩ <;> decide +kernel
def p544 : Pack := ⟨0x7fffffffffe00000000000000000000000000000000000000000000000000000000000000000000000000001ffffffffff80000000001fc0000000000fe00000000007f00000000003f80000000000000000000000000007fffffffffe000000003fff000000001fff800000000fffc000000007ffe000000000000000000000000000000000fffff80ffffffffffc07fffffffffe03ffffffffff01ffffffffff80fffff800000000000000001fc00001fffff0003ffffffff8001ffffffffc000ffffffffe0007ffffffff0003fff000000000000000003fff0003ffffe00000fffffff000007ffffff800003ffffffc00001ffffffe00000fe000000000000000007ffffc07ffffc0000003ffffe0000001fffff0000000fffff80000007ffffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007f00000000000000000000001fc0000000000fe00000000007f00000000003f80000000001fc0000000000fffc000000000000000000003fff000000001fff800000000fffc000000007ffe000000003fff000000001fffff01fffff0000000000007ffffc07fffffffffe03ffffffffff01ffffffffff80ffffffffffc07fffffffffe0007ffe000000000000fffff8001ffffffffc000ffffffffe0007ffffffff0003ffffffff8001ffffffffc00001fc000000000001fffff000007ffffff800003ffffffc00001ffffffe00000fffffff000007ffffff80000000000000000003ffffe0000001fffff0000000fffff80000007ffffc0000003ffffe000000003ffffffffff01ffffffffff80000000000000000000000000000000000000000000000000000000000000000ffffffffe0007ffffffff0000000000007f00000000003f80000000001fc0000000000fe0000000000000003ffffffc00001ffffffe000000000000fffc000000007ffe000000003fff000000001fff8000000000000000000000000000000000000000000001fffff01ffffffffff80ffffffffffc07fffffffffe03ffffe00000fe00000000007f000000000000000003ffffe0007ffffffff0003ffffffff8001ffffffffc000fffc00001fff800000000fffc0000000000000007ffffc00001ffffffe00000fffffff000007ffffff800003f800003ffffe0000001fffff00000000000000fffff80000007ffffc0000003ffffe0000001fffff000000001ffffffffff80ffffffffffc07fffffffffe00000000000000000000000000000000000000000000000000007ffffffff0003ffffffff8001ffffffffc000000000001fc0000000000fe00000000007f0000000000000001ffffffe00000fffffff000007ffffff8000000000003fff000000001fff800000000fffc0000000000000000000000000000000000000000000000000000000007ffffc07fffffffffe03ffffffffff01fffff000007f00000000003f80000000001fc00000000000000000fffff8001ffffffffc000ffffffffe0007ffe00000fffc000000007ffe000000003fff0000000000000001fffff000007ffffff800003ffffffc00001fc00001fffff0000000fffff80000007ffffc00000000000003ffffe0000001fffff0000000fffff800000000ffffffffffc07fffffffffe03ffffffffff01ffffffffff80000000000000000000000000000000000000003ffffffff8001ffffffffc000ffffffffe0007ffffffff0000000000007f00000000003f8000000000000000fffffff000007ffffff800003ffffffc00001ffffffe000000000000fffc000000007ffe0000000000000000000000000000000000000000000000000000000000000000000001fffff01ffffffffff80fffff800003f80000000001fc0000000000fe00000000007f000000000000000003ffffe0007ffffffff0003fff000007ffe000000003fff000000001fff800000000fffc0000000000000007ffffc00001ffffffe00000fe00000fffff80000007ffffc0000003ffffe0000001fffff00000000000000fffff80000007ffffc000000007fffffffffe03ffffffffff01ffffffffff80ffffffffffc07fffffffffe0000000000000000000000000001ffffffffc000ffffffffe0007ffffffff0003ffffffff8001ffffffffc000000000001fc0000000000000007ffffff800003ffffffc00001ffffffe00000fffffff000007ffffff8000000000003fff00000000000000000000000000000000000000000000000000000000000000000000000000000000007ffffc07ffffc00001fc0000000000fe00000000007f00000000003f80000000001fc00000000000000000fffff8001fff800003fff000000001fff800000000fffc000000007ffe000000003fff0000000000000001fffff000007f000007ffffc0000003ffffe0000001fffff0000000fffff80000007ffffc00000000000003ffffe000000003ffffffffff01ffffffffff80ffffffffffc07fffffffffe03ffffffffff01ffffffffff8000000000000000ffffffffe0007ffffffff0003ffffffff8001ffffffffc000ffffffffe0007ffffffff000000000000000003ffffffc00001ffffffe00000fffffff000007ffffff800003ffffffc00001ffffffe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fe00000000007f00000000003f80000000001fc0000000000fe00000000007f00000000000000000000001fff800000000fffc000000007ffe000000003fff000000001fff800000000fffc000000000000000000003ffffe0000001fffff0000000fffff80000007ffffc0000003ffffe0000001fffff00000000000000,
  0x3ffffffffff01ffffffffff80ffffffffffc07fffffffffe03ffffffffff0000000000007f00000000000000ffffffffe0007ffffffff0003ffffffff8001ffffffffc000ffffffffe000000000000fffc00000000000003ffffffc00001ffffffe00000fffffff000007ffffff800003ffffffc000000000001fffff01fffff00000000000000000000000000000000000000000000000000000000000000000000000003ffffe0007ffe00000fe00000000007f00000000003f80000000001fc0000000000fe000000000000000007ffffc00001fc00001fff800000000fffc000000007ffe000000003fff000000001fff8000000000000000fffff8000000000003ffffe0000001fffff0000000fffff80000007ffffc0000003ffffe0007fffffffffe00000000000001ffffffffff80ffffffffffc07fffffffffe03ffffffffff01ffffffffff8001ffffffffc0000000000000007ffffffff0003ffffffff8001ffffffffc000ffffffffe0007ffffffff000007ffffff800000000000000001ffffffe00000fffffff000007ffffff800003ffffffc00001ffffffe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fc00000000000000000000007f00000000003f80000000001fc0000000000fe00000000007f00000000003fff000000000000000000000fffc000000007ffe000000003fff000000001fff800000000fffc000000007ffffc0000000000000000001fffff0000000fffff80000007ffffc0000003ffffe0000001fffff00000000000000000000000000000000000000007fffffffffe03ffffffffff01ffffffffff80ffffffffffff80000000001fc00000000000000000000000001ffffffffc000ffffffffe0007ffffffff0003fffffffffffe000000003fff000000000000000000000000007ffffff800003ffffffc00001ffffffe00000ffffffffffff80ffffffffffc07ffffc0000000000000000000000000000000000000000000000000000000000001fffff0003ffffffff8001fff800000000000000001fc0000000000fe00000000007f00000000003f800003ffffe00000fffffff000007f000000000000000003fff000000001fff800000000fffc000000007ffe0007ffffc0000003ffffe0000000000000000000000007ffffc0000003ffffe0000001fffff0000000fffff80000000000000000000000000000000000000000000000000001ffffffffff80ffffffffffc07fffffffffffc0000000000fe00000000007f000000000000000000000000007ffffffff0003ffffffff8001ffffffffffff000000001fff800000000fffc00000000000000000000000001ffffffe00000fffffff000007fffffffffffc07fffffffffe03ffffffffff01fffff0000000000000000000000000000000000000000000000000fffff8001ffffffffc000ffffffffe0007ffe000000000000000007f00000000003f80000000001fc00001fffff000007ffffff800003ffffffc00001fc00000000000000000fffc000000007ffe000000003fff0003ffffe0000001fffff0000000fffff8000000000000000000000001fffff0000000fffff80000007ffffc00000000000000000000000000000000000000000000000000000000000000007fffffffffe03fffffffffffe00000000007f00000000003f80000000001fc00000000000000000000000001ffffffffc000ffffffffffff800000000fffc000000007ffe000000003fff000000000000000000000000007ffffff800003fffffffffffe03ffffffffff01ffffffffff80ffffffffffc07ffffc0000000000000000000000000000000000007ffffc000ffffffffe0007ffffffff0003ffffffff8001fff800000000000000001fc0000000000fe00000fffff800003ffffffc00001ffffffe00000fffffff000007f000000000000000003fff000000001fff8001fffff0000000fffff80000007ffffc0000003ffffe0000000000000000000000007ffffc0000003ffffe00000000000000000000000000000000000000000000000000000000000000000000000000001ffffffffffff00000000003f80000000001fc0000000000fe00000000007f000000000000000000000000007fffffffffffc000000007ffe000000003fff000000001fff800000000fffc00000000000000000000000001ffffffffffff01ffffffffff80ffffffffffc07fffffffffe03ffffffffff01fffff0000000000000000000000003ffffe0007ffffffff0003ffffffff8001ffffffffc000ffffffffe0007ffe000000000000000007f000007ffffc00001ffffffe00000fffffff000007ffffff800003ffffffc00001fc00000000000000000fffc000fffff80000007ffffc0000003ffffe0000001fffff0000000fffff8000000000000000000000001fffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000003f80000000001fc0000000000fe00000000007f00000000003f80000000001fc00000000000000000000007ffe000000003fff000000001fff800000000fffc000000007ffe000000003fff000000000000000000000fffff80ffffffffffc07fffffffffe03ffffffffff01ffffffffff80ffffffffffc07ffffc000000000001fffff0003ffffffff8001ffffffffc000ffffffffe0007ffffffff0003ffffffff8001fff8000000000003ffffe00000fffffff000007ffffff800003ffffffc00001ffffffe00000fffffff000007f0000000000007ffffc0000003ffffe0000001fffff0000000fffff80000007ffffc0000003ffffe0000000000000000000,
  0x183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c18300000000000001020408102040810204081020408102040810204081020408102040810204081020408102000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c380000000000003c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c780000000000007cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf8000000000000fdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdf878f1e3c78f1e00000000000060c183060c183060c183060c183060c183060c183060c183060c183060c184f9f3e7cf9f3c0000000000004081020408102040810204081020408102040810204081020408102040810dfbf7efdfbf7800000000000000000000000000000000000000000000000000000000000000000000000001c3870e1c38700000000000070e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c0183060c18306000000000000f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c0102040810204000000000001f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7c0000000000000000000000003f7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efc3c78f1e3c78f1e3c78f1e3c7800000000000078f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3e7cf9f3e7cf9f3e7cf9f3e7cf0000000000004f9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7efdfbf7efdfbf7efdfbf7efde000000000000dfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7ef0e1c3870e1c3870e1c3870e1c0000000000001c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e0c183060c183060c183060c18000000000000183060c183060c183060c183060c183060c183060c183060c0810204081020408102040810000000000000102040810204081020408102040810204081020408102040800000000000000000000000000000000000000000000000000000000000000000000000000000000000001e3c78f1e3c78f1e3c78f1e3d83060c1830600000000000001e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1f3e7cf9f3e7cf9f3e7cf9f3e790204081020400000000000013e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3f7efdfbf7efdfbf7efdfbf7ef00000000000000000000000037efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7870e1c3870e1c3870e1c3870fc3870e1c3870000000000000070e1c3870e1c3870e1c3870e1c3870e1c387060c183060c183060c183060fc78f1e3c78f0000000000000060c183060c183060c183060c183060c18306040810204081020408102040fcf9f3e7cf9f00000000000000408102040810204081020408102040810204000000000000000000000000fdfbf7efdfbf00000000000000000000000000000000000000000000000000f1e3c78f1e3c78f1e3c78f1ec183060c183060c183060c18000000000000078f1e3c78f1e3c78f1e3c78f9f3e7cf9f3e7cf9f3e7cf9f3c8102040810204081020408100000000000004f9f3e7cf9f3e7cf9f3e7cf9fbf7efdfbf7efdfbf7efdfbf78000000000000000000000000000000000000dfbf7efdfbf7efdfbf7efdfbc3870e1c3870e1c3870e1c387e1c3870e1c3870e1c3870e1c00000000000001c3870e1c3870e1c3870e1c383060c183060c183060c18307e3c78f1e3c78f1e3c78f1e3c0000000000000183060c183060c183060c1830204081020408102040810207e7cf9f3e7cf9f3e7cf9f3e7c00000000000001020408102040810204081020000000000000000000000007efdfbf7efdfbf7efdfbf7efc000000000000000000000000000000000000078f1e3c78f1e3c78f1e3c78f60c183060c183060c183060c183060c1830600000000000001e3c78f1e3c7cf9f3e7cf9f3e7cf9f3e7cf9e40810204081020408102040810204081020400000000000013e7cf9f3e7cfdfbf7efdfbf7efdfbf7efdfbc00000000000000000000000000000000000000000000000037efdfbf7efde1c3870e1c3870e1c3870e1c3f0e1c3870e1c3870e1c3870e1c3870e1c3870000000000000070e1c3870e1c183060c183060c183060c183f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f0000000000000060c183060c18102040810204081020408103f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f00000000000000408102040810000000000000000000000003f7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf00000000000000000000000003c78f1e3c78f1e3c78f1e3c7b060c183060c183060c183060c183060c183060c183060c1800000000000027cf9f3e7cf9f3e7cf9f3e7cf20408102040810204081020408102040810204081020408100000000000006fdfbf7efdfbf7efdfbf7efde00000000000000000000000000000000000000000000000000000000000000e1c3870e1c3870e1c3870e1f870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c00000000000000c183060c183060c183060c1f8f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c0000000000000081020408102040810204081f9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7c0000000000000000000000000000000000001fbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efc000000000000,
  0x78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f0000000000004f9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9e000000000000dfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbc0000000000001c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c38000000000000183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183000000000000010204081020408102040810204081020408102040810204081020408102040810204081020000000000000000000000000000000000000000000000000000000000000000000000000000000000000183060c1830600000000000001e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c790204081020400000000000013e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf00000000000000000000000037efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfc3870e1c3870000000000000070e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1fc78f1e3c78f0000000000000060c183060c183060c183060c183060c183060c183060c183060c183060c1fcf9f3e7cf9f00000000000000408102040810204081020408102040810204081020408102040810204081fdfbf7efdfbf00000000000000000000000000000000000000000000000000000000000000000000000000c183060c183060c183060c18000000000000183060c183060c183060c183060c183060c183060c183060c0810204081020408102040810000000000000102040810204081020408102040810204081020408102040800000000000000000000000000000000000000000000000000000000000000000000000000000000000000e1c3870e1c3870e1c3870e1c0000000000001c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1e3c78f1e3c78f1e3c78f1e3c0000000000003c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3e7cf9f3e7cf9f3e7cf9f3e7c0000000000007cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7efdfbf7efdfbf7efdfbf7efc000000000000fdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7e60c183060c183060c183060c078f1e3c78f1e00000000000060c183060c183060c183060c183060c1830604081020408102040810204084f9f3e7cf9f3c0000000000004081020408102040810204081020408102040000000000000000000000000dfbf7efdfbf7800000000000000000000000000000000000000000000000070e1c3870e1c3870e1c3870e01c3870e1c38700000000000070e1c3870e1c3870e1c3870e1c3870e1c3870f1e3c78f1e3c78f1e3c78f1e0183060c18306000000000000f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1f3e7cf9f3e7cf9f3e7cf9f3e0102040810204000000000001f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3f7efdfbf7efdfbf7efdfbf7e0000000000000000000000003f7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf3060c183060c183060c1830603c78f1e3c78f1e3c78f1e3c7800000000000183060c183060c183060c183020408102040810204081020427cf9f3e7cf9f3e7cf9f3e7cf00000000000010204081020408102040810200000000000000000000000006fdfbf7efdfbf7efdfbf7efde0000000000000000000000000000000000003870e1c3870e1c3870e1c38700e1c3870e1c3870e1c3870e1c000000000001c3870e1c3870e1c3870e1c3878f1e3c78f1e3c78f1e3c78f00c183060c183060c183060c18000000000003c78f1e3c78f1e3c78f1e3c78f9f3e7cf9f3e7cf9f3e7cf9f00810204081020408102040810000000000007cf9f3e7cf9f3e7cf9f3e7cf9fbf7efdfbf7efdfbf7efdfbf0000000000000000000000000000000000000fdfbf7efdfbf7efdfbf7efdf983060c183060c183060c18301e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e00000000000060c183060c1810204081020408102040810213e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3c00000000000040810204081000000000000000000000000037efdfbf7efdfbf7efdfbf7efdfbf7efdfbf78000000000000000000000001c3870e1c3870e1c3870e1c38070e1c3870e1c3870e1c3870e1c3870e1c38700000000000070e1c3870e1c3c78f1e3c78f1e3c78f1e3c78060c183060c183060c183060c183060c18306000000000000f1e3c78f1e3c7cf9f3e7cf9f3e7cf9f3e7cf80408102040810204081020408102040810204000000000001f3e7cf9f3e7cfdfbf7efdfbf7efdfbf7efdf80000000000000000000000000000000000000000000000003f7efdfbf7efcc183060c183060c183060c180f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c780000000000008102040810204081020408109f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf0000000000000000000000000000000000001bf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efde000000000000e1c3870e1c3870e1c3870e1c03870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c000000000001e3c78f1e3c78f1e3c78f1e3c03060c183060c183060c183060c183060c183060c183060c18000000000003e7cf9f3e7cf9f3e7cf9f3e7c02040810204081020408102040810204081020408102040810000000000007efdfbf7efdfbf7efdfbf7efc0000000000000000000000000000000000000000000000000000000000000⟩
theorem p544_right : p544.Right d544 := by constructor <;> decide +kernel
def s544_S0 : St := ((0x41001041000841041040000001000000820041000020820041000820820840000820800800000820000,
    0x20800000801041001040001041041000000001000020820041000820821040000820821000000820800,
    0x1040001040001040041000801041040020000040000020821040000820821000020820800020020820000),
    0x41001041000841041040000001000000820041000020820041000820820840000820800800000820000)
def s544_S1 : St := ((0x1082001041001080041040000001000000820041000020820041000820820840000820800800000820000,
    0x20800041001041082000001041080000000001000020820041000820821040000820821000000820800,
    0x1040001040001040041000801041040020002080000020822000000820820040020820801000020820000),
    0x1082001041001080041040000001000000820041000020820041000820820840000820800800000820000)
def s544_S2 : St := ((0x1041080041001041001040000080000000822001000020820041000820821040000820801000000820000,
    0x1042000041001042001040001040041000000002000020820040000820821040000820821000000820800,
    0x1040001041001040041040002002080000000040000020821040000820821040020820801000020820000),
    0x1041080041001041001040000080000000822001000020820041000820821040000820801000000820000)
def s544_S3 : St := ((0x1041001000801041040020800080000000822001000020820041000820821040000820801000000820000,
    0x1042000041001042001040001040041000000001000020820001000820820020000820820820000820800,
    0x20001041000820041040001042080000000040000020821040000820821040020820801000020820000),
    0x1041001000801041040020800080000000822001000020820041000820821040000820801000000820000)
variable {p q r : ℕ} {a b c : ℕ → ℝ}
theorem ratio_of (h : Mix p q r a b c) (m : ℝ) (hm : 0 < m) (hp : 1 < p) :
    ∃ x : ℝ, 1 < x ∧ lg a b c 1-lg a b c 0 = m*Real.log x := by
  have a0 := h.oa.pos 0 (by norm_num) (by omega)
  have a1 := h.oa.pos 1 (by norm_num) hp
  have lt := h.oa.mono 0 1 (by norm_num) (by norm_num) (Or.inl hp)
  rw [abs_of_pos a0,abs_of_pos a1] at lt
  have l := Real.log_lt_log a0 lt
  refine ⟨Real.exp ((Real.log (a 1)-Real.log (a 0))/m),Real.one_lt_exp_iff.mpr (div_pos (by linarith) hm),?_⟩
  rw [Real.log_exp,lg_a _ _ _ (by norm_num),lg_a _ _ _ (by norm_num),mul_div_cancel₀ _ hm.ne']
theorem pw_abs {x y z : ℝ} (hx : 1 < x) (hy : 0 < y) (hz : 0 < z) {n : ℕ} (e : Real.log y = Real.log z+n*Real.log x) :
    y = z*x^n := by
  have p : 0 < x := by linarith
  refine Real.log_injOn_pos (Set.mem_Ioi.mpr hy) (Set.mem_Ioi.mpr (by positivity)) ?_
  rw [Real.log_mul hz.ne' (by positivity),Real.log_pow]; exact e
theorem pw_pos {t : ℕ} {f : ℕ → ℝ} {x : ℝ} (hx : 1 < x) (o : Ord t f) {i : ℕ} (hi : i < 7) (k : i < t) (k0 : 0 < t)
    {n : ℕ} (e : Real.log (f i) = Real.log (f 0)+n*Real.log x) : f i = f 0*x^n :=
  pw_abs hx (o.pos i hi k) (o.pos 0 (by norm_num) k0) e
theorem pw_neg {t : ℕ} {f : ℕ → ℝ} {x : ℝ} (hx : 1 < x) (o : Ord t f) {i : ℕ} (hi : i < 7) (k : t ≤ i) (k0 : 0 < t)
    {n : ℕ} (e : Real.log (f i) = Real.log (f 0)+n*Real.log x) : f i = -(f 0*x^n) := by
  have := pw_abs hx (neg_pos.mpr (o.neg i hi k)) (o.pos 0 (by norm_num) k0) (n := n) (by rw [Real.log_neg_eq_log]; exact e)
  linarith
variable {α β x u v : ℝ}
theorem line_half (ha : 0 < α) (hb : 0 < β) (hx : 1 < x) (l1 : α*x^4*(-(β*x^1))+α*x^4*v+u = 0)
    (l2 : α*x^6*β+α*x^6*v+u = 0) (l3 : α*x^8*(β*x^2)+α*x^8*v+u = 0) :
    v = -((x^2+1)*β) ∧ u = α*β*x^8 ∧ x^3 = x^2+1 := by
  have px : 0 < x := by linarith
  have w : v = -((x^2+1)*β) := by
    have : α*x^6*(x^2-1)*(v+(x^2+1)*β) = 0 := by linear_combination l3-l2
    have n : α*x^6*(x^2-1) ≠ 0 := by
      have : 0 < x^2-1 := by nlinarith
      positivity
    linarith [(mul_eq_zero.mp this).resolve_left n]
  subst w
  have w : u = α*β*x^8 := by linear_combination l2
  subst w
  refine ⟨rfl,rfl,?_⟩
  have : α*β*x^4*(x+1)*(x^3-x^2-1) = 0 := by linear_combination l1
  have n : α*β*x^4*(x+1) ≠ 0 := by positivity
  linarith [(mul_eq_zero.mp this).resolve_left n]
theorem line_two (ha : 0 < α) (hb : 0 < β) (hx : 1 < x) (l1 : α*x^2*(-(β*x^0))+α*x^2*v+u = 0)
    (l2 : α*x^3*β+α*x^3*v+u = 0) (l3 : α*x^4*(β*x^1)+α*x^4*v+u = 0) : x = 2 ∧ v = -(3*β) ∧ u = 16*(α*β) := by
  have px : 0 < x := by linarith
  have w : v = -((x+1)*β) := by
    have : α*x^3*(x-1)*(v+(x+1)*β) = 0 := by linear_combination l3-l2
    have n : α*x^3*(x-1) ≠ 0 := by
      have : 0 < x-1 := by linarith
      positivity
    linarith [(mul_eq_zero.mp this).resolve_left n]
  subst w
  have w : u = α*β*x^4 := by linear_combination l2
  subst w
  have : α*β*x^2*(x+1)*(x-2) = 0 := by linear_combination l1
  have n : α*β*x^2*(x+1) ≠ 0 := by positivity
  have e : x = 2 := by linarith [(mul_eq_zero.mp this).resolve_left n]
  subst e
  exact ⟨rfl,by ring,by ring⟩
theorem line7 (ha : 0 < α) (hb : 0 < β) (hx : 1 < x) (l0 : α*(-(β*x^7))+α*v+u = 0)
    (l1 : α*x^4*(-(β*x^1))+α*x^4*v+u = 0) (l2 : α*x^6*β+α*x^6*v+u = 0) (l3 : α*x^8*(β*x^2)+α*x^8*v+u = 0) : False := by
  obtain ⟨rfl,rfl,e⟩ := line_half ha hb hx l1 l2 l3
  have px : 0 < x := by linarith
  have : α*β*(x^3*(x^2-1)) = 0 := by linear_combination l0-α*β*(x^5+1)*e
  have n : 0 < α*β*(x^3*(x^2-1)) := by
    have : 0 < x^2-1 := by nlinarith
    positivity
  linarith
theorem line8 (ha : 0 < α) (hb : 0 < β) (hx : 1 < x) (l0 : α*(-(β*x^3))+α*v+u = 0)
    (l1 : α*x^2*(-(β*x^0))+α*x^2*v+u = 0) (l2 : α*x^3*β+α*x^3*v+u = 0) (l3 : α*x^4*(β*x^1)+α*x^4*v+u = 0) : False := by
  obtain ⟨rfl,rfl,rfl⟩ := line_two ha hb hx l1 l2 l3
  have := mul_pos ha hb
  linarith
theorem line14 (ha : 0 < α) (hb : 0 < β) (hx : 1 < x) (l0 : α*x^1*(-(β*x^2))+α*x^1*v+u = 0)
    (l1 : α*x^2*(-(β*x^0))+α*x^2*v+u = 0) (l2 : α*x^3*β+α*x^3*v+u = 0) (l3 : α*x^4*(β*x^1)+α*x^4*v+u = 0) : False := by
  obtain ⟨rfl,rfl,rfl⟩ := line_two ha hb hx l1 l2 l3
  have := mul_pos ha hb
  linarith
theorem line15 (ha : 0 < α) (hb : 0 < β) (hx : 1 < x) (l1 : α*x^4*(-(β*x^1))+α*x^4*v+u = 0)
    (l2 : α*x^6*β+α*x^6*v+u = 0) (l3 : α*x^8*(β*x^2)+α*x^8*v+u = 0)
    (l4 : -(α*x^5)*(β*x^6)+-(α*x^5)*v+u = 0) : False := by
  obtain ⟨rfl,rfl,e⟩ := line_half ha hb hx l1 l2 l3
  have px : 0 < x := by linarith
  -- `x^6 = 2 x^3`
  have t : α*β*x^5*(x^3*(2-x^3)) = 0 := by linear_combination l4+α*β*x^5*e
  have n : α*β*x^5 ≠ 0 := by positivity
  have t := (mul_eq_zero.mp t).resolve_left n
  have t := (mul_eq_zero.mp t).resolve_left (by positivity)
  nlinarith
/-- Structure 0: the numbers are powers of one ratio, and the cells 065 246 302 410 are not on a line. -/
theorem x544_S0 : ExclK d544 s544_S0 := by
  intro a b c h F g
  refine finB_sound d544_right p544_right h F (w := 0x800000000000020001000000000000000000000800000000000) (fun u v _ _ k => ?_) g.1.1 g.1.2.1 (by decide +kernel)
  have e17 : lg a b c 0+lg a b c 9+lg a b c 17 = 0 := sol_log h (g.2 17 (by decide +kernel))
  have e23 : lg a b c 0+lg a b c 10+lg a b c 16 = 0 := sol_log h (g.2 23 (by decide +kernel))
  have e47 : lg a b c 0+lg a b c 13+lg a b c 19 = 0 := sol_log h (g.2 47 (by decide +kernel))
  have e65 : lg a b c 1+lg a b c 9+lg a b c 16 = 0 := sol_log h (g.2 65 (by decide +kernel))
  have e71 : lg a b c 1+lg a b c 10+lg a b c 15 = 0 := sol_log h (g.2 71 (by decide +kernel))
  have e101 : lg a b c 2+lg a b c 7+lg a b c 17 = 0 := sol_log h (g.2 101 (by decide +kernel))
  have e107 : lg a b c 2+lg a b c 8+lg a b c 16 = 0 := sol_log h (g.2 107 (by decide +kernel))
  have e113 : lg a b c 2+lg a b c 9+lg a b c 15 = 0 := sol_log h (g.2 113 (by decide +kernel))
  have e119 : lg a b c 2+lg a b c 10+lg a b c 14 = 0 := sol_log h (g.2 119 (by decide +kernel))
  have e132 : lg a b c 2+lg a b c 11+lg a b c 20 = 0 := sol_log h (g.2 132 (by decide +kernel))
  have e149 : lg a b c 3+lg a b c 7+lg a b c 16 = 0 := sol_log h (g.2 149 (by decide +kernel))
  have e155 : lg a b c 3+lg a b c 8+lg a b c 15 = 0 := sol_log h (g.2 155 (by decide +kernel))
  have e161 : lg a b c 3+lg a b c 9+lg a b c 14 = 0 := sol_log h (g.2 161 (by decide +kernel))
  have e203 : lg a b c 4+lg a b c 8+lg a b c 14 = 0 := sol_log h (g.2 203 (by decide +kernel))
  have e264 : lg a b c 5+lg a b c 9+lg a b c 19 = 0 := sol_log h (g.2 264 (by decide +kernel))
  have e287 : lg a b c 5+lg a b c 13+lg a b c 14 = 0 := sol_log h (g.2 287 (by decide +kernel))
  have e300 : lg a b c 6+lg a b c 7+lg a b c 20 = 0 := sol_log h (g.2 300 (by decide +kernel))
  have e324 : lg a b c 6+lg a b c 11+lg a b c 16 = 0 := sol_log h (g.2 324 (by decide +kernel))
  obtain ⟨x,x1,hx⟩ := ratio_of h 2 (by norm_num) (by decide)
  have a2 : lg a b c 2 = lg a b c 0+(4 : ℕ)*Real.log x := by push_cast; linear_combination (1/2 : ℝ)*((2*e23+2*e113)-(2*e65+2*e71))+(4/2 : ℝ)*hx
  replace a2 := pw_pos x1 h.oa (i := 2) (by norm_num) (by decide) (by decide) ((lg_a a b c (i := 2) (by norm_num)).symm.trans (a2.trans (congrArg (·+(4 : ℕ)*Real.log x) (lg_a a b c (i := 0) (by norm_num)))))
  have a3 : lg a b c 3 = lg a b c 0+(6 : ℕ)*Real.log x := by push_cast; linear_combination (1/2 : ℝ)*((4*e23+2*e113+2*e161)-(4*e65+2*e71+2*e119))+(6/2 : ℝ)*hx
  replace a3 := pw_pos x1 h.oa (i := 3) (by norm_num) (by decide) (by decide) ((lg_a a b c (i := 3) (by norm_num)).symm.trans (a3.trans (congrArg (·+(6 : ℕ)*Real.log x) (lg_a a b c (i := 0) (by norm_num)))))
  have a4 : lg a b c 4 = lg a b c 0+(8 : ℕ)*Real.log x := by push_cast; linear_combination (1/2 : ℝ)*((6*e23+4*e113+2*e203)-(4*e65+4*e71+2*e107+2*e119))+(8/2 : ℝ)*hx
  replace a4 := pw_pos x1 h.oa (i := 4) (by norm_num) (by decide) (by decide) ((lg_a a b c (i := 4) (by norm_num)).symm.trans (a4.trans (congrArg (·+(8 : ℕ)*Real.log x) (lg_a a b c (i := 0) (by norm_num)))))
  have b1 : lg a b c 8 = lg a b c 7+(2 : ℕ)*Real.log x := by push_cast; linear_combination (1/2 : ℝ)*((2*e23+2*e155)-(2*e71+2*e149))+(2/2 : ℝ)*hx
  replace b1 := pw_pos x1 h.ob (i := 1) (by norm_num) (by decide) (by decide) ((lg_b a b c (i := 1) (by norm_num)).symm.trans (b1.trans (congrArg (·+(2 : ℕ)*Real.log x) (lg_b a b c (i := 0) (by norm_num)))))
  have b4 : lg a b c 11 = lg a b c 7+(1 : ℕ)*Real.log x := by push_cast; linear_combination (1/2 : ℝ)*((e17+e132+e324)-(e65+e101+e300))+(1/2 : ℝ)*hx
  replace b4 := pw_neg x1 h.ob (i := 4) (by norm_num) (by decide) (by decide) ((lg_b a b c (i := 4) (by norm_num)).symm.trans (b4.trans (congrArg (·+(1 : ℕ)*Real.log x) (lg_b a b c (i := 0) (by norm_num)))))
  have b6 : lg a b c 13 = lg a b c 7+(7 : ℕ)*Real.log x := by push_cast; linear_combination (1/2 : ℝ)*((6*e23+e47+3*e113+2*e161+e287)-(4*e65+3*e71+3*e119+2*e149+e264))+(7/2 : ℝ)*hx
  replace b6 := pw_neg x1 h.ob (i := 6) (by norm_num) (by decide) (by decide) ((lg_b a b c (i := 6) (by norm_num)).symm.trans (b6.trans (congrArg (·+(7 : ℕ)*Real.log x) (lg_b a b c (i := 0) (by norm_num)))))
  have l47 : a 0*b 6+a 0*v+u = 0 := (k 47 (by decide +kernel)).2
  have l132 : a 2*b 4+a 2*v+u = 0 := (k 132 (by decide +kernel)).2
  have l149 : a 3*b 0+a 3*v+u = 0 := (k 149 (by decide +kernel)).2
  have l203 : a 4*b 1+a 4*v+u = 0 := (k 203 (by decide +kernel)).2
  simp only [a2,a3,a4,b1,b4,b6] at l47 l132 l149 l203
  exact line7 (h.oa.pos 0 (by norm_num) (by decide)) (h.ob.pos 0 (by norm_num) (by decide)) x1 l47 l132 l149 l203
/-- Structure 1: the numbers are powers of one ratio, and the cells 065 246 302 410 are not on a line. -/
theorem x544_S1 : ExclK d544 s544_S1 := by
  intro a b c h F g
  refine finB_sound d544_right p544_right h F (w := 0x800000000000020001000000000000000000000800000000000) (fun u v _ _ k => ?_) g.1.1 g.1.2.1 (by decide +kernel)
  have e17 : lg a b c 0+lg a b c 9+lg a b c 17 = 0 := sol_log h (g.2 17 (by decide +kernel))
  have e23 : lg a b c 0+lg a b c 10+lg a b c 16 = 0 := sol_log h (g.2 23 (by decide +kernel))
  have e59 : lg a b c 1+lg a b c 8+lg a b c 17 = 0 := sol_log h (g.2 59 (by decide +kernel))
  have e65 : lg a b c 1+lg a b c 9+lg a b c 16 = 0 := sol_log h (g.2 65 (by decide +kernel))
  have e71 : lg a b c 1+lg a b c 10+lg a b c 15 = 0 := sol_log h (g.2 71 (by decide +kernel))
  have e101 : lg a b c 2+lg a b c 7+lg a b c 17 = 0 := sol_log h (g.2 101 (by decide +kernel))
  have e107 : lg a b c 2+lg a b c 8+lg a b c 16 = 0 := sol_log h (g.2 107 (by decide +kernel))
  have e113 : lg a b c 2+lg a b c 9+lg a b c 15 = 0 := sol_log h (g.2 113 (by decide +kernel))
  have e119 : lg a b c 2+lg a b c 10+lg a b c 14 = 0 := sol_log h (g.2 119 (by decide +kernel))
  have e132 : lg a b c 2+lg a b c 11+lg a b c 20 = 0 := sol_log h (g.2 132 (by decide +kernel))
  have e149 : lg a b c 3+lg a b c 7+lg a b c 16 = 0 := sol_log h (g.2 149 (by decide +kernel))
  have e155 : lg a b c 3+lg a b c 8+lg a b c 15 = 0 := sol_log h (g.2 155 (by decide +kernel))
  have e186 : lg a b c 3+lg a b c 12+lg a b c 18 = 0 := sol_log h (g.2 186 (by decide +kernel))
  have e203 : lg a b c 4+lg a b c 8+lg a b c 14 = 0 := sol_log h (g.2 203 (by decide +kernel))
  have e270 : lg a b c 5+lg a b c 10+lg a b c 18 = 0 := sol_log h (g.2 270 (by decide +kernel))
  have e283 : lg a b c 5+lg a b c 12+lg a b c 17 = 0 := sol_log h (g.2 283 (by decide +kernel))
  have e288 : lg a b c 5+lg a b c 13+lg a b c 15 = 0 := sol_log h (g.2 288 (by decide +kernel))
  have e300 : lg a b c 6+lg a b c 7+lg a b c 20 = 0 := sol_log h (g.2 300 (by decide +kernel))
  have e325 : lg a b c 6+lg a b c 11+lg a b c 17 = 0 := sol_log h (g.2 325 (by decide +kernel))
  obtain ⟨x,x1,hx⟩ := ratio_of h 1 (by norm_num) (by decide)
  have a2 : lg a b c 2 = lg a b c 0+(2 : ℕ)*Real.log x := by push_cast; linear_combination (1/1 : ℝ)*((e17+e107)-(e59+e65))+(2/1 : ℝ)*hx
  replace a2 := pw_pos x1 h.oa (i := 2) (by norm_num) (by decide) (by decide) ((lg_a a b c (i := 2) (by norm_num)).symm.trans (a2.trans (congrArg (·+(2 : ℕ)*Real.log x) (lg_a a b c (i := 0) (by norm_num)))))
  have a3 : lg a b c 3 = lg a b c 0+(3 : ℕ)*Real.log x := by push_cast; linear_combination (1/1 : ℝ)*((e17+e23+e155)-(e59+e65+e71))+(3/1 : ℝ)*hx
  replace a3 := pw_pos x1 h.oa (i := 3) (by norm_num) (by decide) (by decide) ((lg_a a b c (i := 3) (by norm_num)).symm.trans (a3.trans (congrArg (·+(3 : ℕ)*Real.log x) (lg_a a b c (i := 0) (by norm_num)))))
  have a4 : lg a b c 4 = lg a b c 0+(4 : ℕ)*Real.log x := by push_cast; linear_combination (1/1 : ℝ)*((2*e17+e23+e107+e203)-(2*e59+2*e65+e119))+(4/1 : ℝ)*hx
  replace a4 := pw_pos x1 h.oa (i := 4) (by norm_num) (by decide) (by decide) ((lg_a a b c (i := 4) (by norm_num)).symm.trans (a4.trans (congrArg (·+(4 : ℕ)*Real.log x) (lg_a a b c (i := 0) (by norm_num)))))
  have b1 : lg a b c 8 = lg a b c 7+(1 : ℕ)*Real.log x := by push_cast; linear_combination (1/1 : ℝ)*((e23+e155)-(e71+e149))+(1/1 : ℝ)*hx
  replace b1 := pw_pos x1 h.ob (i := 1) (by norm_num) (by decide) (by decide) ((lg_b a b c (i := 1) (by norm_num)).symm.trans (b1.trans (congrArg (·+(1 : ℕ)*Real.log x) (lg_b a b c (i := 0) (by norm_num)))))
  have b4 : lg a b c 11 = lg a b c 7+(0 : ℕ)*Real.log x := by push_cast; linear_combination (1/2 : ℝ)*((e132+e325)-(e101+e300))+(0/1 : ℝ)*hx
  replace b4 := pw_neg x1 h.ob (i := 4) (by norm_num) (by decide) (by decide) ((lg_b a b c (i := 4) (by norm_num)).symm.trans (b4.trans (congrArg (·+(0 : ℕ)*Real.log x) (lg_b a b c (i := 0) (by norm_num)))))
  have b6 : lg a b c 13 = lg a b c 7+(3 : ℕ)*Real.log x := by push_cast; linear_combination (1/2 : ℝ)*((2*e17+4*e23+e59+2*e113+e186+2*e288)-(4*e65+3*e71+2*e101+e155+e270+e283))+(3/1 : ℝ)*hx
  replace b6 := pw_neg x1 h.ob (i := 6) (by norm_num) (by decide) (by decide) ((lg_b a b c (i := 6) (by norm_num)).symm.trans (b6.trans (congrArg (·+(3 : ℕ)*Real.log x) (lg_b a b c (i := 0) (by norm_num)))))
  have l47 : a 0*b 6+a 0*v+u = 0 := (k 47 (by decide +kernel)).2
  have l132 : a 2*b 4+a 2*v+u = 0 := (k 132 (by decide +kernel)).2
  have l149 : a 3*b 0+a 3*v+u = 0 := (k 149 (by decide +kernel)).2
  have l203 : a 4*b 1+a 4*v+u = 0 := (k 203 (by decide +kernel)).2
  simp only [a2,a3,a4,b1,b4,b6] at l47 l132 l149 l203
  exact line8 (h.oa.pos 0 (by norm_num) (by decide)) (h.ob.pos 0 (by norm_num) (by decide)) x1 l47 l132 l149 l203
/-- Structure 3: the numbers are powers of one ratio, and the cells 165 246 302 410 are not on a line. -/
theorem x544_S3 : ExclK d544 s544_S3 := by
  intro a b c h F g
  refine finB_sound d544_right p544_right h F (w := 0x800000000000020001000000001000000000000000000000000) (fun u v _ _ k => ?_) g.1.1 g.1.2.1 (by decide +kernel)
  have e17 : lg a b c 0+lg a b c 9+lg a b c 17 = 0 := sol_log h (g.2 17 (by decide +kernel))
  have e23 : lg a b c 0+lg a b c 10+lg a b c 16 = 0 := sol_log h (g.2 23 (by decide +kernel))
  have e48 : lg a b c 0+lg a b c 13+lg a b c 20 = 0 := sol_log h (g.2 48 (by decide +kernel))
  have e59 : lg a b c 1+lg a b c 8+lg a b c 17 = 0 := sol_log h (g.2 59 (by decide +kernel))
  have e65 : lg a b c 1+lg a b c 9+lg a b c 16 = 0 := sol_log h (g.2 65 (by decide +kernel))
  have e71 : lg a b c 1+lg a b c 10+lg a b c 15 = 0 := sol_log h (g.2 71 (by decide +kernel))
  have e90 : lg a b c 1+lg a b c 12+lg a b c 20 = 0 := sol_log h (g.2 90 (by decide +kernel))
  have e96 : lg a b c 1+lg a b c 13+lg a b c 19 = 0 := sol_log h (g.2 96 (by decide +kernel))
  have e101 : lg a b c 2+lg a b c 7+lg a b c 17 = 0 := sol_log h (g.2 101 (by decide +kernel))
  have e107 : lg a b c 2+lg a b c 8+lg a b c 16 = 0 := sol_log h (g.2 107 (by decide +kernel))
  have e113 : lg a b c 2+lg a b c 9+lg a b c 15 = 0 := sol_log h (g.2 113 (by decide +kernel))
  have e132 : lg a b c 2+lg a b c 11+lg a b c 20 = 0 := sol_log h (g.2 132 (by decide +kernel))
  have e138 : lg a b c 2+lg a b c 12+lg a b c 19 = 0 := sol_log h (g.2 138 (by decide +kernel))
  have e155 : lg a b c 3+lg a b c 8+lg a b c 15 = 0 := sol_log h (g.2 155 (by decide +kernel))
  have e197 : lg a b c 4+lg a b c 7+lg a b c 15 = 0 := sol_log h (g.2 197 (by decide +kernel))
  have e251 : lg a b c 5+lg a b c 7+lg a b c 20 = 0 := sol_log h (g.2 251 (by decide +kernel))
  have e257 : lg a b c 5+lg a b c 8+lg a b c 19 = 0 := sol_log h (g.2 257 (by decide +kernel))
  have e276 : lg a b c 5+lg a b c 11+lg a b c 17 = 0 := sol_log h (g.2 276 (by decide +kernel))
  have e282 : lg a b c 5+lg a b c 12+lg a b c 16 = 0 := sol_log h (g.2 282 (by decide +kernel))
  obtain ⟨x,x1,hx⟩ := ratio_of h 1 (by norm_num) (by decide)
  have a1 : lg a b c 1 = lg a b c 0+(1 : ℕ)*Real.log x := by push_cast; linear_combination (1/1 : ℝ)*hx
  replace a1 := pw_pos x1 h.oa (i := 1) (by norm_num) (by decide) (by decide) ((lg_a a b c (i := 1) (by norm_num)).symm.trans (a1.trans (congrArg (·+(1 : ℕ)*Real.log x) (lg_a a b c (i := 0) (by norm_num)))))
  have a2 : lg a b c 2 = lg a b c 0+(2 : ℕ)*Real.log x := by push_cast; linear_combination (1/1 : ℝ)*((e17+e107)-(e59+e65))+(2/1 : ℝ)*hx
  replace a2 := pw_pos x1 h.oa (i := 2) (by norm_num) (by decide) (by decide) ((lg_a a b c (i := 2) (by norm_num)).symm.trans (a2.trans (congrArg (·+(2 : ℕ)*Real.log x) (lg_a a b c (i := 0) (by norm_num)))))
  have a3 : lg a b c 3 = lg a b c 0+(3 : ℕ)*Real.log x := by push_cast; linear_combination (1/1 : ℝ)*((e17+e23+e155)-(e59+e65+e71))+(3/1 : ℝ)*hx
  replace a3 := pw_pos x1 h.oa (i := 3) (by norm_num) (by decide) (by decide) ((lg_a a b c (i := 3) (by norm_num)).symm.trans (a3.trans (congrArg (·+(3 : ℕ)*Real.log x) (lg_a a b c (i := 0) (by norm_num)))))
  have a4 : lg a b c 4 = lg a b c 0+(4 : ℕ)*Real.log x := by push_cast; linear_combination (1/1 : ℝ)*((e17+2*e23+e113+e197)-(2*e65+2*e71+e101))+(4/1 : ℝ)*hx
  replace a4 := pw_pos x1 h.oa (i := 4) (by norm_num) (by decide) (by decide) ((lg_a a b c (i := 4) (by norm_num)).symm.trans (a4.trans (congrArg (·+(4 : ℕ)*Real.log x) (lg_a a b c (i := 0) (by norm_num)))))
  have b1 : lg a b c 8 = lg a b c 7+(1 : ℕ)*Real.log x := by push_cast; linear_combination (1/1 : ℝ)*((e17+e107)-(e65+e101))+(1/1 : ℝ)*hx
  replace b1 := pw_pos x1 h.ob (i := 1) (by norm_num) (by decide) (by decide) ((lg_b a b c (i := 1) (by norm_num)).symm.trans (b1.trans (congrArg (·+(1 : ℕ)*Real.log x) (lg_b a b c (i := 0) (by norm_num)))))
  have b4 : lg a b c 11 = lg a b c 7+(0 : ℕ)*Real.log x := by push_cast; linear_combination (1/2 : ℝ)*((e132+e276)-(e101+e251))+(0/1 : ℝ)*hx
  replace b4 := pw_neg x1 h.ob (i := 4) (by norm_num) (by decide) (by decide) ((lg_b a b c (i := 4) (by norm_num)).symm.trans (b4.trans (congrArg (·+(0 : ℕ)*Real.log x) (lg_b a b c (i := 0) (by norm_num)))))
  have b6 : lg a b c 13 = lg a b c 7+(2 : ℕ)*Real.log x := by push_cast; linear_combination (1/2 : ℝ)*((4*e48+e138+e257+e282)-(2*e90+2*e96+e107+2*e251))+(2/1 : ℝ)*hx
  replace b6 := pw_neg x1 h.ob (i := 6) (by norm_num) (by decide) (by decide) ((lg_b a b c (i := 6) (by norm_num)).symm.trans (b6.trans (congrArg (·+(2 : ℕ)*Real.log x) (lg_b a b c (i := 0) (by norm_num)))))
  have l96 : a 1*b 6+a 1*v+u = 0 := (k 96 (by decide +kernel)).2
  have l132 : a 2*b 4+a 2*v+u = 0 := (k 132 (by decide +kernel)).2
  have l149 : a 3*b 0+a 3*v+u = 0 := (k 149 (by decide +kernel)).2
  have l203 : a 4*b 1+a 4*v+u = 0 := (k 203 (by decide +kernel)).2
  simp only [a1,a2,a3,a4,b1,b4,b6] at l96 l132 l149 l203
  exact line14 (h.oa.pos 0 (by norm_num) (by decide)) (h.ob.pos 0 (by norm_num) (by decide)) x1 l96 l132 l149 l203
/-- Structure 2: the numbers are powers of one ratio, and the cells 246 302 410 634 are not on a line. -/
theorem x544_S2 : ExclK d544 s544_S2 := by
  intro a b c h F g
  refine finB_sound d544_right p544_right h F (w := 0x80000000000000000000000000000800000000000020001000000000000000000000000000000000) (fun u v _ _ k => ?_) g.1.1 g.1.2.1 (by decide +kernel)
  have e17 : lg a b c 0+lg a b c 9+lg a b c 17 = 0 := sol_log h (g.2 17 (by decide +kernel))
  have e23 : lg a b c 0+lg a b c 10+lg a b c 16 = 0 := sol_log h (g.2 23 (by decide +kernel))
  have e48 : lg a b c 0+lg a b c 13+lg a b c 20 = 0 := sol_log h (g.2 48 (by decide +kernel))
  have e65 : lg a b c 1+lg a b c 9+lg a b c 16 = 0 := sol_log h (g.2 65 (by decide +kernel))
  have e71 : lg a b c 1+lg a b c 10+lg a b c 15 = 0 := sol_log h (g.2 71 (by decide +kernel))
  have e90 : lg a b c 1+lg a b c 12+lg a b c 20 = 0 := sol_log h (g.2 90 (by decide +kernel))
  have e96 : lg a b c 1+lg a b c 13+lg a b c 19 = 0 := sol_log h (g.2 96 (by decide +kernel))
  have e101 : lg a b c 2+lg a b c 7+lg a b c 17 = 0 := sol_log h (g.2 101 (by decide +kernel))
  have e107 : lg a b c 2+lg a b c 8+lg a b c 16 = 0 := sol_log h (g.2 107 (by decide +kernel))
  have e113 : lg a b c 2+lg a b c 9+lg a b c 15 = 0 := sol_log h (g.2 113 (by decide +kernel))
  have e138 : lg a b c 2+lg a b c 12+lg a b c 19 = 0 := sol_log h (g.2 138 (by decide +kernel))
  have e149 : lg a b c 3+lg a b c 7+lg a b c 16 = 0 := sol_log h (g.2 149 (by decide +kernel))
  have e155 : lg a b c 3+lg a b c 8+lg a b c 15 = 0 := sol_log h (g.2 155 (by decide +kernel))
  have e180 : lg a b c 3+lg a b c 11+lg a b c 19 = 0 := sol_log h (g.2 180 (by decide +kernel))
  have e197 : lg a b c 4+lg a b c 7+lg a b c 15 = 0 := sol_log h (g.2 197 (by decide +kernel))
  have e300 : lg a b c 6+lg a b c 7+lg a b c 20 = 0 := sol_log h (g.2 300 (by decide +kernel))
  have e306 : lg a b c 6+lg a b c 8+lg a b c 19 = 0 := sol_log h (g.2 306 (by decide +kernel))
  have e324 : lg a b c 6+lg a b c 11+lg a b c 16 = 0 := sol_log h (g.2 324 (by decide +kernel))
  have e330 : lg a b c 6+lg a b c 12+lg a b c 15 = 0 := sol_log h (g.2 330 (by decide +kernel))
  obtain ⟨x,x1,hx⟩ := ratio_of h 2 (by norm_num) (by decide)
  have a2 : lg a b c 2 = lg a b c 0+(4 : ℕ)*Real.log x := by push_cast; linear_combination (1/2 : ℝ)*((2*e48+2*e138)-(2*e90+2*e96))+(4/2 : ℝ)*hx
  replace a2 := pw_pos x1 h.oa (i := 2) (by norm_num) (by decide) (by decide) ((lg_a a b c (i := 2) (by norm_num)).symm.trans (a2.trans (congrArg (·+(4 : ℕ)*Real.log x) (lg_a a b c (i := 0) (by norm_num)))))
  have a3 : lg a b c 3 = lg a b c 0+(6 : ℕ)*Real.log x := by push_cast; linear_combination (1/2 : ℝ)*((2*e23+2*e48+2*e138+2*e155)-(2*e71+2*e90+2*e96+2*e107))+(6/2 : ℝ)*hx
  replace a3 := pw_pos x1 h.oa (i := 3) (by norm_num) (by decide) (by decide) ((lg_a a b c (i := 3) (by norm_num)).symm.trans (a3.trans (congrArg (·+(6 : ℕ)*Real.log x) (lg_a a b c (i := 0) (by norm_num)))))
  have a4 : lg a b c 4 = lg a b c 0+(8 : ℕ)*Real.log x := by push_cast; linear_combination (1/2 : ℝ)*((2*e17+4*e23+2*e113+2*e197)-(4*e65+4*e71+2*e101))+(8/2 : ℝ)*hx
  replace a4 := pw_pos x1 h.oa (i := 4) (by norm_num) (by decide) (by decide) ((lg_a a b c (i := 4) (by norm_num)).symm.trans (a4.trans (congrArg (·+(8 : ℕ)*Real.log x) (lg_a a b c (i := 0) (by norm_num)))))
  have a6 : lg a b c 6 = lg a b c 0+(5 : ℕ)*Real.log x := by push_cast; linear_combination (1/2 : ℝ)*((3*e23+2*e113+e306+e330)-(2*e65+3*e71+e107+e138))+(5/2 : ℝ)*hx
  replace a6 := pw_neg x1 h.oa (i := 6) (by norm_num) (by decide) (by decide) ((lg_a a b c (i := 6) (by norm_num)).symm.trans (a6.trans (congrArg (·+(5 : ℕ)*Real.log x) (lg_a a b c (i := 0) (by norm_num)))))
  have b1 : lg a b c 8 = lg a b c 7+(2 : ℕ)*Real.log x := by push_cast; linear_combination (1/2 : ℝ)*((2*e17+2*e107)-(2*e65+2*e101))+(2/2 : ℝ)*hx
  replace b1 := pw_pos x1 h.ob (i := 1) (by norm_num) (by decide) (by decide) ((lg_b a b c (i := 1) (by norm_num)).symm.trans (b1.trans (congrArg (·+(2 : ℕ)*Real.log x) (lg_b a b c (i := 0) (by norm_num)))))
  have b3 : lg a b c 10 = lg a b c 7+(6 : ℕ)*Real.log x := by push_cast; linear_combination (1/2 : ℝ)*((2*e17+4*e23+2*e113)-(4*e65+2*e71+2*e101))+(6/2 : ℝ)*hx
  replace b3 := pw_pos x1 h.ob (i := 3) (by norm_num) (by decide) (by decide) ((lg_b a b c (i := 3) (by norm_num)).symm.trans (b3.trans (congrArg (·+(6 : ℕ)*Real.log x) (lg_b a b c (i := 0) (by norm_num)))))
  have b4 : lg a b c 11 = lg a b c 7+(1 : ℕ)*Real.log x := by push_cast; linear_combination (1/2 : ℝ)*((e48+e180+e324)-(e96+e149+e300))+(1/2 : ℝ)*hx
  replace b4 := pw_neg x1 h.ob (i := 4) (by norm_num) (by decide) (by decide) ((lg_b a b c (i := 4) (by norm_num)).symm.trans (b4.trans (congrArg (·+(1 : ℕ)*Real.log x) (lg_b a b c (i := 0) (by norm_num)))))
  have l132 : a 2*b 4+a 2*v+u = 0 := (k 132 (by decide +kernel)).2
  have l149 : a 3*b 0+a 3*v+u = 0 := (k 149 (by decide +kernel)).2
  have l203 : a 4*b 1+a 4*v+u = 0 := (k 203 (by decide +kernel)).2
  have l319 : a 6*b 3+a 6*v+u = 0 := (k 319 (by decide +kernel)).2
  simp only [a2,a3,a4,a6,b1,b3,b4] at l132 l149 l203 l319
  exact line15 (h.oa.pos 0 (by norm_num) (by decide)) (h.ob.pos 0 (by norm_num) (by decide)) x1 l132 l149 l203 l319
end MixSeven
namespace MixSeven
open AddSeven Finset
/-- Evaluate a number before it is used. -/
def frc {α : Type} (n : ℕ) (f : ℕ → α) : α := Nat.casesOn n (f 0) fun k => f (Nat.succ k)
def ones : ℕ := 31828687130226401637050536789795514059715404495050094614691019248562308626412218127220737
def sevs : ℕ := 4042243265538753007905418172304030285583856370871362016065759444567413195554351702157033599
def stepL (v s : ℕ) : ℕ :=
  Nat.land (Nat.lor (Nat.add v (Nat.land v s)) (Nat.land v (Nat.xor sevs s))) sevs
def goL (M : ℕ) : List ℕ → ℕ → (ℕ → Bool) → Bool
  | [], v, k => k v
  | j :: l, v, k => frc (Nat.land (Nat.shiftRight M (Nat.mul 7 j)) sevs) fun s => frc (stepL v s) fun w => goL M l w k
def cntL (z : ℕ) : ℕ :=
  Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.land z ones) (Nat.land (Nat.shiftRight z 1) ones))
    (Nat.land (Nat.shiftRight z 2) ones)) (Nat.land (Nat.shiftRight z 3) ones)) (Nat.land (Nat.shiftRight z 4) ones))
    (Nat.land (Nat.shiftRight z 5) ones)) (Nat.land (Nat.shiftRight z 6) ones)
/-- Seven lanes with counts: each is at least 3, and the defects add up to at most `d`. -/
def chkL : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | n+1, c, d => frc (Nat.land c 127) fun x => Nat.ble 3 x && (Nat.ble (Nat.sub 6 x) d &&
      frc (Nat.sub d (Nat.sub 6 x)) fun e => frc (Nat.shiftRight c 49) fun c => chkL n c e)
def cols (q : ℕ) (x : Bool) : List ℕ := [6,5,4,3,2,1,0].filter fun j => cls q j == x
def okL (q M : ℕ) : Bool :=
  goL M (cols q false) sevs fun v => goL M (cols q true) sevs fun w =>
    frc (Nat.add (cntL (Nat.xor sevs v)) (cntL (Nat.xor sevs w))) fun c => chkL 7 c 9
def Dat.sel (o : ℕ) (A B C : ℕ) : ℕ := match o with | 0 => A | 1 => B | _ => C
def Dat.runC (D : Dat) (F : ℕ → St → Bool) : List ℕ → List St → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | t :: l, ((A,B,C),K) :: s =>
    frc (t/15) fun n => frc (n/49%7) fun i => frc (n/7%7) fun j => frc (n%7) fun m =>
    match t%5 with
    | 0 => !okL (D.snd (t/5%3)) (Dat.sel (t/5%3) A B C) && D.runC F l s
    | 1 => !(frc (Dat.sel (t/5%3) (Nat.land A (D.mk1 0 i j m)) (Nat.land B (D.mk1 1 j m i)) (Nat.land C (D.mk1 2 m i j)))
        fun X => okL (D.snd (t/5%3)) X) &&
      frc (del A i j m) fun A => frc (del B j m i) fun B => frc (del C m i j) fun C => D.runC F l (((A,B,C),K) :: s)
    | 2 => !(frc (Dat.sel (t/5%3) (del A i j m) (del B j m i) (del C m i j)) fun X => okL (D.snd (t/5%3)) X) &&
      frc (Nat.land A (D.mk1 0 i j m)) fun A => frc (Nat.land B (D.mk1 1 j m i)) fun B =>
      frc (Nat.land C (D.mk1 2 m i j)) fun C => frc (Nat.lor K (2^(49*i+7*j+m))) fun K => D.runC F l (((A,B,C),K) :: s)
    | 3 =>
      frc (Nat.land A (D.mk1 0 i j m)) fun A' => frc (Nat.land B (D.mk1 1 j m i)) fun B' =>
      frc (Nat.land C (D.mk1 2 m i j)) fun C' => frc (Nat.lor K (2^(49*i+7*j+m))) fun K' =>
      frc (del A i j m) fun A => frc (del B j m i) fun B => frc (del C m i j) fun C =>
        D.runC F l (((A',B',C'),K') :: ((A,B,C),K) :: s)
    | _ => F (t/5) ((A,B,C),K) && D.runC F l s
/-- A cell as a number with 21 digits. -/
def pkC (n : ℕ) : ℕ := Nat.add (Nat.add (2^(Nat.mul 32 (n/49))) (2^(Nat.mul 32 (7+n/7%7)))) (2^(Nat.mul 32 (14+n%7)))
def pkL : List ℕ → ℕ → (ℕ → Bool) → Bool
  | [], s, k => k s
  | n :: l, s, k => frc (Nat.add s (pkC n)) fun s => pkL l s k
def allK (K : ℕ) : List ℕ → Bool
  | [] => true
  | n :: l => inK K n && allK K l
/-- `Dat.cert` with packed equations. -/
def Dat.certC (D : Dat) (S : St) (z : ℕ × ℕ × ℕ × List ℕ × List ℕ) : Bool :=
  match z with
  | (m,x,y,P,N) =>
    allK S.2 P && (allK S.2 N && (Nat.blt 0 m && (Nat.blt (Nat.add m (Nat.add P.length N.length)) 1000 &&
      bif Nat.blt x 21 then
        Nat.blt y 21 && (Nat.beq (x/7) (y/7) && (!Nat.beq x y && ((cls (D.fst (x/7)) (x%7) == cls (D.fst (x/7)) (y%7)) &&
          pkL P (Nat.mul m (2^(Nat.mul 32 y))) fun s => pkL N (Nat.mul m (2^(Nat.mul 32 x))) fun t => Nat.beq s t)))
      else
        Nat.blt y 343 && (bsS D.p D.q D.r y && (Nat.beq (Nat.land (Nat.shiftRight S.1.1 y) 1) 0 &&
          pkL P 0 fun s => pkL N (Nat.mul m (pkC y)) fun t => Nat.beq s t)))))
def Dat.endsC (D : Dat) (P : Pack) (G : List St) (Z : List (ℕ × ℕ × ℕ × List ℕ × List ℕ)) (k : ℕ) (S : St) : Bool :=
  match k with
  | 0 => finF P S.1.1
  | 1 => G.any (sameK S)
  | k+2 => D.certC S (Z.getD k (0,0,0,[],[]))
theorem frc_eq {α : Type} (n : ℕ) (f : ℕ → α) : frc n f = f n := by cases n <;> rfl
def lane (X i : ℕ) : ℕ := X/2^(49*i)%2^49
theorem lane_bit (X i j : ℕ) : (lane X i).testBit j = (decide (j < 49) && X.testBit (49*i+j)) := by
  rw [lane,Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow,Nat.add_comm]
theorem lane_land (X Y i : ℕ) : lane (Nat.land X Y) i = lane X i &&& lane Y i := Nat.eq_of_testBit_eq fun j => by
  change (lane (X &&& Y) i).testBit j = _
  simp only [lane_bit,Nat.testBit_land]; cases decide (j < 49) <;> simp
theorem lane_lor (X Y i : ℕ) : lane (Nat.lor X Y) i = lane X i ||| lane Y i := Nat.eq_of_testBit_eq fun j => by
  change (lane (X ||| Y) i).testBit j = _
  simp only [lane_bit,Nat.testBit_lor]; cases decide (j < 49) <;> simp
theorem lane_xor (X Y i : ℕ) : lane (Nat.xor X Y) i = lane X i ^^^ lane Y i := Nat.eq_of_testBit_eq fun j => by
  change (lane (X ^^^ Y) i).testBit j = _
  simp only [lane_bit,Nat.testBit_xor]; cases decide (j < 49) <;> simp
theorem lane_add {X Y : ℕ} (h : ∀ i < 7, lane X i+lane Y i < 2^49) {i : ℕ} (hi : i < 7) :
    lane (Nat.add X Y) i = lane X i+lane Y i := by
  have key : ∀ k ≤ 7, (X+Y)/2^(49*k) = X/2^(49*k)+Y/2^(49*k) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have a := h k (by omega)
      have e : 2^(49*(k+1)) = 2^(49*k)*2^49 := by rw [← pow_add]; rfl
      rw [e,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul,ih (by omega)]
      unfold lane at a
      norm_num at a ⊢
      omega
  have a := h i hi
  change (X+Y)/2^(49*i)%2^49 = _
  rw [key i hi.le]
  unfold lane at a ⊢
  exact (Nat.add_mod _ _ _).trans (Nat.mod_eq_of_lt a)
theorem lane_sevs : ∀ i < 7, lane sevs i = 127 := by decide +kernel
theorem lane_ones : ∀ i < 7, lane ones i = 1 := by decide +kernel
theorem lab_lane {M i j : ℕ} (hi : i < 7) : lane (Nat.land (Nat.shiftRight M (Nat.mul 7 j)) sevs) i = lab M i j := by
  rw [lane_land,lane_sevs i hi]
  refine Nat.eq_of_testBit_eq fun k => ?_
  rw [Nat.testBit_land,lane_bit,show (127 : ℕ) = 2^7-1 by norm_num,Nat.testBit_two_pow_sub_one]
  change _ = ((M >>> (49*i+7*j))%2^7).testBit k
  rw [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
  change (decide (k < 49) && (M >>> (7*j)).testBit (49*i+k) && decide (k < 7)) = _
  rw [Nat.testBit_shiftRight,show 7*j+(49*i+k) = 49*i+7*j+k by omega]
  by_cases h : k < 7
  · simp [h,show k < 49 by omega]
  · simp [h]
theorem xor_sev : ∀ s < 128, 127 ^^^ s = 127-s := by decide +kernel
theorem stepL_lane {v s : ℕ} {f g : ℕ → ℕ} (hv : ∀ i < 7, lane v i = f i ∧ f i < 128)
    (hs : ∀ i < 7, lane s i = g i ∧ g i < 128) {i : ℕ} (hi : i < 7) : lane (stepL v s) i = step (f i) (g i) := by
  have a : ∀ i < 7, lane v i+lane (Nat.land v s) i < 2^49 := fun i hi => by
    have x : lane v i &&& lane s i ≤ lane v i := Nat.and_le_left
    rw [lane_land]; have := (hv i hi).1; have := (hv i hi).2; norm_num; omega
  unfold stepL step
  rw [lane_land,lane_lor,lane_add a hi,lane_land,lane_land,lane_xor,lane_sevs i hi,(hv i hi).1,(hs i hi).1,
    xor_sev _ (hs i hi).2]
  exact Nat.and_two_pow_sub_one_eq_mod _ 7
theorem step_lt (v s : ℕ) : step v s < 128 := Nat.mod_lt _ (by norm_num)
theorem lab_lt (M i j : ℕ) : lab M i j < 128 := Nat.mod_lt _ (by norm_num)
/-- The chain of the columns in `l`. -/
def foldR (M i : ℕ) : List ℕ → ℕ → ℕ
  | [], v => v
  | j :: l, v => foldR M i l (step v (lab M i j))
theorem goL_eq (M : ℕ) (k : ℕ → Bool) : ∀ (l : List ℕ) (v : ℕ) (f : ℕ → ℕ), (∀ i < 7, lane v i = f i ∧ f i < 128) →
    ∃ w, goL M l v k = k w ∧ ∀ i < 7, lane w i = foldR M i l (f i) ∧ foldR M i l (f i) < 128
  | [], v, f, h => ⟨v,rfl,h⟩
  | j :: l, v, f, h => by
    obtain ⟨w,e,x⟩ := goL_eq M k l (stepL v (Nat.land (Nat.shiftRight M (Nat.mul 7 j)) sevs))
      (fun i => step (f i) (lab M i j))
      fun i hi => ⟨stepL_lane h (fun i hi => ⟨lab_lane hi,lab_lt _ _ _⟩) hi,step_lt _ _⟩
    exact ⟨w,by rw [goL,frc_eq,frc_eq]; exact e,x⟩
theorem step_zero : ∀ v < 128, step v 0 = v := by decide +kernel
theorem foldR_filter {M N i : ℕ} (c : ℕ → Bool) (h : ∀ j < 7, lab N i j = if c j then lab M i j else 0) :
    ∀ (l : List ℕ), (∀ j ∈ l, j < 7) → ∀ v < 128, foldR N i l v = foldR M i (l.filter c) v
  | [], _, v, _ => rfl
  | j :: l, hl, v, hv => by
    have ih := foldR_filter c h l fun x hx => hl x (List.mem_cons_of_mem _ hx)
    rw [foldR,h j (hl j List.mem_cons_self)]
    by_cases k : c j = true
    · rw [if_pos k,ih _ (step_lt _ _),List.filter_cons_of_pos k]; rfl
    · rw [if_neg k,step_zero v hv,ih _ hv,List.filter_cons_of_neg k]
theorem lab_half {D : Dat} (R : D.Right) {o M i j : ℕ} {x : Bool} {k : ℕ} (hk : k < 6) (e : D.snd (k/2) = D.snd o)
    (f : Nat.beq (k%2) 1 = x) (hi : i < 7) (hj : j < 7) :
    lab (Nat.land M (D.hf.getD k 0)) i j = if (cls (D.snd o) j == x) = true then lab M i j else 0 := by
  refine Nat.eq_of_testBit_eq fun m => ?_
  have L : ∀ N, (lab N i j).testBit m = (decide (m < 7) && N.testBit (49*i+7*j+m)) := fun N => by
    change ((N >>> (49*i+7*j))%2^7).testBit m = _
    rw [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
  rw [L]
  change (_ && (M &&& _).testBit _) = _
  rw [Nat.testBit_land,R.hf,Dat.hfT,getD_map _ hk]
  by_cases hm : m < 7
  · rw [(bits_spec _ 343).2 _ (by omega),e,f]
    simp only [hfS,(cell_parts (i := i) hj hm).2.1]
    by_cases z : (cls (D.snd o) j == x) = true
    · rw [if_pos z,L,z]; simp
    · rw [if_neg z,eq_false_of_ne_true z]; simp
  · split_ifs
    · rw [L]; simp [hm]
    · simp [hm]
theorem row_fold (M i : ℕ) : row M i = zeros (foldR M i [6,5,4,3,2,1,0] 127) 7 := rfl
theorem zeros_xor : ∀ v < 128, zeros v 7 = ((127 ^^^ v) &&& 1)+(((127 ^^^ v) >>> 1) &&& 1)+(((127 ^^^ v) >>> 2) &&& 1)+
    (((127 ^^^ v) >>> 3) &&& 1)+(((127 ^^^ v) >>> 4) &&& 1)+(((127 ^^^ v) >>> 5) &&& 1)+(((127 ^^^ v) >>> 6) &&& 1) := by
  decide +kernel
theorem lane_shift {z b i t : ℕ} (hi : i < 7) (hz : lane z i = t) (hb : b < 7) :
    lane (Nat.land (Nat.shiftRight z b) ones) i = (t >>> b) &&& 1 := by
  rw [lane_land,lane_ones i hi]
  refine Nat.eq_of_testBit_eq fun j => ?_
  rw [Nat.testBit_land,Nat.testBit_land,lane_bit,Nat.testBit_shiftRight,← hz,lane_bit]
  change (decide (j < 49) && (z >>> b).testBit (49*i+j) && _) = _
  rw [Nat.testBit_shiftRight,show (1 : ℕ) = 2^1-1 by norm_num,Nat.testBit_two_pow_sub_one]
  by_cases k : j = 0
  · subst k; simp [show b < 49 by omega,Nat.add_comm]
  · simp [k]
theorem cntL_lane {z : ℕ} {f : ℕ → ℕ} (h : ∀ i < 7, lane z i = 127 ^^^ f i ∧ f i < 128) {i : ℕ} (hi : i < 7) :
    lane (cntL z) i = zeros (f i) 7 := by
  have S : ∀ b < 7, ∀ i < 7, lane (Nat.land (Nat.shiftRight z b) ones) i = ((127 ^^^ f i) >>> b) &&& 1 :=
    fun b hb i hi => lane_shift hi (h i hi).1 hb
  have S0 : ∀ i < 7, lane (Nat.land z ones) i = (127 ^^^ f i) &&& 1 := fun i hi => S 0 (by norm_num) i hi
  have o : ∀ x : ℕ, x &&& 1 ≤ 1 := fun x => Nat.and_le_right
  have big : (100 : ℕ) < 2^49 := by norm_num
  have A1 : ∀ i < 7, _ := fun i hi => (lane_add (X := Nat.land z ones) (Y := Nat.land (Nat.shiftRight z 1) ones)
    (fun i hi => by rw [S0 i hi,S 1 (by norm_num) i hi]; have := o (127 ^^^ f i); have := o ((127 ^^^ f i) >>> 1); omega) hi).trans
      (congrArg₂ (·+·) (S0 i hi) (S 1 (by norm_num) i hi))
  have ST : ∀ {X : ℕ} {g : ℕ → ℕ} (b : ℕ), b < 7 → (∀ i < 7, lane X i = g i) → (∀ i < 7, g i ≤ 50) → ∀ i < 7,
      lane (Nat.add X (Nat.land (Nat.shiftRight z b) ones)) i = g i+(((127 ^^^ f i) >>> b) &&& 1) :=
    fun {X g} b hb e l i hi => (lane_add (fun i hi => by
      rw [e i hi,S b hb i hi]; have := l i hi; have := o ((127 ^^^ f i) >>> b); omega) hi).trans
        (congrArg₂ (·+·) (e i hi) (S b hb i hi))
  have B : ∀ i b, ((127 ^^^ f i) >>> b) &&& 1 ≤ 1 := fun i b => o _
  have B0 : ∀ i, (127 ^^^ f i) &&& 1 ≤ 1 := fun i => o _
  have A2 := ST 2 (by norm_num) A1 fun i _ => by have := B0 i; have := B i 1; omega
  have A3 := ST 3 (by norm_num) A2 fun i _ => by have := B0 i; have := B i 1; have := B i 2; omega
  have A4 := ST 4 (by norm_num) A3 fun i _ => by have := B0 i; have := B i 1; have := B i 2; have := B i 3; omega
  have A5 := ST 5 (by norm_num) A4 fun i _ => by
    have := B0 i; have := B i 1; have := B i 2; have := B i 3; have := B i 4; omega
  have A6 := ST 6 (by norm_num) A5 fun i _ => by
    have := B0 i; have := B i 1; have := B i 2; have := B i 3; have := B i 4; have := B i 5; omega
  rw [zeros_xor _ (h i hi).2]
  exact A6 i hi
theorem lane_next (c i : ℕ) : lane (Nat.shiftRight c 49) i = lane c (i+1) := by
  change (c >>> 49)/2^(49*i)%2^49 = c/2^(49*(i+1))%2^49
  rw [Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul,← pow_add]; congr 3; ring
/-- The test on the lanes is the test on the rows. -/
theorem chkL_eq : ∀ (n c d : ℕ), (∀ i < n, lane c i < 128) →
    (chkL n c d = true ↔ (∀ i < n, 3 ≤ lane c i) ∧ ∑ i ∈ range n, (6-lane c i) ≤ d)
  | 0, c, d, _ => by simp [chkL]
  | n+1, c, d, h => by
    have h0 := h 0 (by omega)
    have x : Nat.land c 127 = lane c 0 := by
      have a : lane c 0 = c%2^49 := by simp [lane]
      have b : Nat.land c 127 = c%2^7 := Nat.and_two_pow_sub_one_eq_mod c 7
      rw [b]; rw [a] at h0 ⊢; norm_num at h0 ⊢; omega
    have ih := chkL_eq n (Nat.shiftRight c 49) (d-(6-lane c 0)) fun i hi => by rw [lane_next]; exact h _ (by omega)
    simp only [lane_next] at ih
    rw [chkL,frc_eq,frc_eq,frc_eq,x,Bool.and_eq_true,Bool.and_eq_true,Nat.ble_eq,Nat.ble_eq]
    change 3 ≤ _ ∧ 6-lane c 0 ≤ d ∧ chkL n (Nat.shiftRight c 49) (d-(6-lane c 0)) = true ↔ _
    rw [ih,sum_range_succ']
    constructor
    · rintro ⟨p1,p2,p3,p4⟩
      refine ⟨fun i hi => ?_,by omega⟩
      cases i with
      | zero => exact p1
      | succ i => exact p3 i (by omega)
    · rintro ⟨p1,p2⟩
      exact ⟨p1 0 (by omega),by omega,fun i hi => p1 _ (by omega),by omega⟩
theorem okRow_iff (r : ℕ → ℕ) : okRow r = true ↔ (∀ i < 7, 3 ≤ r i) ∧ ∑ i ∈ range 7, (6-r i) ≤ 9 := by
  constructor
  · intro h
    simp only [okRow,Bool.and_eq_true,Nat.ble_eq] at h
    simp only [sum_range_succ,sum_range_zero,zero_add]
    refine ⟨fun i hi => ?_,by omega⟩
    interval_cases i <;> omega
  · exact fun h => okRow_of (f := r) (fun _ _ => le_rfl) h.1 h.2
theorem okL_eq {D : Dat} (R : D.Right) {o : ℕ} (ho : o < 3) (M : ℕ) : okL (D.snd o) M = D.okS o M := by
  have s0 : ∀ i < 7, lane sevs i = 127 ∧ 127 < 128 := fun i hi => ⟨lane_sevs i hi,by norm_num⟩
  unfold okL
  obtain ⟨v,e1,h1⟩ := goL_eq M (fun v => goL M (cols (D.snd o) true) sevs fun w =>
    frc (Nat.add (cntL (Nat.xor sevs v)) (cntL (Nat.xor sevs w))) fun c => chkL 7 c 9) (cols (D.snd o) false) sevs _ s0
  obtain ⟨w,e2,h2⟩ := goL_eq M (fun w => frc (Nat.add (cntL (Nat.xor sevs v)) (cntL (Nat.xor sevs w))) fun c => chkL 7 c 9)
    (cols (D.snd o) true) sevs _ s0
  rw [e1,e2,frc_eq]
  have cx : ∀ {v : ℕ} {l : List ℕ}, (∀ i < 7, lane v i = foldR M i l 127 ∧ foldR M i l 127 < 128) → ∀ i < 7,
      lane (Nat.xor sevs v) i = 127 ^^^ foldR M i l 127 ∧ foldR M i l 127 < 128 := fun h i hi =>
    ⟨by rw [lane_xor,lane_sevs i hi,(h i hi).1],(h i hi).2⟩
  have mem : ∀ j ∈ [6,5,4,3,2,1,0], j < 7 := by decide
  have H : ∀ (x : Bool) (k : ℕ), k < 6 → D.snd (k/2) = D.snd o → Nat.beq (k%2) 1 = x → ∀ i < 7,
      row (Nat.land M (D.hf.getD k 0)) i = zeros (foldR M i (cols (D.snd o) x) 127) 7 := fun x k hk e f i hi => by
    rw [row_fold,foldR_filter (fun j => cls (D.snd o) j == x) (fun j hj => lab_half R hk e f hi hj) _ mem 127 (by norm_num)]
    rfl
  have H0 := H false (2*o) (by omega) (by congr 1; omega) (by rw [Nat.mul_mod_right]; rfl)
  have H1 := H true (2*o+1) (by omega) (by congr 1; omega) (by rw [Nat.mul_add_mod]; rfl)
  have z7 : ∀ v, zeros v 7 ≤ 7 := fun v => by simp only [zeros]; omega
  have C : ∀ i < 7, lane (Nat.add (cntL (Nat.xor sevs v)) (cntL (Nat.xor sevs w))) i =
      row (Nat.land M (D.hf.getD (2*o) 0)) i+row (Nat.land M (D.hf.getD (2*o+1) 0)) i := fun i hi => by
    rw [lane_add (fun i hi => by
      rw [cntL_lane (cx h1) hi,cntL_lane (cx h2) hi]
      have := z7 (foldR M i (cols (D.snd o) false) 127); have := z7 (foldR M i (cols (D.snd o) true) 127); norm_num; omega) hi,
      cntL_lane (cx h1) hi,cntL_lane (cx h2) hi,H0 i hi,H1 i hi]
  have B : ∀ i < 7, row (Nat.land M (D.hf.getD (2*o) 0)) i+row (Nat.land M (D.hf.getD (2*o+1) 0)) i < 128 := fun i hi => by
    rw [H0 i hi,H1 i hi]
    have := z7 (foldR M i (cols (D.snd o) false) 127); have := z7 (foldR M i (cols (D.snd o) true) 127); omega
  rw [Bool.eq_iff_iff,chkL_eq 7 _ 9 fun i hi => by rw [C i hi]; exact B i hi]
  change _ ↔ okRow _ = true
  rw [okRow_iff,sum_congr rfl fun i hi => by rw [C i (mem_range.mp hi)]]
  exact and_congr_left fun _ => forall₂_congr fun i hi => by rw [C i hi]
theorem ok_sel {D : Dat} (R : D.Right) {o : ℕ} (ho : o < 3) (A B C : ℕ) :
    okL (D.snd o) (Dat.sel o A B C) = D.ok o (A,B,C) := by
  rw [okL_eq R ho]; interval_cases o <;> rfl
theorem digits {B : ℕ} : ∀ (n : ℕ) (f g : ℕ → ℕ), (∀ v < n, f v < B ∧ g v < B) →
    ∑ v ∈ range n, f v*B^v = ∑ v ∈ range n, g v*B^v → ∀ v < n, f v = g v
  | 0, _, _, _, _ => fun v hv => absurd hv (by omega)
  | n+1, f, g, h, e => by
    have a := h 0 (by omega)
    have B0 : 0 < B := by omega
    have S : ∀ f : ℕ → ℕ, ∑ v ∈ range (n+1), f v*B^v = f 0+B*∑ v ∈ range n, f (v+1)*B^v := fun f => by
      rw [sum_range_succ',mul_sum,add_comm,pow_zero,mul_one]; congr 1
      exact sum_congr rfl fun v _ => by rw [pow_succ]; ring
    rw [S,S] at e
    have m := congrArg (·%B) e
    simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt a.1,Nat.mod_eq_of_lt a.2] at m
    rw [m] at e
    have ih := digits n (fun v => f (v+1)) (fun v => g (v+1)) (fun v hv => h _ (by omega))
      (Nat.eq_of_mul_eq_mul_left B0 (Nat.add_left_cancel e))
    intro v hv
    cases v with
    | zero => exact m
    | succ v => exact ih v (by omega)
def dig (f : ℕ → ℕ) : ℕ := ∑ v ∈ range 21, f v*(2^32)^v
theorem dig_inj {f g : ℕ → ℕ} (hf : ∀ v, f v ≤ 100000) (hg : ∀ v, g v ≤ 100000) (e : dig f = dig g) :
    ∀ v < 21, f v = g v := by
  have b : 100000 < 2^32 := by norm_num
  unfold dig at e
  generalize (2 : ℕ)^32 = B at b e
  exact digits 21 f g (fun v _ => ⟨by have := hf v; omega,by have := hg v; omega⟩) e
theorem dig_one (m : ℕ) {x : ℕ} (hx : x < 21) : dig (fun v => bif Nat.beq v x then m else 0) = m*2^(32*x) := by
  rw [dig,sum_eq_single x (fun v _ ne => ?_) fun k => absurd (mem_range.mpr hx) k]
  · rw [show Nat.beq x x = true from Nat.beq_refl x,cond_true,← pow_mul]
  · rw [show Nat.beq v x = false by rw [← Bool.not_eq_true,Nat.beq_eq]; exact ne]; simp
theorem dig_add (f g : ℕ → ℕ) : dig (fun v => f v+g v) = dig f+dig g := by
  simp only [dig,add_mul,sum_add_distrib]
theorem dig_mul (m : ℕ) (f : ℕ → ℕ) : m*dig f = dig fun v => m*f v := by
  simp only [dig,mul_sum,mul_assoc]
theorem dig_occ {n : ℕ} (hn : n < 343) : dig (occ n) = pkC n := by
  have e : occ n = fun v => ((bif Nat.beq v (n/49) then 1 else 0)+(bif Nat.beq v (7+n/7%7) then 1 else 0))+
      (bif Nat.beq v (14+n%7) then 1 else 0) := funext fun v => by
    rw [occ,beq_swap (n/49),beq_swap (7+n/7%7),beq_swap (14+n%7)]
  rw [e,dig_add,dig_add,dig_one 1 (by omega),dig_one 1 (by omega),dig_one 1 (by omega),one_mul,one_mul,one_mul]; rfl
theorem pkL_eq (k : ℕ → Bool) : ∀ (L : List ℕ) (s : ℕ), (∀ n ∈ L, n < 343) → pkL L s k = k (s+dig (co L))
  | [], s, _ => by
    have : dig (co []) = 0 := by simp [dig,co]
    rw [this]; rfl
  | n :: L, s, h => by
    have e : co (n :: L) = fun v => occ n v+co L v := rfl
    rw [pkL,frc_eq,pkL_eq k L _ fun x hx => h x (List.mem_cons_of_mem _ hx),e,dig_add,dig_occ (h n List.mem_cons_self)]
    exact congrArg k (Nat.add_assoc _ _ _)
theorem occ_le (n v : ℕ) : occ n v ≤ 3 := by
  unfold occ; cases Nat.beq (n/49) v <;> cases Nat.beq (7+n/7%7) v <;> cases Nat.beq (14+n%7) v <;> simp
theorem co_le : ∀ (L : List ℕ) (v : ℕ), co L v ≤ 3*L.length
  | [], v => le_rfl
  | n :: L, v => by
    change occ n v+co L v ≤ 3*(L.length+1)
    have := occ_le n v; have := co_le L v; omega
theorem allK_eq (K : ℕ) : ∀ L : List ℕ, allK K L = L.all (inK K)
  | [] => rfl
  | n :: L => by rw [allK,allK_eq K L]; rfl
theorem inK_lt {K : ℕ} {L : List ℕ} (h : L.all (inK K) = true) : ∀ n ∈ L, n < 343 := fun n hn => by
  have := List.all_eq_true.mp h n hn
  rw [inK,Bool.and_eq_true] at this; exact Nat.blt_eq.mp this.1
/-- The packed test implies the test with 21 counters. -/
theorem certC_imp {D : Dat} {S : St} {z : ℕ × ℕ × ℕ × List ℕ × List ℕ} (h : D.certC S z = true) : D.cert S z = true := by
  obtain ⟨m,x,y,P,N⟩ := z
  simp only [Dat.certC,Bool.and_eq_true,allK_eq] at h
  obtain ⟨hP,hN,m0,sm,h⟩ := h
  have sm : m+(P.length+N.length) < 1000 := Nat.blt_eq.mp sm
  have lP := inK_lt hP; have lN := inK_lt hN
  have bd : ∀ L v, co L v ≤ 3*L.length := co_le
  have cb : ∀ b : Bool, (bif b then m else 0) ≤ m := fun b => by cases b <;> simp
  cases c : Nat.blt x 21
  · rw [c,cond_false] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨hy,sg,nb,eq⟩ := h
    rw [pkL_eq _ _ _ lP,pkL_eq _ _ _ lN,Nat.beq_eq,zero_add] at eq
    have hy' : y < 343 := Nat.blt_eq.mp hy
    have e : dig (co P) = dig fun v => m*occ y v+co N v := by
      rw [eq,dig_add]; refine congrArg (·+dig (co N)) ?_
      change m*pkC y = _
      rw [← dig_occ hy']; exact dig_mul _ _
    have T := dig_inj (fun v => by clear eq e; have := bd P v; omega) (fun v => by
      clear eq e; have := bd N v; have := occ_le y v; have : m*occ y v ≤ m*3 := Nat.mul_le_mul_left m this; omega) e
    have g : D.newSol S m y P N = true := by
      simp only [Dat.newSol,Bool.and_eq_true]
      refine ⟨hP,hN,m0,hy,sg,nb,List.all_eq_true.mpr fun v hv => ?_⟩
      rw [Nat.beq_eq]; have := T v (List.mem_range.mp hv); clear eq e T; omega
    simp only [Dat.cert,c,cond_false]; exact g
  · rw [c,cond_true] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨hy,xy,ne,cl,eq⟩ := h
    have hx' : x < 21 := Nat.blt_eq.mp c
    have hy' : y < 21 := Nat.blt_eq.mp hy
    rw [pkL_eq _ _ _ lP,pkL_eq _ _ _ lN,Nat.beq_eq] at eq
    change m*2^(32*y)+_ = m*2^(32*x)+_ at eq
    rw [← dig_one m hy',← dig_one m hx',← dig_add,← dig_add] at eq
    have T := dig_inj (fun v => by clear eq; have := bd P v; have := cb (Nat.beq v y); omega)
      (fun v => by clear eq; have := bd N v; have := cb (Nat.beq v x); omega) eq
    have g : D.sameNum S m x y P N = true := by
      simp only [Dat.sameNum,Bool.and_eq_true]
      refine ⟨hP,hN,m0,c,hy,xy,ne,cl,List.all_eq_true.mpr fun v hv => ?_⟩
      rw [Nat.beq_eq]; have := T v (List.mem_range.mp hv); clear eq T; omega
    simp only [Dat.cert,c,cond_true]; exact g
theorem endsC_imp {D : Dat} {P : Pack} {G : List St} {Z : List (ℕ × ℕ × ℕ × List ℕ × List ℕ)} (k : ℕ) (S : St)
    (h : D.endsC P G Z k S = true) : D.endsK P G Z k S = true := by
  match k, h with
  | 0, h => exact h
  | 1, h => exact h
  | _+2, h => exact certC_imp h
theorem runC_eq {D : Dat} (R : D.Right) (F : ℕ → St → Bool) : ∀ (l : List ℕ) (s : List St), D.runC F l s = D.runK F l s
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | t :: l, ((A,B,C),K) :: s => by
    have ih := runC_eq R F l
    have o3 : t/5%3 < 3 := Nat.mod_lt _ (by norm_num)
    have s1 : ∀ A B C A' B' C' : ℕ, Dat.sel (t/5%3) A B C = Dat.sel (t/5%3) A B C := fun _ _ _ _ _ _ => rfl
    unfold Dat.runC Dat.runK
    simp only [frc_eq,ok_sel R o3,ih]
    rfl
/-- **An accepted certificate excludes its state.** -/
theorem runC_sound {D : Dat} (R : D.Right) {P : Pack} (W : P.Right D) {G : List St}
    {Z : List (ℕ × ℕ × ℕ × List ℕ × List ℕ)} (hG : ∀ g ∈ G, ExclK D g) {l : List ℕ} {S : St}
    (h : D.runC (D.endsC P G Z) l [S] = true) : ExclK D S :=
  runK_sound R (fun k S h => endsK_sound R W hG k S (endsC_imp k S h)) (runC_eq R _ l [S] ▸ h)
end MixSeven
namespace MixSeven
def s544_0 : St := ((0xe38010410008e1841040000001000040862043001020861041000820821840000820811800000820000,
    0x10638000008010410830608030410c1820000001000020860041000820861040000820821000001c60800,
    0x10400810410010400410408010410c10200020c0001020c23060040820821820020820800820061820000),
    0x1041000800041040000001000000000000000000800000000000000040000820000000000020000)
def z544_0 : List (ℕ × ℕ × ℕ × List ℕ × List ℕ) := [(1,21,275,[65,180,287],[96,161]),
    (1,21,144,[96,107,312],[65,306]),
    (1,21,96,[48,59,264],[17,258]),
    (1,21,48,[23,90,113,287],[65,119,281]),
    (1,21,330,[71,282,312],[65,270]),
    (1,21,324,[23,276,312],[17,270]),
    (1,21,47,[17,180,287],[161,276]),
    (1,21,138,[90,107,264],[65,258]),
    (1,21,132,[119,228,258],[203,270]),
    (1,21,113,[65,101,155],[59,149]),
    (1,21,107,[65,119,155],[71,161]),
    (1,21,101,[17,119,149],[23,161]),
    (1,21,119,[23,65,101,180,287],[17,96,149,275]),
    (1,15,14,[96,155,276],[59,180,287]),
    (1,21,329,[90,287,306],[96,258]),
    (1,21,186,[90,149,312],[65,300]),
    (1,21,180,[71,149,228,264],[65,197,270]),
    (1,21,149,[65,155,270,300],[71,258,312]),
    (1,21,59,[17,65,270,306],[23,264,312])]
set_option maxRecDepth 100000 in
theorem r544_0 : d544.runC (d544.endsC p544 [s544_S0] z544_0) [
    347,888,2238,2957,2703,2793,1788,2417,3047,1518,1608,1698,1983,2073,4218,723,1443,2163,4128,4,14,19,24,29,4142,4232,
    708,1427,4863,4953,9,34,39,44,49,54,59,64,69,1426,1442,1517,4938,4128,74,4142,79,84,89,94,99,104] [s544_0] = true := by
  decide +kernel
theorem x544_0 : ExclK d544 s544_0 :=
  runC_sound d544_right p544_right (exk1 x544_S0 exk0) r544_0

def s544_1 : St := ((0x30e1881061003041041040000001000040822043001020821041000820821040000820811000000820000,
    0x10430020c1001041003040803041041020000003000020860041000820861040800820821000000c20800,
    0x10400810410010400410400038410c1000000040000020c230c0000820823840020820801800061820000),
    0x1000001001000000001000000000000000000020000000000001040000800001000000820000)
def z544_1 : List (ℕ × ℕ × ℕ × List ℕ × List ℕ) := [(1,21,330,[65,90,155,155,203,270,276,300],[59,71,149,161,228,258,258]),
    (1,21,270,[59,71,161,228,258,282],[65,90,155,203,276]),
    (1,21,258,[48,59,264],[17,96]),
    (1,21,59,[17,71,149,203],[23,161,197]),
    (2,1,0,[65,65,138,168,276,300],[17,23,132,149,264,329]),
    (1,21,161,[90,149,264,336],[96,282,300]),
    (1,1,0,[48,65,65,138,168,276,300],[17,23,90,132,149,264,336]),
    (1,1,0,[65,96,107,168,276,300],[23,59,132,149,264,336])]
set_option maxRecDepth 100000 in
theorem r544_1 : d544.runC (d544.endsC p544 [] z544_1) [
    2957,2418,3047,888,3873,4053,4953,4,977,2327,14,977,2327,4232,19,24,29,4938,977,1786,1982,2072,2522,34,5052,4053,
    4233,39,977,1786,1982,2072,2522,44,791,887,977,1617,1786,1982,2522,49] [s544_1] = true := by
  decide +kernel
theorem x544_1 : ExclK d544 s544_1 :=
  runC_sound d544_right p544_right exk0 r544_1

def s544_2 : St := ((0x30e1881061003041041040000001000040822043001020821041000820820840000820811800000820000,
    0x10238020c1001041003040803041041020000003000020860041000820861040800820821000000c20800,
    0x10400810410010400410008038410c1020000040000020c230c0000820823840020820801800061820000),
    0x1000001001000000001000000000000000000020000000000000040000800000000000820000)
def z544_2 : List (ℕ × ℕ × ℕ × List ℕ × List ℕ) := [(1,21,287,[47,161,276],[17,180]),
    (1,21,288,[48,71,282],[23,90]),
    (1,21,306,[180,203,312],[161,228]),
    (1,21,59,[17,71,149,203],[23,161,197]),
    (1,1,0,[65,101,228,288,306],[47,107,197,276,312]),
    (1,21,96,[48,65,101,306],[17,107,300]),
    (1,21,306,[59,264,324],[65,276]),
    (1,21,330,[186,197,324],[149,228]),
    (1,21,324,[23,276,312],[17,270]),
    (1,21,312,[65,186,300],[90,149]),
    (1,21,282,[23,186,264,276],[17,180,270]),
    (1,21,65,[71,149,228,264],[180,197,270]),
    (1,1,0,[65,71,101,228,288],[23,95,113,197,276]),
    (1,21,96,[59,138,149,228,288],[107,186,197,276]),
    (1,21,96,[23,59,65,138,288],[17,71,107,282])]
set_option maxRecDepth 100000 in
theorem r544_2 : d544.runC (d544.endsC p544 [] z544_2) [
    2957,2793,2703,4053,978,4233,4683,4863,4953,2418,3047,888,4593,708,14,722,4323,4,19,24,29,888,4593,708,1527,1617,
    4332,34,722,1527,1617,39,44,716,10,49,54,59,64,69,977,1427,1517,1697,4322,74,892,1612,2077,4237,4327,79,892,982,
    1612,2077,4237,4327,84] [s544_2] = true := by
  decide +kernel
theorem x544_2 : ExclK d544 s544_2 :=
  runC_sound d544_right p544_right exk0 r544_2

def s544_3 : St := ((0x30e1881061003041041040000001008040862043005020861041000820825040000420813000000c20000,
    0x10430020c1001041003040803041041020000003000320470041000820861040800820821000001c60806,
    0x10400810410010400410400038410c1000000040001020c230c0244820823840020820011800061824480),
    0x1000001001000000001000000000000000000000000000000001040000000000000000020000)
def z544_3 : List (ℕ × ℕ × ℕ × List ℕ × List ℕ) := [(2,1,0,[48,59,65,65,101,101,161,319],[17,17,17,70,107,144,149,300]),
    (1,1,0,[65,96,186,210,276,300],[17,90,149,228,264,336]),
    (1,21,71,[90,155,270],[186,258]),
    (1,21,71,[65,270,330],[282,312]),
    (1,21,336,[161,288,306],[155,264]),
    (1,21,288,[96,155,276],[59,180]),
    (1,21,258,[48,59,264],[17,96]),
    (1,21,155,[48,59,149,264,330],[17,96,282,300]),
    (1,21,59,[90,149,276,306],[180,282,300]),
    (1,21,312,[161,228,306],[180,203]),
    (1,21,71,[65,90,149,203,270,276,330],[59,161,228,282,282,300]),
    (1,1,0,[17,96,96,132,203,270,300],[48,48,70,101,228,264,306]),
    (1,1,0,[65,96,132,203,270],[48,70,107,228,264]),
    (1,21,71,[17,90,96,113,149,270],[48,65,101,186,264])]
set_option maxRecDepth 100000 in
theorem r544_3 : d544.runC (d544.endsC p544 [] z544_3) [
    722,4788,786,887,977,1052,1517,1607,2162,2237,2417,14,4057,3153,982,2242,2797,4237,5047,19,3047,2418,4233,4593,4953,
    2703,4683,2238,888,2328,3873,4323,5043,2793,24,982,29,34,39,44,49,54,982,29,59,892,982,2242,64,1052,1517,1982,69,
    977,1052,1607,1982,74,977,1052,1607,1982,74,786,982,1522,1702,2242,2797,79] [s544_3] = true := by
  decide +kernel
theorem x544_3 : ExclK d544 s544_3 :=
  runC_sound d544_right p544_right exk0 r544_3

def s544_4 : St := ((0x30c30010410030c0041040000001000000862043000020861041000820821840000c20811800000c20000,
    0x10638020c1001041083040003041081000000001000020c30041000820821040000820821000001c60800,
    0x10400810410010400410408010410c1020002080001020c230c0040820823040020820811000020820400),
    0x1041000000041040000001000000000000000020800000000000000040000020000000000020000)
def z544_4 : List (ℕ × ℕ × ℕ × List ℕ × List ℕ) := [(1,21,138,[90,107,264],[65,258]),
    (1,21,132,[107,180,300],[149,306]),
    (1,21,119,[23,101,161],[17,149]),
    (1,21,113,[107,161,197],[149,203]),
    (1,21,107,[23,144,258],[48,270]),
    (1,21,101,[17,144,300],[48,312]),
    (1,21,144,[113,186,336],[161,330]),
    (1,21,288,[47,113,283],[17,138]),
    (1,21,144,[48,107,270],[23,258]),
    (1,21,186,[90,149,312],[65,300]),
    (1,21,149,[65,155,270,300],[71,258,312]),
    (1,21,59,[17,65,270,306],[23,264,312]),
    (1,1,0,[59,59,113,161,270,300],[17,70,101,155,258,312]),
    (1,21,197,[155,203,264,300],[161,258,306]),
    (1,21,180,[161,228,306],[203,312])]
set_option maxRecDepth 100000 in
theorem r544_4 : d544.runC (d544.endsC p544 [s544_S1] z544_4) [
    3047,2703,2958,1068,347,888,2238,2793,2163,706,722,1518,1608,1698,1788,1983,2073,4,14,19,24,29,34,39,1517,1607,1697,
    1787,1982,2072,4953,5042,44,4231,4247,4877,4967,708,1427,4323,5042,9,49,722,54,59,64,69,786,887,1052,1517,1697,74,
    79,84] [s544_4] = true := by
  decide +kernel
theorem x544_4 : ExclK d544 s544_4 :=
  runC_sound d544_right p544_right (exk1 x544_S1 exk0) r544_4

def s544_5 : St := ((0x30e1881061003041041040000001008040862043005060861041000820825840000c20813800000c20000,
    0x10638020c1001041003040803041041020000003000320c70041000821861040800820821000001c60806,
    0x10400810410010400410408038410c1020000040001020c230c0244820823840021820811800061824480),
    0x1000001001000000001000000000000000000000000000000000040000000000000000020000)
def z544_5 : List (ℕ × ℕ × ℕ × List ℕ × List ℕ) := [(1,1,0,[23,59,90,144,162],[17,48,71,107,186]),
    (1,21,149,[59,180,282,300],[90,276,306]),
    (1,21,149,[155,282,300],[258,330]),
    (1,21,306,[96,258,330],[90,288]),
    (1,1,0,[65,90,150,288,306],[17,96,155,282,300]),
    (1,21,288,[48,71,282],[23,90]),
    (1,1,0,[65,71,150,258,306],[23,59,155,264,300]),
    (1,21,258,[48,59,264],[17,96]),
    (1,21,59,[17,71,107],[23,113]),
    (1,21,96,[23,59,65,138,288],[17,71,107,282]),
    (1,21,71,[59,65,113,138,270,300],[90,101,107,264,312])]
set_option maxRecDepth 100000 in
theorem r544_5 : d544.runC (d544.endsC p544 [s544_1,s544_2,s544_3] z544_5) [
    2433,341,347,716,722,897,1077,1436,1617,2172,2802,14,1068,347,1443,722,2238,9,888,3873,4053,4233,4323,4953,4593,
    2703,19,2332,24,29,977,2252,2327,4592,34,39,977,2252,2327,4592,44,977,2252,2327,4592,44,49,1612,1702,54,2238,9,892,
    982,1612,2077,4237,4327,59,1443,9,892,982,1522,1612,1702,2077,4687,4057,64] [s544_5] = true := by
  decide +kernel
theorem x544_5 : ExclK d544 s544_5 :=
  runC_sound d544_right p544_right (exk1 x544_1 (exk1 x544_2 (exk1 x544_3 exk0))) r544_5

def s544_6 : St := ((0x30e38810610038e1841040000001008040862043005060861041001860825840000c30813800000c20000,
    0x10638020c18010410830608030410c1820000003000321c70041000861c61040800820821000001c60806,
    0x10400810410010400410408038410c10200020c0001020c230e0244860823860021860c11820061824480),
    0x1000000001000000001000000000000000000000000000000000040000000000000000020000)
def z544_6 : List (ℕ × ℕ × ℕ × List ℕ × List ℕ) := [(1,1,0,[90,101,114,180],[17,132,138,149]),
    (1,1,0,[17,90,90,96,96,101,107,155],[48,48,59,59,64,138,138,149]),
    (1,1,0,[90,96,101,107,120,228],[23,59,132,138,144,197]),
    (1,1,0,[59,59,113,161,270,300],[17,70,101,155,258,312]),
    (1,21,275,[65,132,155,270,270,336],[71,144,168,258,312])]
set_option maxRecDepth 100000 in
theorem r544_6 : d544.runC (d544.endsC p544 [s544_0,s544_5,s544_4] z544_6) [
    1713,1517,1982,2072,2237,2702,14,963,711,722,892,1447,1522,1612,2077,2242,2332,19,1803,347,781,887,1426,1442,1517,
    1607,1982,2072,2162,2237,2957,24,4308,977,3872,4052,4592,4682,2433,1786,0,2327,1068,9,786,887,1052,1517,1697,2417,
    29,4126,4216,4143,9,977,3872,4052,4592,4682,4846,4936,2433,1786,0,2327,2418,9,1051,1067,1786,1982,2162,2522,5052,34] [s544_6] = true := by
  decide +kernel
theorem x544_6 : ExclK d544 s544_6 :=
  runC_sound d544_right p544_right (exk1 x544_0 (exk1 x544_5 (exk1 x544_4 exk0))) r544_6

def s544_7 : St := ((0x30e38810610038e184104000000100a040862043005060863061001871c35840000c30813800000c20000,
    0x10e38020c18010418830608030410c1820000003000321cf0041000861c71040801820c21000001c70806,
    0x10400810410010400430408038410c18200020c0001060c230e0244870823860021870c118200e1834480),
    0x1000000001000000001000000000000000000000000000000000040000000000000000020000)
def z544_7 : List (ℕ × ℕ × ℕ × List ℕ × List ℕ) := [(1,1,0,[59,132,145,149],[48,101,107,180]),
    (1,1,0,[65,65,138,144,197,276],[17,96,100,113,228,282]),
    (1,1,0,[71,90,101,107,228],[23,59,132,137,197]),
    (1,1,0,[71,108,161],[17,119,155]),
    (1,1,0,[17,90,96,132,144,203],[48,48,59,112,138,228]),
    (1,1,0,[48,59,65,71,138],[17,23,90,96,106])]
set_option maxRecDepth 100000 in
theorem r544_7 : d544.runC (d544.endsC p544 [s544_6] z544_7) [
    3258,4306,10,2178,722,781,887,1517,1607,1982,2237,2702,14,1503,966,977,1426,1442,1591,1697,2072,2162,2957,4126,4142,
    4216,4232,19,2058,336,347,781,887,1051,1067,1517,1607,1982,2237,2957,24,1623,1051,1067,1787,2327,2417,29,1683,711,
    722,781,887,1426,1442,1982,2072,2162,3047,34,1593,336,347,711,722,781,887,966,977,1051,1067,1426,1442,2072,39,9] [s544_7] = true := by
  decide +kernel
theorem x544_7 : ExclK d544 s544_7 :=
  runC_sound d544_right p544_right (exk1 x544_6 exk0) r544_7

def s544_8 : St := ((0x30e38810e0c078e184104080000100a0408e20c3005061863061801871c35840000c30c13c00000c20000,
    0x10e3d020c18010c18830608030610c1820000003000321cf0041000861c73040801870c20820403c70806,
    0x20600810410018400c3840803c410c18204021c0081060c230e0245870c23860021870c118200e1834480),
    0x1000000001000000000000000000000000000000000040000000000000000020000)
def z544_8 : List (ℕ × ℕ × ℕ × List ℕ × List ℕ) := [(1,21,300,[48,197,276,312],[17,228,288]),
    (2,1,0,[59,65,119,150,264,312],[17,17,107,161,270,299]),
    (1,21,258,[90,107,264],[65,138]),
    (1,21,198,[65,119,150,228,264,330],[71,138,161,276,312]),
    (1,21,312,[17,270,324],[23,276]),
    (1,1,0,[65,96,101,161,270],[17,70,144,149,264]),
    (1,21,48,[17,90,288,324],[65,276,330])]
set_option maxRecDepth 100000 in
theorem r544_8 : d544.runC (d544.endsC p544 [] z544_8) [
    4353,791,0,4308,1621,1711,2808,786,1517,1981,0,1501,1516,1591,1606,1696,0,4136,873,341,971,2082,4151,0,2808,4151,
    4241,4247,4331,10,1501,2433,4151,4241,4247,4331,10,4052,4142,4322,4862,4952,963,341,10,977,723,2343,781,887,1516,0,
    1068,347,4683,2238,2957,14,781,887,1516,1607,1787,2072,2252,2417,2973,3873,4492,19,24,29,34,1052,1426,1442,1517,
    2162,2237,2417,39,44] [s544_8] = true := by
  decide +kernel
theorem x544_8 : ExclK d544 s544_8 :=
  runC_sound d544_right p544_right exk0 r544_8

def s544_9 : St := ((0x30e3c810610078e184104000000100a0408e20c3005061863061801871c35840000c30c13c00000c20000,
    0x10e3d020c18010c18830608030610c1820400003000321cf0041000861c71040801870c21000003c70806,
    0x10400810410010400c38408038410c18204021c0081060c230e0245870c23860021870c11c200e1834480),
    0x1000000001000000001000000000000000000000000000000000040000000000000000020000)
def z544_9 : List (ℕ × ℕ × ℕ × List ℕ × List ℕ) := [(1,1,0,[90,90,138,155,155,155,155,228,228,264,276,282,300,300],[17,58,132,180,180,186,186,197,197,258,258,258,330,330]),
    (2,1,0,[59,59,59,113,132,149,186,288],[17,46,90,101,107,155,155,276]),
    (1,1,0,[96,101,113,228],[17,131,144,197]),
    (1,1,0,[17,90,107,149,187,258,288,288],[48,48,101,155,155,264,282,282]),
    (1,1,0,[90,96,132,156,264],[48,65,138,180,258])]
set_option maxRecDepth 100000 in
theorem r544_9 : d544.runC (d544.endsC p544 [s544_7] z544_9) [
    2991,4353,786,1522,1981,5,4833,786,1522,1981,5,873,966,1596,1987,2077,2332,2707,2797,2962,3877,4136,4147,4221,4237,
    4941,4957,14,693,892,1522,1607,1697,1966,1982,2237,2327,2792,4126,4142,4306,4322,19,1968,781,1447,1522,1697,2056,
    2162,2237,2957,24,2808,711,722,786,1522,1612,2242,2332,3877,4136,4147,4221,4237,4327,29,2343,711,722,1987,2077,2707,
    3052,3877,982,1447,34,9] [s544_9] = true := by
  decide +kernel
theorem x544_9 : ExclK d544 s544_9 :=
  runC_sound d544_right p544_right (exk1 x544_7 exk0) r544_9

def s544_10 : St := ((0x30e18810e180386104104000000101a2408e204300d160863061801870c35840000c30c13800000c10489,
    0x10e38020c1801041803060803061041020000003018321cf004100c071c73040800c30c23020003e70807,
    0x30400810410018400438408038410c182000004068d020c1b0c0244870c33860021870c118200e1834483),
    0x1001000000001000000000000000000000000000000000040000000000000000000000)
def z544_10 : List (ℕ × ℕ × ℕ × List ℕ × List ℕ) := [(1,1,0,[96,203,276,312],[10,228,264,336]),
    (1,1,0,[90,107,276],[10,132,282]),
    (1,1,0,[96,155,276],[10,180,288]),
    (1,21,289,[48,107,276],[10,132]),
    (1,21,17,[48,132,186,197,264,276,306],[138,180,228,258,288,300])]
set_option maxRecDepth 100000 in
theorem r544_10 : d544.runC (d544.endsC p544 [] z544_10) [
    56,5066,1713,152,781,0,1803,152,781,0,2178,246,876,886,1516,0,2433,3051,5,348,152,966,1686,1593,876,5,5043,4216,
    1443,2418,3047,4683,14,876,1612,1987,4237,19,2337,2712,4332,24,876,1612,1987,4237,19,711,722,782,1501,1607,1982,
    4336,29,727,1987,2077,2707,2797,2962,3877,4221,4237,4327,4496,4507,4581,4597,34] [s544_10] = true := by
  decide +kernel
theorem x544_10 : ExclK d544 s544_10 :=
  runC_sound d544_right p544_right exk0 r544_10

def s544_11 : St := ((0x10410830e18010411c2860000001002040862043001020861041000820821840000c30811800000c20000,
    0x1063800041001041001040003041041000004083000020cf2081800820c63060800820821020001c60800,
    0x31c00810410038a00410408038610c1020000040001020c21040040820821040020820c110000e1820400),
    0x40000000000001000000000001000000000000000000000000000000800040000000000000000020000)
def z544_11 : List (ℕ × ℕ × ℕ × List ℕ × List ℕ) := [(1,21,264,[138,288,312],[144,330]),
    (1,21,307,[107,265,330],[113,282]),
    (1,21,265,[90,113,271],[71,138]),
    (1,21,119,[71,138,336],[96,330]),
    (1,21,314,[90,113,271,336],[70,138,288]),
    (1,21,161,[65,180,336],[96,324]),
    (1,21,144,[101,228,288],[197,276]),
    (1,21,138,[101,180,282],[149,276]),
    (1,21,96,[59,180,288],[155,276]),
    (1,21,132,[90,113,324],[65,330]),
    (1,21,113,[65,101,155],[59,149]),
    (1,21,101,[107,149,276,330],[155,282,324]),
    (1,21,257,[59,138,155,282,300],[90,107,150,330]),
    (1,21,48,[17,90,288,324],[65,276,330])]
set_option maxRecDepth 100000 in
theorem r544_11 : d544.runC (d544.endsC p544 [] z544_11) [
    2327,3856,3946,4232,4322,4486,4862,5042,963,1051,0,977,723,2238,2957,1518,887,1698,1983,2702,1443,2073,2163,2418,
    4683,14,4051,4067,1068,1788,3978,4608,4,19,24,29,1052,34,39,44,49,54,59,64,69,781,887,1516,2072,2252,4507,74,79] [s544_11] = true := by
  decide +kernel
theorem x544_11 : ExclK d544 s544_11 :=
  runC_sound d544_right p544_right exk0 r544_11

def s544_12 : St := ((0x10430830e1c038c11c28608000010020408620c3001060863041001830821840000c30811800000c20000,
    0x10e38020418010c10810400030410c1000004083000021cf2081800821c73060800820821820401c60800,
    0x31e00810410038a00c3040803c610c10200020c0001020c210c0040820821040021860c110200e1830400),
    0x40000000000000000000000001000000000000000000000000000000800040000000000000000020000)
def z544_12 : List (ℕ × ℕ × ℕ × List ℕ × List ℕ) := [(1,21,263,[113,228,251],[132,197]),
    (1,21,161,[65,138,155,336],[96,107,330]),
    (1,21,144,[101,228,288],[197,276]),
    (1,21,138,[90,101,257],[59,251]),
    (1,21,132,[48,113,276],[17,288]),
    (1,21,113,[65,101,155],[59,149]),
    (1,21,101,[107,276,299],[257,324]),
    (1,21,65,[17,90,288,324],[48,276,330]),
    (1,21,96,[90,288,299],[251,330])]
set_option maxRecDepth 100000 in
theorem r544_12 : d544.runC (d544.endsC p544 [s544_11] z544_12) [
    1803,2816,3766,0,2808,3951,4143,3776,3861,4061,10,3861,3876,3981,5,4471,4143,2178,3766,0,1683,3766,0,2433,3776,3856,
    3946,4061,10,4308,3766,0,4338,3766,0,3768,2327,3857,4322,4487,4862,5042,1443,722,978,1518,887,2237,2957,1698,1983,
    2073,2163,2418,3948,336,4,14,19,24,29,34,39,44,49,54,9,3766,0] [s544_12] = true := by
  decide +kernel
theorem x544_12 : ExclK d544 s544_12 :=
  runC_sound d544_right p544_right (exk1 x544_11 exk0) r544_12

def s544_13 : St := ((0x10430830e1c038c11c286080000100a0408e20c3005061863061001871c35840000c30c13800000c20000,
    0x10e38020418010c18810400030410c1000004083000321cf2081800861c73060801870c21820403c70806,
    0x31e00810410038a00c3040803c610c18200020c0081060c210c0245870c21040021870c110200e1834480),
    0x40000000000000000000000001000000000000000000000000000000000040000000000000000020000)
def z544_13 : List (ℕ × ℕ × ℕ × List ℕ × List ℕ) := [(1,21,107,[23,59,113],[17,71])]
set_option maxRecDepth 100000 in
theorem r544_13 : d544.runC (d544.endsC p544 [s544_12] z544_13) [
    2988,2441,2816,3766,0,1608,2058,3766,0,9,2808,3861,3876,3981,5,2178,881,1501,1516,1621,0,963,3861,3876,3981,5,2058,
    781,887,1501,1516,0,1683,1591,0,4473,781,887,1501,1516,0,4083,781,887,1501,1516,0,3768,1051,1501,1591,4701,781,2238,
    331,347,887,977,1067,1697,14,3951,4581,4686,5,1051,1501,1591,781,4143,1788,331,347,887,977,1067,1697,14,1696,2966,
    10,887,1516,0] [s544_13] = true := by
  decide +kernel
theorem x544_13 : ExclK d544 s544_13 :=
  runC_sound d544_right p544_right (exk1 x544_12 exk0) r544_13

def s544_14 : St := ((0x30a38830e1c038e19c28608000010080408620c3005061863061001871435840000c30c13800000c20000,
    0x10e38020c18010c18830208030410c1820004083000321c72081800861c73060801850c21820401c70806,
    0x31e00810410038a00c3040803c610c18200020c0001060c230e0245850c22860021870c11820061834480),
    0x1000000000000000000000000000000000040000000000000000020000)
def z544_14 : List (ℕ × ℕ × ℕ × List ℕ × List ℕ) := []
set_option maxRecDepth 100000 in
theorem r544_14 : d544.runC (d544.endsC p544 [] z544_14) [
    963,3861,3876,3981,5,2178,1591,1711,1787,1981,0,2808,3861,3876,3981,5,2058,781,887,1501,1516,0,1683,1591,0,4473,781,
    887,1501,1516,0,4083,781,887,1501,1516,0,3768,1501,781,4878,887,1516,0,887,1516,0,1501,781,4878,887,1516,0,887,1516,
    0] [s544_14] = true := by
  decide +kernel
theorem x544_14 : ExclK d544 s544_14 :=
  runC_sound d544_right p544_right exk0 r544_14

def s544_15 : St := ((0x30a38830e1c038e19c286080000100a0408e20c3005061863061801871c35840000c30c13c00000e20000,
    0x10e3c020c18010c18830208030610c1820004083000321cfa081800861c73060801870c21820403c70806,
    0x31e00810410038a00c3840803c610c18204020c0081060c230e0245870c22860021870c118200e1834488),
    0x1000000000000000000000000000000000040000000000000000020000)
def z544_15 : List (ℕ × ℕ × ℕ × List ℕ × List ℕ) := []
set_option maxRecDepth 100000 in
theorem r544_15 : d544.runC (d544.endsC p544 [s544_14] z544_15) [
    693,4311,4856,4887,781,1516,0,318,3951,4056,4346,4856,4871,10,2988,3772,3951,4476,4492,4581,4686,5,3258,4317,2346,
    2716,0,1968,1501,1608,3766,0,781,871,887,1516,0,1608,2058,3766,0,4473,1981,2071,0,2073,3768,4126,4141,0,4126,4141,0,
    1803,1981,0,1683,1981,0,963,3861,3876,3981,5,2433,4346,4856,4871,10,4083,1981,0,3768,4878,1981,0,1981,0,4878,1981,0,
    1981,0,9] [s544_15] = true := by
  decide +kernel
theorem x544_15 : ExclK d544 s544_15 :=
  runC_sound d544_right p544_right (exk1 x544_14 exk0) r544_15

def s544_16 : St := ((0x30e38830e1c038e11c286080000101a2408e20c300d161863061801871c35840000c30c13c00000e10489,
    0x10e3c020c18010c18830608030610c1020004083018321cfa08180c071c73060801c70c23820403e70807,
    0x31e00810410038a00c3840803c610c18204020c068d060c1b0c0245870c33860021870c118200e183448b),
    0x1000000000000000000000000000000000040000000000000000000000)
def z544_16 : List (ℕ × ℕ × ℕ × List ℕ × List ℕ) := [(1,1,0,[90,107,276],[10,132,282])]
set_option maxRecDepth 100000 in
theorem r544_16 : d544.runC (d544.endsC p544 [] z544_16) [
    348,963,3861,3876,3981,5,693,46,152,781,1516,0,1968,46,152,781,1516,0,2988,152,2441,2716,0,4143,56,152,4968,782,
    1981,0,2178,3776,3856,3946,4061,10,2808,3776,3861,3876,5,2343,3861,3876,3981,5,3768,782,1501,1607,1982,4216,4232,14,
    782,1501,1607,1982,4216,4232,14,3768,46,152,782,1981,0,46,152,782,1981,0,3951,4143,4346,5043,3776,3861,4061,10,3861,
    3876,3981,5,3861,3876,3981,5] [s544_16] = true := by
  decide +kernel
theorem x544_16 : ExclK d544 s544_16 :=
  runC_sound d544_right p544_right exk0 r544_16

def s544_17 : St := ((0x30e3c810e1c078e184104080000101a2408e20c300d161863061801871c35840000c30c13c00000e30489,
    0x10e3d020c18010c18830608030610c1820400003018321cf804100c871c73040801c70c23820403e70807,
    0x30600810410018400c3840803c410c18204021c068d060c3b0e0245870c33860021870c11c200e183448b),
    0x1000000001000000000000000000000000000000000040000000000000000000000)
def z544_17 : List (ℕ × ℕ × ℕ × List ℕ × List ℕ) := [(1,1,0,[52,90,119,155,264],[10,71,138,161,251]),
    (2,1,0,[71,90,107,325],[10,23,132,330]),
    (1,21,282,[48,71,107,149,264,330],[23,96,113,155,300]),
    (1,1,0,[90,107,325],[10,132,331])]
set_option maxRecDepth 100000 in
theorem r544_17 : d544.runC (d544.endsC p544 [s544_9,s544_8,s544_10] z544_17) [
    321,258,4503,9,4833,791,0,9,4136,4833,246,876,886,1516,1612,1981,0,4353,246,876,886,1516,1612,1981,0,3768,2346,2811,
    4476,1801,1068,46,152,782,1501,1787,2072,2327,2417,14,4492,4581,5,696,1626,2346,2811,4476,4143,9,51,246,336,347,711,
    722,876,886,1056,1067,1431,1442,1501,1516,1607,1697,1982,2242,2327,4502,152,4953,4233,4871,4877,19,24,4877,4967,29] [s544_17] = true := by
  decide +kernel
theorem x544_17 : ExclK d544 s544_17 :=
  runC_sound d544_right p544_right (exk1 x544_9 (exk1 x544_8 (exk1 x544_10 exk0))) r544_17

def s544_18 : St := ((0xe38030618008618c306080c08600a0408f20c3005021873061001871c25840000c30813800000e20000,
    0x12e78000008010c38030608070c00c1820000081000321cfa0c1000860c71060801860c21820003c60c16,
    0x10e40810410038ea0c30408018460c1820002040081060c23060245860821820020c70c108200f1834488),
    0x800000000000000000000000000000000000000000000000040000000000000000020000)
def z544_18 : List (ℕ × ℕ × ℕ × List ℕ × List ℕ) := [(1,21,324,[65,181,329],[90,161]),
    (1,21,281,[113,186,287],[144,161]),
    (1,21,276,[17,181,287],[48,161]),
    (1,21,186,[17,90,144,149],[48,65,101]),
    (1,21,144,[96,113,270],[71,264]),
    (1,21,138,[90,107,264],[65,258]),
    (1,21,96,[48,59,264],[17,258])]
set_option maxRecDepth 100000 in
theorem r544_18 : d544.runC (d544.endsC p544 [] z544_18) [
    2943,3772,3861,5,708,3772,3861,5,722,1803,2421,3051,5,1068,2238,1428,3772,3861,5,3453,3772,3861,5,3633,3772,3861,5,
    4578,3772,3861,5,3768,3967,4491,5,892,982,1522,1612,1702,3052,3877,3967,4057,4491,2422,1443,2073,2163,2793,2701,
    2717,4143,4218,4937,4863,4,14,19,24,29,34,39,44,3772,3861,5,3772,3861,5] [s544_18] = true := by
  decide +kernel
theorem x544_18 : ExclK d544 s544_18 :=
  runC_sound d544_right p544_right exk0 r544_18

def s544_19 : St := ((0x30e20830618030e00c306080c08600a0408720c3005060863041000820825840000c20813800000c20000,
    0x12e78020c10010c30830608070c0080000000083000320cf20c1000821861060800820821820001c60816,
    0x10e40810410038ea0c30408038460c1020002080001020c220c02448208230600218208118000f1824480),
    0x2000000000000000000000000000000000000000000000000000000000040000000000000000020000)
def z544_19 : List (ℕ × ℕ × ℕ × List ℕ × List ℕ) := [(1,21,282,[65,186,258,325],[59,181,312]),
    (1,21,186,[90,149,312],[65,300]),
    (1,21,144,[48,101,312],[17,300]),
    (1,21,138,[90,107,264],[65,258]),
    (1,21,96,[48,59,264],[17,258])]
set_option maxRecDepth 100000 in
theorem r544_19 : d544.runC (d544.endsC p544 [] z544_19) [
    2433,3776,3861,3877,3966,5,4698,3876,5,3858,4581,5,3633,4062,4492,4581,5,4938,3776,3877,3966,5,3978,4686,5,4503,
    4068,4686,5,711,722,892,982,1522,1612,2242,3052,3877,3967,4687,2422,1443,2073,2163,2793,2701,2717,4233,4322,4,14,19,
    24,29,34,4053,1068,2238,3768,4492,4581,5,4492,4581,5,3771,5,3771,5,1981,2071,0] [s544_19] = true := by
  decide +kernel
theorem x544_19 : ExclK d544 s544_19 :=
  runC_sound d544_right p544_right exk0 r544_19

def s544_20 : St := ((0x30618830610030c104304000c0860000008220c3000020823041000820821840000820811000000820000,
    0x12c78020c10010c30810408070c00410200000030000208220c1000820821040800820821000000c20800,
    0x10c408104100304a0c30400038460c10200000c0000020c210c0000820823840020820801800020820000),
    0x1000000000000000000000000020000000020020000000000000040000800001000000820000)
def z544_20 : List (ℕ × ℕ × ℕ × List ℕ × List ℕ) := [(1,21,330,[161,197,282,306],[149,203,264]),
    (1,21,288,[48,71,282],[23,90]),
    (1,1,0,[59,65,181,330],[17,90,155,324]),
    (1,21,186,[17,90,149,270,306],[23,59,264,300]),
    (1,21,228,[48,197,270,324],[23,288,300]),
    (1,21,319,[71,235,300],[90,197]),
    (1,21,180,[96,161,324],[65,336]),
    (1,21,138,[132,282,306],[258,324]),
    (1,21,132,[48,119,324],[23,336]),
    (1,21,96,[48,59,264],[17,258]),
    (1,21,203,[23,59,161,197],[17,71,149]),
    (1,21,59,[17,71,107],[23,113])]
set_option maxRecDepth 100000 in
theorem r544_20 : d544.runC (d544.endsC p544 [s544_S2] z544_20) [
    888,3048,3963,4053,4593,2793,2181,2701,4233,4323,4953,4,14,19,977,2327,2717,4862,4952,24,29,4332,4872,34,987,1527,
    1617,1707,1797,2337,3882,4332,4602,4872,4962,5052,4242,4152,1443,1983,2073,2703,2791,2897,3527,4788,9,39,44,49,54,
    59,4062,4332,4872,34,64,1612,1702,69] [s544_20] = true := by
  decide +kernel
theorem x544_20 : ExclK d544 s544_20 :=
  runC_sound d544_right p544_right (exk1 x544_S2 exk0) r544_20

def s544_21 : St := ((0x30618830608030c104386080c08600a0408f20c3005020863041000820825840000c20813800000c20000,
    0x12e78020c10010c30810408070c0041020000003000320cf20c1800820861060800820820820003c60816,
    0xe408104100386a0c30408038660c10200000c0081020c210c02448208238400208208118000f1824480),
    0x40000000000000000020000)
def z544_21 : List (ℕ × ℕ × ℕ × List ℕ × List ℕ) := [(1,21,306,[59,264,324],[65,276]),
    (1,21,251,[90,197,270],[71,235]),
    (1,21,145,[119,193,264],[161,270]),
    (1,21,312,[17,270,324],[23,276]),
    (1,21,270,[71,235,251],[90,197]),
    (1,21,180,[96,155,276],[59,288]),
    (1,21,138,[90,101,257],[59,251]),
    (1,21,96,[90,288,299],[251,330]),
    (1,21,193,[155,235,336],[203,330]),
    (1,21,132,[48,119,324],[23,336])]
set_option maxRecDepth 100000 in
theorem r544_21 : d544.runC (d544.endsC p544 [s544_S3] z544_21) [
    341,347,716,722,897,987,1077,1617,1707,1797,2337,2427,2967,3057,4332,4872,4962,5052,2247,4242,1527,4152,1983,2793,
    2701,0,3537,2898,3963,4062,2178,2701,3768,4593,4,14,19,24,3867,4497,3777,1443,2073,2703,4053,4683,9,29,34,39,44,49,
    54,59] [s544_21] = true := by
  decide +kernel
theorem x544_21 : ExclK d544 s544_21 :=
  runC_sound d544_right p544_right (exk1 x544_S3 exk0) r544_21

def s544_22 : St := ((0x30618830e18030c104386080c08600a0408f20c3005021863041000831825840000c30813800000c20000,
    0x12e78020c10010c30810408070c0041020000003000320cf20c1800820c73060801860821820003c60816,
    0x30e408104100386a0c30408038660c10200000c0081060c210c0245820823840020820c118000f1834480),
    0x40000000000000000020000)
def z544_22 : List (ℕ × ℕ × ℕ × List ℕ × List ℕ) := [(1,1,0,[23,59,90,264,288],[17,47,71,258,282]),
    (1,4,3,[23,59,235,264,300],[17,90,149,270,306]),
    (1,21,161,[17,71,107,149,264,336],[23,65,101,288,306]),
    (1,21,149,[23,59,155,264,300],[17,71,258,306]),
    (1,21,71,[59,113,270,300],[101,258,312])]
set_option maxRecDepth 100000 in
theorem r544_22 : d544.runC (d544.endsC p544 [s544_20,s544_21] z544_22) [
    4611,1623,3772,3861,5,1683,3772,3861,5,963,341,10,2343,2966,10,4503,3866,3951,1068,347,2238,2418,708,892,3877,3967,
    4147,4237,4327,14,722,2958,9,897,2791,3537,3972,4062,4602,19,987,1527,1617,3972,4332,4602,4856,4946,5052,24,892,
    2332,3877,3967,4581,4597,29,892,1522,1702,3877,4687,4057,34,9] [s544_22] = true := by
  decide +kernel
theorem x544_22 : ExclK d544 s544_22 :=
  runC_sound d544_right p544_right (exk1 x544_20 (exk1 x544_21 exk0)) r544_22

def s544_23 : St := ((0x30e18830e18030e10c386080c08600a0408f20c3005061873061001871c25840000c30813800000e20000,
    0x12e78020c10010c38830608070c0041020000083000321cfa0c1800861c73060801860c21820003c60c16,
    0x30e40810410038ea0c30408038660c18200000c0081060c230c0245860823860021c70c118000f1834488),
    0x40000000000000000020000)
def z544_23 : List (ℕ × ℕ × ℕ × List ℕ × List ℕ) := [(1,21,258,[48,107,271],[23,145]),
    (1,21,145,[119,149,235,288,313],[161,197,282,319]),
    (1,21,313,[48,65,271,330],[23,90,288]),
    (1,21,132,[90,113,324],[65,330])]
set_option maxRecDepth 100000 in
theorem r544_23 : d544.runC (d544.endsC p544 [s544_22] z544_23) [
    326,1811,2441,2058,716,1436,10,1713,2336,10,2223,341,10,4218,4856,10,4968,3776,3946,4062,4146,5,1593,341,10,4068,
    341,347,716,722,791,987,1061,1707,1797,2427,2967,4332,4872,4962,1617,2247,4242,1983,4698,4797,2793,2701,0,3537,2178,
    2701,3873,4,14,19,24,29,9] [s544_23] = true := by
  decide +kernel
theorem x544_23 : ExclK d544 s544_23 :=
  runC_sound d544_right p544_right (exk1 x544_22 exk0) r544_23

def s544_24 : St := ((0x30e38830e18030e18c386080c08600a0408f20c3005061873061001871c25840000c30813c00000e20000,
    0x12e7c020c10010c38830608070c00c1820000083000321cfa0c1800861c73060801860c21820003c60c16,
    0x30e40810410038ea0c30408038660c18204020c0081060c230e0245860823860021c70c118000f1834488),
    0x40000000000000000020000)
def z544_24 : List (ℕ × ℕ × ℕ × List ℕ × List ℕ) := []
set_option maxRecDepth 100000 in
theorem r544_24 : d544.runC (d544.endsC p544 [s544_19,s544_23] z544_24) [
    4136,693,341,1707,3776,3856,3877,3966,5,4878,3951,4611,2058,1516,0,318,3776,5,2988,3776,5,1803,4331,10,2223,1981,
    2071,0,1623,3772,3861,5,1683,3772,3861,5,1593,336,3776,5,963,3772,3861,5,2343,3772,3861,5,1713,2427,3776,5,9,9] [s544_24] = true := by
  decide +kernel
theorem x544_24 : ExclK d544 s544_24 :=
  runC_sound d544_right p544_right (exk1 x544_19 (exk1 x544_23 exk0)) r544_24

def s544_25 : St := ((0x30e3c830e1c078e19c386080c08600a0408f20c3005061873061001871c35840000c30813c00000e20000,
    0x12e7d020c18010c38830608070c00c1820404083000321cfa0c1800861c73060801860c21820403c70c16,
    0x31e40810410038ea0c3040803c660c18204021c0081060c230e0245870823860021c70c11c200f1834488),
    0x40000000000000000020000)
def z544_25 : List (ℕ × ℕ × ℕ × List ℕ × List ℕ) := [(1,21,197,[71,235,300],[90,319])]
set_option maxRecDepth 100000 in
theorem r544_25 : d544.runC (d544.endsC p544 [s544_18,s544_24] z544_25) [
    4353,791,3776,3856,3877,3966,5,4473,1511,3772,3862,3951,5,4833,791,3776,3856,3877,3966,5,1503,4346,4248,341,2231,
    3776,3856,3877,3966,5,341,2231,3776,3951,4062,4311,10,4083,4136,4147,4311,10,4308,696,3951,4611,4788,2056,4136,4503,
    2346,2791,3537,3966,4143,1811,1068,2958,2418,3873,4596,5,3982,4596,5,4226,10,14,3876,5,1981,2071,0,2441,2717,2806,0,
    2433,3051,5,4248,3772,3861,5,9,9] [s544_25] = true := by
  decide +kernel
theorem x544_25 : ExclK d544 s544_25 :=
  runC_sound d544_right p544_right (exk1 x544_18 (exk1 x544_24 exk0)) r544_25

def s544_26 : St := ((0x30e18830e18038610c386080c0860182408720c300d120c73041000830c35840000c30c13800000e10489,
    0x12e78020c18010c30030608070c0041020000083018320c7a0c180c030c73060800c30c33820001e70c17,
    0x30e40810410038ea0c30408038660c102000004060d020c1b0c0244830c33860020c30c11820071c3448b),
    0x1000000000000000000000000000000000000000000000040000000000000000000000)
def z544_26 : List (ℕ × ℕ × ℕ × List ℕ × List ℕ) := [(1,1,0,[65,107,155,276,300],[10,113,149,258,324]),
    (1,1,0,[52,64,64,100,154,229,258,282],[16,58,90,106,148,196,264,276])]
set_option maxRecDepth 100000 in
theorem r544_26 : d544.runC (d544.endsC p544 [] z544_26) [
    56,4968,321,341,1061,10,348,152,1683,3861,4068,971,1061,10,3771,5,2231,3951,4053,3981,4503,982,1612,1702,2242,2332,
    3861,3877,4311,4856,4867,14,4226,4316,10,4226,4316,10,3951,2943,1706,2701,4053,3981,4503,247,787,877,967,1507,1597,
    2227,2317,3442,3861,3877,3967,4221,4237,19,4226,4316,10,4226,4316,10,3776,3861,3877,3966,5] [s544_26] = true := by
  decide +kernel
theorem x544_26 : ExclK d544 s544_26 :=
  runC_sound d544_right p544_right exk0 r544_26

def s544_27 : St := ((0x30e3c830e18078e11c386080c08601a2408f20c300d161c73061801871c35840000c30c13c00000e10489,
    0x12e7d020c18010c38830608070e00c1020404083018321cfa0c180c071c73060801c70c33820003e70c17,
    0x31e40810410038ea0c38408038660c18204021c068d060c1b0c0245870c33860021c70c11c200f1c3448b),
    0x40000000000000000000000)
def z544_27 : List (ℕ × ℕ × ℕ × List ℕ × List ℕ) := []
set_option maxRecDepth 100000 in
theorem r544_27 : d544.runC (d544.endsC p544 [s544_26] z544_27) [
    1968,2221,2311,3776,5,4083,246,876,1506,5,4833,321,341,1061,10,3258,3776,5,4353,321,341,1061,10,2988,3776,5,1623,
    246,0,1803,1511,3776,3951,4062,4151,5,693,3981,4311,4496,4686,5,2058,2221,3772,3861,5,2343,3772,3861,5,1713,2316,
    2427,3776,5,2433,3776,3861,3877,3966,5,4143,9,1068,5066,5043,2231,3861,3981,4068,3771,5,3771,5,2221,3772,3861,5,
    3861,3981,4068,3771,5,3771,5] [s544_27] = true := by
  decide +kernel
theorem x544_27 : ExclK d544 s544_27 :=
  runC_sound d544_right p544_right (exk1 x544_26 exk0) r544_27

def s544_28 : St := ((0x30e3c830e1c078e19c386080000101a2408f20c300d161c73061801871c35840000c30c13c00000e30489,
    0x10e3d020c18010c18830608030610c1820404083018321cfa0c180c871c73060801c70c33820403e70c17,
    0x31e00810410038e00c3840803c610c18204021c068d060c3b0e0245870c33860021c70c11c200f1c3448b),
    0x1000000000000000000000000000000000040000000000000000000000)
def z544_28 : List (ℕ × ℕ × ℕ × List ℕ × List ℕ) := []
set_option maxRecDepth 100000 in
theorem r544_28 : d544.runC (d544.endsC p544 [s544_17,s544_13,s544_15,s544_16] z544_28) [
    2221,2311,2941,3963,9,258,4353,881,2056,2441,2701,2791,10,4833,881,2056,2441,2701,2791,10,4953,4128,341,1707,1966,
    1981,2071,0,693,881,2441,3766,0,1968,881,2441,3766,0,318,881,2816,3766,0,9,9,4136,4833,251,881,886,966,977,1501,
    1516,1697,1981,0,4353,251,881,886,966,977,1501,1516,1697,1981,0,9] [s544_28] = true := by
  decide +kernel
theorem x544_28 : ExclK d544 s544_28 :=
  runC_sound d544_right p544_right (exk1 x544_17 (exk1 x544_13 (exk1 x544_15 (exk1 x544_16 exk0)))) r544_28

def s544_29 : St := ((0x30e3c830e1c078e19c386080c08701a2408f20c380d161c73061801871c35840000c30c13c00000e30489,
    0x12e7d020c18010c38830608070e18c1820404083018321cfa0c180c871c73060801c70c33820403e70c17,
    0x31e40810410038ea0c3840803c670e18204021c068d060c3b0e0245870c33860021c70c11c200f1c3448b),
    0x40000000000000000000000)
def z544_29 : List (ℕ × ℕ × ℕ × List ℕ × List ℕ) := []
set_option maxRecDepth 100000 in
theorem r544_29 : d544.runC (d544.endsC p544 [s544_28,s544_25,s544_27] z544_29) [
    2686,3423,9,258,873,3951,4361,1968,966,0,2058,966,0,693,321,1056,10,4053,321,3981,3873,966,1596,2226,5,4346,4248,
    1056,10,341,1061,10,326,4346,4248,341,1061,10,341,1061,10,2313,1966,3951,4053,4503,786,5,1981,2071,0,1981,2071,0,
    1968,2346,2791,2896,0,9,4136,4473,246,876,1506,5,9] [s544_29] = true := by
  decide +kernel
theorem x544_29 : ExclK d544 s544_29 :=
  runC_sound d544_right p544_right (exk1 x544_28 (exk1 x544_25 (exk1 x544_27 exk0))) r544_29

def s544_30 : St := ((0x30e38830e18038e10c306081c0870000000120c3801020c730e1800830c33820800c10c11c20500610408,
    0x132e7c020c18028e3883060807ce19c1020000083000000c7a0c1000010c33060800c30c11820001e30410,
    0x30f40830a1c038ea0c38608038470e18205020c0001020c1b0c0000830413860000c30c11820011c30408),
    0x10000000000000000000000000000000000000000000010000)
def z544_30 : List (ℕ × ℕ × ℕ × List ℕ × List ℕ) := [(1,21,97,[16,52,70,106,181,288],[22,64,100,154,276])]
set_option maxRecDepth 100000 in
theorem r544_30 : d544.runC (d544.endsC p544 [] z544_30) [
    1966,2056,3421,2328,3776,5,693,3776,5,513,3776,5,4053,1611,3981,4143,56,1076,1706,337,4503,621,787,967,1251,1507,
    1597,1986,2317,2722,3967,4221,4237,4327,4581,4856,4941,1062,1458,2161,2177,2897,4,14,626,1256,1341,1991,4306,10,621,
    1251,1341,1986,3766,5,1706,4346,2088,1456,2161,2176,0,4241,10] [s544_30] = true := by
  decide +kernel
theorem x544_30 : ExclK d544 s544_30 :=
  runC_sound d544_right p544_right exk0 r544_30

def s544_31 : St := ((0x30e3c830e1c078e11c306081c0870000408720c3801061c730e1800830c37820800c10c13c20500610408,
    0x132e7d020c18028e3883060807ce19c1020404083000000c7a0c1000011c73060800c70c31820401e70c16,
    0x31f40830a1c038ea0c3860803c470e18205021c0001020c1b0c0041830413860021c30c11c20071c34488),
    0x10000)
def z544_31 : List (ℕ × ℕ × ℕ × List ℕ × List ℕ) := []
set_option maxRecDepth 100000 in
theorem r544_31 : d544.runC (d544.endsC p544 [s544_30] z544_31) [
    2343,516,621,1251,1986,5,2433,516,626,696,716,1256,1436,1991,2796,10,4473,516,621,1251,1986,5,4833,696,716,1256,
    1436,1692,1991,2161,10,4083,516,621,1251,1986,5,4353,696,716,1256,1436,1692,1991,2161,10,2943,9,4053,516,696,3768,
    4346,5043,626,716,1256,1436,1991,2796,10,621,1251,1986,5,621,1251,1986,5,521,701,4346,4248,626,716,1256,1436,1991,
    2796,10,716,1436,2081,2801,10] [s544_31] = true := by
  decide +kernel
theorem x544_31 : ExclK d544 s544_31 :=
  runC_sound d544_right p544_right (exk1 x544_30 exk0) r544_31

def s544_32 : St := ((0x10e38830618038e18c386081c0870020410c20c38051610630e1801861821820801c60811c20501000000,
    0x112e7c020418028e3883060807ce19c18200000830011418f20c1805061861060801861001820003c60000,
    0x10f4083021c038ea0c38608038670e18205020c0085061c430e00458618018600410608018200c1820400),
    0x1000000000000000000000000000000000000000000001000000)
def z544_32 : List (ℕ × ℕ × ℕ × List ℕ × List ℕ) := [(1,21,179,[41,114,131,150,204,270,336],[47,108,120,210,282,300]),
    (1,21,137,[41,108,270],[24,258]),
    (1,21,131,[83,108,264],[66,258]),
    (1,21,95,[47,66,270],[24,264]),
    (1,21,89,[41,72,108,264],[24,114,258]),
    (1,21,83,[41,72,276],[24,282])]
set_option maxRecDepth 100000 in
theorem r544_32 : d544.runC (d544.endsC p544 [] z544_32) [
    721,3951,978,3776,5,3453,3776,5,3633,3776,5,4503,2421,4581,5043,3162,4856,4053,516,617,696,707,997,1087,1627,1717,
    1807,2257,3877,3967,4147,4237,1248,1338,1428,1968,2058,2688,4,14,19,24,29,34,39,4241,4331,10,3877,3966,5,4346,4856,
    4308,4062,4151,5,4241,10] [s544_32] = true := by
  decide +kernel
theorem x544_32 : ExclK d544 s544_32 :=
  runC_sound d544_right p544_right exk0 r544_32

def s544_33 : St := ((0x10e3c83061c078e19c386081c0870020410c20c380d1610630e1801871821820801c70c11c20501c20400,
    0x112e7d020418028e3883060807ce19c1820404083009161cf20c1805861c71060801c71001820403c60000,
    0x11f4083021c038ea0c3860803c670e18205021c008d061c730e0045861c21860041060c11c200c1830400),
    0x1000000000000000000000000000000000000000000000000000)
def z544_33 : List (ℕ × ℕ × ℕ × List ℕ × List ℕ) := []
set_option maxRecDepth 100000 in
theorem r544_33 : d544.runC (d544.endsC p544 [s544_32] z544_33) [
    1683,516,621,1251,1986,5,873,516,626,696,716,1256,1436,1991,2796,10,963,516,621,1251,1986,5,4083,156,261,516,621,0,
    4353,156,266,516,626,0,4473,156,261,516,621,0,4833,156,266,516,626,0,363,9,4503,516,696,4068,4856,4143,626,716,1256,
    1436,1991,2796,10,621,1251,1986,5,621,1251,1986,5,521,701,4226,4308,626,716,1256,1436,1991,2796,10,716,1436,2081,
    2801,10] [s544_33] = true := by
  decide +kernel
theorem x544_33 : ExclK d544 s544_33 :=
  runC_sound d544_right p544_right (exk1 x544_32 exk0) r544_33

def s544_34 : St := ((0x30e38810610038e184104000000100a040872043005060821041800870821000800c20801000001c20480,
    0x10430020c18000410830608038610c1820000003001320cf0041000861871040800c20823000000860810,
    0x10400810210010400418400038410c10000020c00000208730e02448608238600218208118200f1830402),
    0x1000000001000000001000000000000000000000000000000021000000000001000000000000)
def z544_34 : List (ℕ × ℕ × ℕ × List ℕ × List ℕ) := [(1,1,0,[48,59,65,65,101,180],[17,17,83,96,107,149]),
    (1,21,288,[71,101,258,336],[59,119,300]),
    (1,21,119,[23,101,161],[17,149]),
    (1,21,90,[65,138,258],[107,264]),
    (1,21,71,[59,113,270,300],[101,258,312]),
    (1,1,0,[65,71,180,258],[23,83,155,264]),
    (1,21,258,[48,59,264],[17,96]),
    (1,1,0,[48,65,71,71,107,180],[23,23,83,96,113,155])]
set_option maxRecDepth 100000 in
theorem r544_34 : d544.runC (d544.endsC p544 [] z544_34) [
    2433,3051,5,1716,4248,151,257,887,977,1247,1607,2237,2702,14,4971,5043,4126,888,257,3873,2238,1068,347,2418,3047,
    1788,4323,4,19,24,987,1617,2082,29,1702,4687,4057,34,336,347,977,1056,1067,1247,2327,2702,39,44,341,347,977,1061,
    1067,1247,1607,1697,2327,2702,49,151,257,887,977,1247,1607,2237,2702,14] [s544_34] = true := by
  decide +kernel
theorem x544_34 : ExclK d544 s544_34 :=
  runC_sound d544_right p544_right exk0 r544_34

def s544_35 : St := ((0x104388106100306184104000c08600a0408720c3005020823080000830821800000c20801000001c20480,
    0x12c78020410020830010600060c00c1820000003001320cf0041000820871040800c20823000000860810,
    0x104408200100104a0c20400038460c10200020400000208710e02448208218600208208110000f1830402),
    0x1000000001000000001000000000000000000000000000000080000000020000000000001000000000000)
def z544_35 : List (ℕ × ℕ × ℕ × List ℕ × List ℕ) := [(1,1,0,[65,101,155],[10,113,149]),
    (1,1,0,[65,229,288,300],[48,197,264,324]),
    (1,1,0,[59,139,181,197,264,336],[48,113,187,203,276,300]),
    (1,1,0,[23,59,101,139,181,264,336],[17,48,107,119,187,276,300]),
    (1,1,0,[23,23,59,65,101,101,181,181,197,264,336],[17,17,48,71,107,119,149,149,229,276,300])]
set_option maxRecDepth 100000 in
theorem r544_35 : d544.runC (d544.endsC p544 [] z544_35) [
    4136,4221,153,977,1702,2242,2332,14,257,2808,3528,1068,2418,4,987,2967,3447,4332,4872,19,892,1702,2722,2946,2962,
    3052,4147,24,336,347,892,1056,1612,1797,2722,4147,29,336,347,892,982,1072,1612,1797,2242,2722,2946,2962,3442,4147,
    34] [s544_35] = true := by
  decide +kernel
theorem x544_35 : ExclK d544 s544_35 :=
  runC_sound d544_right p544_right exk0 r544_35

def s544_36 : St := ((0x30e388106100386184104000c08600a0408720c3005020823080000830821800000c20801000001c20480,
    0x12c78020c18020830030608060c00c1820000003001320cf0041000820871040800c20823000000860810,
    0x104408200100104a0c20400038460c10200020400000208730e02448208238600208208118200f1830402),
    0x1000000001000000000000000000000000000000080000000020000000000001000000000000)
def z544_36 : List (ℕ × ℕ × ℕ × List ℕ × List ℕ) := [(1,21,330,[48,71,187,324],[23,96,181]),
    (1,21,324,[17,96,107,181,287,312],[48,59,144,161,264]),
    (1,21,287,[96,161,282],[65,187]),
    (1,1,0,[65,71,187,287],[23,96,161,281]),
    (1,21,144,[48,101,312],[17,300]),
    (1,21,96,[48,65,101,187],[17,139,149])]
set_option maxRecDepth 100000 in
theorem r544_36 : d544.runC (d544.endsC p544 [s544_35] z544_36) [
    4971,5066,5043,9,156,257,336,347,892,982,1072,1612,2242,2722,2812,3052,4687,2422,1443,2163,4233,4308,4863,4953,4,14,
    19,24,4217,4307,29,34,39] [s544_36] = true := by
  decide +kernel
theorem x544_36 : ExclK d544 s544_36 :=
  runC_sound d544_right p544_right (exk1 x544_35 exk0) r544_36

def s544_37 : St := ((0x30e38810610038e184104000c08600a0408720c30050618330e1801870c21820800c30c01000001c20480,
    0x12c78020c18020e38830608078e00c1820000003001321cf0041000861c71040800c70c23000000860c10,
    0x104408302100104a0c38600038460c18200020c00000208730e0245860c23860021c70c118200f1830402),
    0x1000000001000000000000000000000000000000000000000020000000000001000000000000)
def z544_37 : List (ℕ × ℕ × ℕ × List ℕ × List ℕ) := [(1,21,331,[139,149,325],[101,181]),
    (1,21,325,[17,96,107,181,283,300],[48,59,139,149,264]),
    (1,21,288,[48,71,107,283],[23,59,139]),
    (1,21,144,[48,101,312],[17,300]),
    (1,21,96,[48,65,101,187],[17,139,149]),
    (1,21,90,[48,59,155,264,282,300],[17,149,258,288,306])]
set_option maxRecDepth 100000 in
theorem r544_37 : d544.runC (d544.endsC p544 [s544_36] z544_37) [
    966,2346,2088,873,156,5,1596,1803,1426,1442,2161,0,2223,1426,1442,2161,0,2433,3051,5,1716,4248,156,257,336,347,892,
    982,1072,1612,2242,2722,2812,3052,4687,2422,1443,2163,4323,4878,4968,4,14,19,24,29,34,9,156,257,892,2226,2242,2332,
    3877,4136,4147,4221,4237,4327,4581,4597,39] [s544_37] = true := by
  decide +kernel
theorem x544_37 : ExclK d544 s544_37 :=
  runC_sound d544_right p544_right (exk1 x544_36 exk0) r544_37

def s544_38 : St := ((0x1043881061003041041040000001000000822043000020821061800820c21820800820800c20000820400,
    0x63c020410008618010400038610c1020000003000020820041000820821040800c20c21000000820800,
    0x10400810208010400418608038410c18204020400000208310c0000820821840020830801000020820000),
    0x1000000001000000001000000001000000020000000020000000000000020000000800000020000800000)
def z544_38 : List (ℕ × ℕ × ℕ × List ℕ × List ℕ) := [(1,21,281,[41,197,270,324],[23,228,300]),
    (1,21,325,[71,101,228,336],[95,119,197]),
    (1,21,137,[17,89,95,107],[47,59,65]),
    (1,21,132,[119,228,288,300],[197,270,336]),
    (1,21,95,[47,65,270],[23,264]),
    (1,21,89,[47,71,282],[23,288]),
    (1,21,47,[23,41,101,264,336],[17,119,282,300]),
    (1,21,319,[71,228,300],[83,197]),
    (1,21,144,[71,101,107,228,336],[59,119,197,324]),
    (1,21,131,[47,119,324],[23,336]),
    (1,21,89,[41,71,101,264,336],[17,119,288,300]),
    (1,21,83,[41,71,324],[23,330]),
    (1,21,47,[41,71,71,101,107,264,336,336],[59,65,119,119,288,300,330]),
    (1,1,0,[71,101,228,258,282],[41,107,197,270,276])]
set_option maxRecDepth 100000 in
theorem r544_38 : d544.runC (d544.endsC p544 [] z544_38) [
    258,4053,4863,14,897,987,1617,1797,4332,4586,4242,708,1338,1428,1983,2058,4878,4,19,24,29,34,39,44,897,987,1617,
    1797,4332,4872,4962,708,1248,1338,1968,2163,4788,4,49,54,59,64,69,74,1612,3877,4062,4147,4237,79] [s544_38] = true := by
  decide +kernel
theorem x544_38 : ExclK d544 s544_38 :=
  runC_sound d544_right p544_right exk0 r544_38

def s544_39 : St := ((0x104388106100306184104000000100a040872043005020821061800820c21820800c30800c20401c20480,
    0x63c02041000861801060003c610c1820000003001320cf0041000820c61040800c20c23000000860810,
    0x1040081020c010400418608038410c18204020400000208710e0244820821860020830c110000f1820402),
    0x1000000001000000001000000001000000000000000000000000000000020000000000000000000000000)
def z544_39 : List (ℕ × ℕ × ℕ × List ℕ × List ℕ) := [(1,1,0,[59,119,198],[23,101,203]),
    (1,1,0,[71,71,101,107,228,264,336],[47,59,113,119,197,270,324]),
    (1,1,0,[59,113,228,282,300],[41,107,197,276,312]),
    (1,1,0,[65,71,101,228,258,330],[41,59,113,197,270,324]),
    (1,21,48,[23,71,101,101,228,258,258,336],[59,107,119,197,270,276,300])]
set_option maxRecDepth 100000 in
theorem r544_39 : d544.runC (d544.endsC p544 [s544_38] z544_39) [
    4136,4221,2973,262,352,892,1056,1797,2427,3047,14,2957,618,2418,1068,348,9,701,707,897,1617,1707,1797,4062,4872,19,
    156,892,1612,1702,4147,4237,4687,24,341,897,987,1077,1707,3882,4062,4872,4962,29,262,352,892,1072,1612,1797,3877,
    4062,4147,34] [s544_39] = true := by
  decide +kernel
theorem x544_39 : ExclK d544 s544_39 :=
  runC_sound d544_right p544_right (exk1 x544_38 exk0) r544_39

def s544_40 : St := ((0x30e38810610038e184104000000100a040872043005060821061801860c21820800c70800c20401c20480,
    0x63c020c1800861883060803c610c1820000003001321cf0041001861c61040800c20c23000000860810,
    0x1040081020c010400418608038410c18204020c00000218730e0244860823860021870c118200f1820402),
    0x1000000001000000001000000000000000000000000000000020000000000000000000000000)
def z544_40 : List (ℕ × ℕ × ℕ × List ℕ × List ℕ) := [(1,1,0,[59,132,331],[41,107,325]),
    (1,21,331,[89,289,312],[95,264]),
    (1,21,289,[95,107,283],[59,137]),
    (1,21,137,[41,101,312],[17,300]),
    (1,21,132,[17,71,107,228,300],[23,59,197,312]),
    (1,21,95,[47,65,101,258,312],[17,107,264,300]),
    (1,21,89,[41,59,264],[17,258]),
    (1,21,132,[107,161,228,300],[149,203,312])]
set_option maxRecDepth 100000 in
theorem r544_40 : d544.runC (d544.endsC p544 [s544_39] z544_40) [
    993,1611,5,1713,2331,5,2433,3051,5,1803,2421,3051,5,4248,262,352,622,892,982,1072,1612,2242,2957,3877,4687,1338,712,
    1428,1983,2058,4338,4968,4877,14,19,24,29,34,39,44,4971,5066,5043,9,262,336,622,892,982,1612,2242,3052,3877,4341,
    4687,4881,2422,1338,712,1428,1983,2058,4,29,49,39,44] [s544_40] = true := by
  decide +kernel
theorem x544_40 : ExclK d544 s544_40 :=
  runC_sound d544_right p544_right (exk1 x544_39 exk0) r544_40

def s544_41 : St := ((0x30e38810610038e184104001c08700a0408720c30050618330e1801870c21820800c70c01c20501c20480,
    0x112e7c020c18028e3883060807ce11c1820000003001321cf0041001861c71040800c70c23000000860c10,
    0x1054083021c0104a0c38608038470c18205020c00000218730e0245860c23860021c70c118200f1830402),
    0x1000000001000000000000000000000000000000000000000020000000000000000000000000)
def z544_41 : List (ℕ × ℕ × ℕ × List ℕ × List ℕ) := [(1,1,0,[59,139,197,336],[48,101,203,330]),
    (1,21,90,[48,59,155,264,282,300],[17,149,258,288,306]),
    (1,21,97,[59,107,187,288,300],[101,155,282,306]),
    (1,21,179,[41,149,276,312],[17,282,300])]
set_option maxRecDepth 100000 in
theorem r544_41 : d544.runC (d544.endsC p544 [s544_34,s544_37,s544_40] z544_41) [
    723,991,3423,966,2221,2346,2088,156,892,2242,2957,3052,4251,4941,4957,5047,14,2811,2178,1246,0,873,156,5,1596,1443,
    2061,1803,1246,0,9,156,257,892,2242,2332,3877,4136,4147,4221,4237,4327,4581,4597,19,9,1686,2346,3423,2091,2221,2811,
    2178,1246,0,873,156,5,9,156,892,1612,2226,2242,2332,4136,4147,4221,4237,4327,4581,4597,4687,262,2808,24,622,29] [s544_41] = true := by
  decide +kernel
theorem x544_41 : ExclK d544 s544_41 :=
  runC_sound d544_right p544_right (exk1 x544_34 (exk1 x544_37 (exk1 x544_40 exk0))) r544_41

def s544_42 : St := ((0x10e30810e0c030e1041040800001008040872043005060821061801860c21820800c60c01c20001c20480,
    0x1063c020410008618830608038610c1000000003001321c70041001861863040800c30c22820400860810,
    0x2060081021801840041860803c410c18204020c00000218730c0244860c21060021870811800071820402),
    0x1000000001000000000000000000000000000000020000000000000000000000000)
def z544_42 : List (ℕ × ℕ × ℕ × List ℕ × List ℕ) := [(1,21,306,[41,59,264,324],[17,83,282]),
    (1,21,251,[83,101,203,270],[59,119,228]),
    (1,21,41,[23,83,330],[71,324]),
    (1,21,96,[23,23,59,59,65,119,228,264,288,330],[17,17,71,71,107,203,270,282,324])]
set_option maxRecDepth 100000 in
theorem r544_42 : d544.runC (d544.endsC p544 [] z544_42) [
    993,356,10,4608,621,5,693,4241,4331,10,4473,1441,3771,5,2718,4241,4331,10,2973,4241,4331,10,2898,4241,4331,10,4938,
    4151,4241,4247,4331,10,363,4241,4331,10,4788,4241,4331,10,4968,4331,10,4878,4241,4331,10,267,357,897,987,1077,1617,
    1797,2427,3047,4062,4332,4872,4962,4242,1443,1247,1966,618,3768,4593,4,14,19,24,29] [s544_42] = true := by
  decide +kernel
theorem x544_42 : ExclK d544 s544_42 :=
  runC_sound d544_right p544_right exk0 r544_42

def s544_43 : St := ((0x30e38810e0c038e184104081c0870080408720c3005061833061801870c21820800c70c01c20101c20480,
    0x112e7c020c18008e38830608078e11c1820000003001321c70041001861c73040800c70c22820400860c10,
    0x207408102180184a0c3860803c470c18205020c00000218730e0245860c23860021c70c11820071830402),
    0x1000000000000000000000000000000000000000020000000000000000000000000)
def z544_43 : List (ℕ × ℕ × ℕ × List ℕ × List ℕ) := []
set_option maxRecDepth 100000 in
theorem r544_43 : d544.runC (d544.endsC p544 [s544_42] z544_43) [
    4136,5066,3633,4151,4311,10,3453,4151,5,4308,3423,2176,4143,2816,1441,1686,4476,2418,723,1247,1337,1966,0,2238,1068,
    3768,4492,4581,5,4492,4581,5,3771,5,1247,1337,1966,0,4226,10,1966,1981,2056,2071,2161,0,4226,4241,10,4856,3423,2186,
    2221,2816,2343,2966,10,963,341,10,1683,341,1061,10,9,4241,4331,10] [s544_43] = true := by
  decide +kernel
theorem x544_43 : ExclK d544 s544_43 :=
  runC_sound d544_right p544_right (exk1 x544_42 exk0) r544_43

def s544_44 : St := ((0x10410830e18038410c286080c08700a040872083005020823080000870c21800000c20801800001c20480,
    0x12e78020418020820010400060c1041000000083001320cf2081800860873060800c20c23820000860810,
    0x30e40820010038aa0c20408038670810200000400000208710c02448608210400208308110200f1830402),
    0x40000000000001000000000000000000000000000000000080000000020000000000000000000000000)
def z544_44 : List (ℕ × ℕ × ℕ × List ℕ × List ℕ) := [(1,21,145,[101,229,288],[197,276])]
set_option maxRecDepth 100000 in
theorem r544_44 : d544.runC (d544.endsC p544 [] z544_44) [
    1601,153,3776,3856,3946,4061,10,1683,341,1061,10,708,3776,3861,3951,4061,10,1428,3766,0,3423,3776,3856,3946,4061,10,
    3633,3776,3856,3946,4061,10,3438,2418,333,3776,3861,3951,4061,10,1068,2943,3776,3856,3946,4061,10,2958,4323,2178,
    977,4,14,3776,3866,3951,4061,10,3776,3861,3951,4061,10,3776,3861,3951,4061,10,3776,3866,3951,4061,10,3776,3861,3951,
    4061,10] [s544_44] = true := by
  decide +kernel
theorem x544_44 : ExclK d544 s544_44 :=
  runC_sound d544_right p544_right exk0 r544_44

def s544_45 : St := ((0x10410830e180104104286080000100a0408300c1005020823061800860c21820800c20801820000c20080,
    0x10e18000410008e1801040001861041000000003000320cf2081800860863060800820c23820000820810,
    0x30e00010218038200c38608038610418200000400000208210402048608210400208308110000f1820402),
    0x40000000000001000000000001000000000000000000000000000000020000000000000000000000000)
def z544_45 : List (ℕ × ℕ × ℕ × List ℕ × List ℕ) := [(1,21,312,[17,144,299],[47,101]),
    (1,21,270,[119,228,257],[131,203]),
    (1,21,131,[83,101,257],[59,251]),
    (1,21,89,[47,65,101,257,330],[17,107,288,299]),
    (1,21,83,[47,59,161,228,251,330],[17,186,203,288,299]),
    (1,1,0,[59,96,161,228,251,330],[17,83,186,203,288,299]),
    (1,21,144,[59,119,228,288],[71,203,276]),
    (1,21,90,[17,59,119,228,282,300],[23,101,203,276,312])]
set_option maxRecDepth 100000 in
theorem r544_45 : d544.runC (d544.endsC p544 [] z544_45) [
    4706,4616,4488,267,341,897,987,1077,1617,1797,2427,3047,3867,4332,3777,2163,2802,708,1248,1338,1968,4053,4683,4,14,
    19,24,29,34,1247,1346,1442,39,44,267,357,897,1061,1797,2427,3047,3866,4242,4512,4586,4692,49] [s544_45] = true := by
  decide +kernel
theorem x544_45 : ExclK d544 s544_45 :=
  runC_sound d544_right p544_right exk0 r544_45

def s544_46 : St := ((0x10410830e18038410c286080000100a0408720c3005020823061800860c21820800c20801820001c20480,
    0x10e38020418008e1801040003861041000000083001320cf2081800860863060800c20c23820000860810,
    0x30e00810218038a00c38608038610c18200000400000208710c02448608210400208308110200f1820402),
    0x40000000000001000000000001000000000000000000000000000000020000000000000000000000000)
def z544_46 : List (ℕ × ℕ × ℕ × List ℕ × List ℕ) := [(1,21,258,[83,144,203,271],[96,119,228]),
    (1,21,41,[17,83,186,203],[59,161,228]),
    (1,21,96,[23,59,144,313],[17,107,319]),
    (1,21,313,[144,161,271,330],[119,186,288]),
    (1,21,144,[59,119,228,288],[71,203,276])]
set_option maxRecDepth 100000 in
theorem r544_46 : d544.runC (d544.endsC p544 [s544_45] z544_46) [
    2973,3776,3866,3951,4061,10,2718,3776,3866,3951,4061,10,2898,3776,3866,3951,4061,10,363,617,3776,3861,3951,4061,10,
    4308,3776,3866,3951,4061,10,153,3776,3866,3951,4061,10,4338,3776,3866,3951,4061,10,4068,267,357,897,1077,1617,1797,
    2427,3047,4332,2163,2802,4698,4797,1443,1247,1966,618,3873,4,14,19,24,29,34,9] [s544_46] = true := by
  decide +kernel
theorem x544_46 : ExclK d544 s544_46 :=
  runC_sound d544_right p544_right (exk1 x544_45 exk0) r544_46

def s544_47 : St := ((0x10410830e1c038411c286081c08700a0408720c30050218330e1800870c21820800c30c01c20501c20480,
    0x112e7c020418028e3801040007ce1141000004083001320cf2081800860c73060800c70c23820400860c10,
    0x31f4083021c038aa0c3860803c670c18205000400000208710c0245860c21040020c30c110200f1830402),
    0x40000000000001000000000000000000000000000000000000000000020000000000000000000000000)
def z544_47 : List (ℕ × ℕ × ℕ × List ℕ × List ℕ) := []
set_option maxRecDepth 100000 in
theorem r544_47 : d544.runC (d544.endsC p544 [s544_44,s544_46] z544_47) [
    873,341,521,626,971,1256,1346,1426,1442,1966,1991,2161,0,2223,1966,2056,2701,2791,3776,3861,3951,4061,10,4473,516,
    626,1256,1341,1426,1442,1966,1981,2161,0,4083,516,626,1256,1341,1426,1442,1966,1981,2161,0,693,3776,3861,3951,4061,
    10,2088,2793,3766,0,2343,1426,1442,2161,0,963,341,10,9,3423,2343,2966,10,963,341,10,1683,341,1061,10,513,3776,3861,
    3951,4061,10,9,3776,3866,3951,4061,10] [s544_47] = true := by
  decide +kernel
theorem x544_47 : ExclK d544 s544_47 :=
  runC_sound d544_right p544_right (exk1 x544_44 (exk1 x544_46 exk0)) r544_47

def s544_48 : St := ((0x10430830e1c038c00c286081c08700a0408720c30050608230e1800820821820800c20801c20501c20480,
    0x112e7c020418028e3881040007ce1181000000083001320cf2081800821863060800c20823820400860810,
    0x30f4083021c038aa0c3860803c670c18205020800000208710c02448208210400218208110200f1820402),
    0x40000000000000000000000000000000000000000000000000000000020000000000000000000000000)
def z544_48 : List (ℕ × ℕ × ℕ × List ℕ × List ℕ) := [(1,21,83,[71,228,300],[197,319])]
set_option maxRecDepth 100000 in
theorem r544_48 : d544.runC (d544.endsC p544 [] z544_48) [
    4473,516,621,1251,1336,0,693,3861,3876,3981,5,723,3858,1341,1966,2701,3951,4581,5,1966,1338,3771,3876,5,1981,2701,
    1426,2088,1442,2161,0,3771,3876,5,3951,4611,4788,3861,3423,2176,2816,1441,4503,2418,2238,2957,1068,1248,2896,4,14,
    3876,5,1247,1337,1966,0,4241,4331,10,1247,1337,1966,0,3771,3876,5,3876,3981,4581,5] [s544_48] = true := by
  decide +kernel
theorem x544_48 : ExclK d544 s544_48 :=
  runC_sound d544_right p544_right exk0 r544_48

def s544_49 : St := ((0x10430830e1c038c01c286081c08700a0408720c30050618330e1801870c21820800c70c01c20501c20480,
    0x112e7c020418028e3881040007ce1181000004083001321cf2081801861c73060800c70c23820400860c10,
    0x31f4083021c038aa0c3860803c670c18205020800000218710c0245860c21040021c70c110200f1830402),
    0x40000000000000000000000000000000000000000000000000000000020000000000000000000000000)
def z544_49 : List (ℕ × ℕ × ℕ × List ℕ × List ℕ) := []
set_option maxRecDepth 100000 in
theorem r544_49 : d544.runC (d544.endsC p544 [s544_48] z544_49) [
    1683,3861,3876,3981,5,963,3861,3876,3981,5,873,2056,2086,2802,3776,3856,3946,4061,10,2223,2056,2086,2791,10,1593,
    2056,2086,2802,3776,3856,3876,5,4083,516,621,1251,1336,0,1803,2056,2086,2802,3776,3856,3946,4061,10,993,721,1966,
    2346,2441,2707,3766,0,2343,3861,3876,3981,5,1713,2056,2086,2427,2802,3776,3856,3876,5,9] [s544_49] = true := by
  decide +kernel
theorem x544_49 : ExclK d544 s544_49 :=
  runC_sound d544_right p544_right (exk1 x544_48 exk0) r544_49

def s544_50 : St := ((0x30a18830e18038e18c2860800001008040872043005021821061800860c21820800c30801c20401c20480,
    0x1063c020c1800861883020803c61041820000083001320c72081800860c63060800c60c23820000860810,
    0x30e0081021c038a00418608038610c18204000c00000208730e0245860822860020830c11820071820402),
    0x1000000000000000000000000000000020000000000000000000000000)
def z544_50 : List (ℕ × ℕ × ℕ × List ℕ × List ℕ) := [(1,21,83,[71,228,300],[197,319])]
set_option maxRecDepth 100000 in
theorem r544_50 : d544.runC (d544.endsC p544 [] z544_50) [
    1443,3766,0,2343,3861,3876,3981,5,1713,3776,3856,3876,5,1593,3861,3876,3981,5,963,3861,3876,3981,5,4968,3776,3856,
    3946,4061,10,513,3776,1337,1966,0,693,4311,4856,10,4938,3951,4611,4788,4503,618,2418,2238,2957,1068,1248,3873,4596,
    5,3982,4596,5,14,3876,5,1247,1337,1966,0,4226,4316,10,1247,1337,1966,0,1247,1337,1966,0,3876,3981,4581,5,3951,4053,
    3876,3981,4581,5,4856,10] [s544_50] = true := by
  decide +kernel
theorem x544_50 : ExclK d544 s544_50 :=
  runC_sound d544_right p544_right exk0 r544_50

def s544_51 : St := ((0x30a38830e18038e18c286081c0870080408720c3005061823061801860c21820800c30c01c20501c20480,
    0x112e7c020c18008e3883020807ce11c1820000083001321c72081800861c63060800c70c23820000860810,
    0x30f4081021c038aa0c38608038670c18205020c00000208730e0245860c22860021870c11820071820402),
    0x20000000000000000000000000)
def z544_51 : List (ℕ × ℕ × ℕ × List ℕ × List ℕ) := []
set_option maxRecDepth 100000 in
theorem r544_51 : d544.runC (d544.endsC p544 [s544_50] z544_51) [
    3453,4136,4147,4226,4316,10,3633,4346,4856,4871,10,1803,4346,4856,4871,10,873,4346,4856,4871,10,2433,4346,4856,4871,
    10,3423,2808,4346,4856,4871,10,2178,1246,0,4878,4226,3768,1441,3951,4316,4581,4686,10,1441,3861,3951,4053,3876,5,
    4316,4331,4946,5051,10,9,4136,5066,5043,4856,4871,3776,3861,3951,4061,10,3951,4053,3876,3981,4147,4226,4316,10,4346,
    4856,4871,10] [s544_51] = true := by
  decide +kernel
theorem x544_51 : ExclK d544 s544_51 :=
  runC_sound d544_right p544_right (exk1 x544_50 exk0) r544_51

def s544_52 : St := ((0x30a38830e18038e19c286081c0870080408720c30050618230e1801860c21820800c30c01c20501c20480,
    0x112e7c020c18028e3883020807ce11c1820004083001321c72081800861c63060800c70c23820000860810,
    0x31f4083021c038aa0c38608038670c18205020c00000208730e0245860c22860021870c11820071820402),
    0x20000000000000000000000000)
def z544_52 : List (ℕ × ℕ × ℕ × List ℕ × List ℕ) := []
set_option maxRecDepth 100000 in
theorem r544_52 : d544.runC (d544.endsC p544 [s544_51] z544_52) [
    4083,516,4136,4143,2086,4226,4316,10,621,1251,1336,0,2088,2793,3766,0,2703,1426,1442,2161,0,1803,1426,1442,2161,0,
    1713,1426,1442,2161,0,2343,3861,3876,3981,5,2433,4346,4856,4871,10,873,4346,4856,4871,10,963,3861,3876,3981,5,1593,
    1426,1442,2161,0,3633,3951,4062,4136,3876,3981,4147,4311,10,3453,4136,4147,4501,4606,0,4878,1426,3768,1442,2161,0,
    1442,2161,0,1426,3768,1442,2161,0,1442,2161,0,9] [s544_52] = true := by
  decide +kernel
theorem x544_52 : ExclK d544 s544_52 :=
  runC_sound d544_right p544_right (exk1 x544_51 exk0) r544_52

def s544_53 : St := ((0x30a38830e1c038e19c286081c08700a0408720c30050618330e1801870c21820800c70c01c20501e20480,
    0x112e7c020c18028e3883020807ce11c1820004083001321cfa081801861c73060800c70c23820400860c10,
    0x31f4083021c038aa0c3860803c670c18205020c00000218730e0245860c22860021c70c118200f183040a),
    0x20000000000000000000000000)
def z544_53 : List (ℕ × ℕ × ℕ × List ℕ × List ℕ) := []
set_option maxRecDepth 100000 in
theorem r544_53 : d544.runC (d544.endsC p544 [s544_52] z544_53) [
    318,3951,4056,4346,4856,4871,10,3258,4317,4581,3771,3876,5,993,721,2328,3861,3876,3981,5,3861,3876,3981,5,2223,2056,
    2791,2088,1426,1442,2161,0,4346,4856,4871,10,4473,516,4878,621,1251,1336,0,2086,4226,4316,10,1683,3951,3768,4581,
    4686,4701,5,1966,2086,2176,3861,2703,1441,3876,5,621,5,9] [s544_53] = true := by
  decide +kernel
theorem x544_53 : ExclK d544 s544_53 :=
  runC_sound d544_right p544_right (exk1 x544_52 exk0) r544_53

def s544_54 : St := ((0x30e3c830e1c078e19c286081c08700a0408720c30050618330e1801870c21820800c70c01c20501e20480,
    0x112e7d020c18028e3883060807ce11c1820404083001321cfa081801861c73060800c70c23820400860c10,
    0x31f4083021c038aa0c3860803c670c18205021c00000218730e0245860c23860021c70c11c200f183040a),
    0x20000000000000000000000000)
def z544_54 : List (ℕ × ℕ × ℕ × List ℕ × List ℕ) := []
set_option maxRecDepth 100000 in
theorem r544_54 : d544.runC (d544.endsC p544 [s544_47,s544_49,s544_53] z544_54) [
    4353,521,3951,3768,626,1256,1336,0,2056,2086,2802,3856,4061,10,4833,521,3951,4611,4503,2086,4061,10,626,1256,1336,0,
    4953,4128,521,626,1256,1346,1426,1442,1966,1981,2161,0,318,3951,4056,4241,4331,10,4143,1803,521,626,1256,1346,1426,
    1442,1966,1991,2161,0,2433,701,716,1256,1436,1991,2172,2521,0,993,721,2346,2816,3432,3776,3856,3876,5,9,9,9] [s544_54] = true := by
  decide +kernel
theorem x544_54 : ExclK d544 s544_54 :=
  runC_sound d544_right p544_right (exk1 x544_47 (exk1 x544_49 (exk1 x544_53 exk0))) r544_54

def s544_55 : St := ((0x30e3c830e1c078e19c386081c08700a0408720c30050618330e1801870c21820800c70c01c20501e20480,
    0x112e7d020c18028e3883060807ce11c1820404083001321cfa0c1801861c73060800c70c23820400860c10,
    0x31f4083021c038ea0c3860803c670c18205021c00000218730e0245860c23860021c70c11c200f183040a),
    0x20000000000000000000000000)
def z544_55 : List (ℕ × ℕ × ℕ × List ℕ × List ℕ) := [(1,1,0,[23,59,65,101,139,155,229,288],[17,48,71,107,107,187,197,276])]
set_option maxRecDepth 100000 in
theorem r544_55 : d544.runC (d544.endsC p544 [s544_41,s544_43,s544_54] z544_55) [
    3963,321,4503,4353,516,621,1251,1341,1981,5,4833,516,621,1251,1341,1981,5,9,521,4833,626,1256,1336,0,4353,626,1256,
    1336,0,3258,2056,2086,2802,4136,4151,4306,10,2088,691,1426,2791,5066,5043,2441,4216,2341,4143,161,257,341,347,716,
    722,897,987,1077,1617,2337,2817,2967,3447,4332,14,1442,2161,0,1442,2161,0,9,9] [s544_55] = true := by
  decide +kernel
theorem x544_55 : ExclK d544 s544_55 :=
  runC_sound d544_right p544_right (exk1 x544_41 (exk1 x544_43 (exk1 x544_54 exk0))) r544_55

def s544_56 : St := ((0x106380104100184104304080c0830182408f20c300d1618630e1801871c15820800c30c13000001c20481,
    0x12c78000418020e38010408038e10c1020000001019321c7204100c861c71040001c70c23800003470817,
    0x10e008302100104a0c38600010470c182000204068d040c71040245870c21840021870c11820071834483),
    0x40000040040000000000000000000000000000000000000000000000000000001000000000000)
def z544_56 : List (ℕ × ℕ × ℕ × List ℕ × List ℕ) := [(1,1,0,[65,65,71,107,138,138,197,270,276,336],[23,52,96,113,113,119,228,282,282,306]),
    (1,21,90,[48,59,65,138],[17,96,107]),
    (1,1,0,[71,107,139,187,203,270,336],[48,119,119,155,235,282,306]),
    (1,1,0,[23,23,59,59,65,65,139,139,139,155,155,155,229,229,270,336],[17,17,48,71,71,71,107,107,107,181,181,187,203,235,282,306])]
set_option maxRecDepth 100000 in
theorem r544_56 : d544.runC (d544.endsC p544 [] z544_56) [
    2058,156,786,5,3423,966,2346,2718,156,786,5,2086,2176,5043,2441,783,341,347,987,1077,1452,1617,1707,1797,2082,2967,
    4872,4152,14,156,257,892,982,1447,1612,2077,19,156,786,5,1626,2346,2088,1801,5043,2441,783,341,1077,1617,1797,2337,
    2817,2951,3057,3537,24,156,257,336,347,892,982,1072,1612,2332,2722,2812,3052,3442,3532,29,156,786,5,156,786,5] [s544_56] = true := by
  decide +kernel
theorem x544_56 : ExclK d544 s544_56 :=
  runC_sound d544_right p544_right exk0 r544_56

def s544_57 : St := ((0x10638810410018410c304081c0870182408f20c300d1618630e1801871c15820801c30c13c20501c20481,
    0x112e7c000418028e3801040807ce11c1020000083019361c7204100c861c71040001c70c23800003470817,
    0x10f4083021c010ca0c38608030470c182050204068d040c71040245871c21840021870c11820071834483),
    0x40000040000000000000000000000000000000000000000000000000000000000000000000000)
def z544_57 : List (ℕ × ℕ × ℕ × List ℕ × List ℕ) := [(1,1,0,[65,65,119,197,276,306],[23,52,113,203,264,324]),
    (1,1,0,[59,71,228,258,264,282,336],[41,65,203,270,276,288,306])]
set_option maxRecDepth 100000 in
theorem r544_57 : d544.runC (d544.endsC p544 [s544_56] z544_57) [
    1083,721,1511,2246,258,2421,2966,10,2421,2966,10,4053,693,156,786,5,3453,156,786,5,723,9,2346,5043,1811,2441,783,
    357,987,1061,1707,1797,2967,3057,3972,4872,4152,14,156,892,982,1072,3052,3427,3877,3967,4147,4327,622,19,156,786,5,
    4308,881,2086,2246,2966,10,881,1511,2088,961,977,1426,1442,1697,2161,0,2246,2966,10] [s544_57] = true := by
  decide +kernel
theorem x544_57 : ExclK d544 s544_57 :=
  runC_sound d544_right p544_right (exk1 x544_56 exk0) r544_57

def s544_58 : St := ((0x10438830a18010410c386081c0870002408f20c3001161c630e1800871c15820800820c11c20501820400,
    0x112e7c000410028e3801040007ce11c10200000830010208620c180c861873020801c70c31820003470814,
    0x30f4083021c028ea0c38608038670c1820502040285040c71040041870c21840021830801000071c34000),
    0x1000000000000040000000000000000000000000000000000000000000000000000800000000000000000)
def z544_58 : List (ℕ × ℕ × ℕ × List ℕ × List ℕ) := []
set_option maxRecDepth 100000 in
theorem r544_58 : d544.runC (d544.endsC p544 [] z544_58) [
    1683,881,1511,1966,2086,2246,2322,2701,5,2313,2056,2086,2791,10,1593,161,521,626,791,1256,1341,1511,1981,0,693,2246,
    2966,10,3453,626,791,1341,1707,2161,2176,0,3633,521,626,1256,1707,1981,2176,0,513,2246,2966,10,2088,4788,881,977,
    1426,1442,1697,2161,0,1426,1442,1621,1697,2161,0,2996,3423,2253,4611,4503,4068,2966,10,2966,10,2966,10,3866,3956,
    4062,4496,10,2246,2966,10] [s544_58] = true := by
  decide +kernel
theorem x544_58 : ExclK d544 s544_58 :=
  runC_sound d544_right p544_right exk0 r544_58

def s544_59 : St := ((0x63c830a18018410c386081c0870182408f20c300d161c630e1801871c15820801c30c13c20501c20481,
    0x112e7c000408028e3801040807ce11c1020400083019361c720c180c861c73020801c70c33820003470817,
    0x30f4083021c028ea0c38608038670c182050204068d040c71040245871c21840021870c10c20071c34483),
    0x40000000000000000000000000000000000000000000000000000000000000000000000)
def z544_59 : List (ℕ × ℕ × ℕ × List ℕ × List ℕ) := []
set_option maxRecDepth 100000 in
theorem r544_59 : d544.runC (d544.endsC p544 [] z544_59) [
    696,1683,3981,4581,4686,5,1803,2086,2246,2966,10,1083,707,1511,1966,2246,2441,2707,3766,5,2313,1966,2701,3981,4581,
    4686,5,3453,881,2176,2346,2896,3766,3961,0,4698,966,2086,2176,2441,881,1966,2703,1441,1612,2242,4316,10,621,5,2088,
    1051,0,3633,791,1246,1336,1441,0,4608,621,5,4488,881,2441,3423,2816,2896,1441,783,4316,10,4581,4686,5,2246,2966,10,
    881,2176,2441,1966,2703,1441,4581,4686,5,4581,4686,5] [s544_59] = true := by
  decide +kernel
theorem x544_59 : ExclK d544 s544_59 :=
  runC_sound d544_right p544_right exk0 r544_59

def s544_60 : St := ((0x1063c830a18018410c386081c0870182408f20c300d161c630e1801871c15820801c30c13c20501c20481,
    0x112e7c000418028e3801040807ce11c1020400083019361c720c180c861c73020801c70c33820003470817,
    0x30f4083021c028ea0c38608038670c182050204068d040c71040245871c21840021870c11c20071c34483),
    0x40000000000000000000000000000000000000000000000000000000000000000000000)
def z544_60 : List (ℕ × ℕ × ℕ × List ℕ × List ℕ) := []
set_option maxRecDepth 100000 in
theorem r544_60 : d544.runC (d544.endsC p544 [s544_58,s544_59] z544_60) [
    5043,1803,521,626,1256,1346,1621,1991,0,1083,521,617,1706,10,1068,9,3951,2313,1966,2701,3981,4581,4686,5,693,341,10,
    3453,341,10,2088,4788,881,1052,1501,0,1621,2341,2791,881,1052,1501,0,3423,4053,4611,4503,341,10,341,10,341,10,341,
    10,9] [s544_60] = true := by
  decide +kernel
theorem x544_60 : ExclK d544 s544_60 :=
  runC_sound d544_right p544_right (exk1 x544_58 (exk1 x544_59 exk0)) r544_60

def s544_61 : St := ((0x1063c830e1c018411c386081c0870182408f20c300d161c730e1801871c15820801c30c13c20501c20481,
    0x112e7c000418028e3801040807ce11c1020404083019361c720c180c861c73060801c70c33820403470c17,
    0x31f4083021c038ea0c3860803c670c182050204068d040c71040245871c21840021c70c11c20071c34483),
    0x40000000000000000000000000000000000000000000000000000000000000000000000)
def z544_61 : List (ℕ × ℕ × ℕ × List ℕ × List ℕ) := []
set_option maxRecDepth 100000 in
theorem r544_61 : d544.runC (d544.endsC p544 [s544_57,s544_60] z544_61) [
    2223,2056,2791,2088,1426,1442,2161,0,341,10,4083,966,1686,2086,2246,2966,10,4473,966,1686,2086,2246,2966,10,4593,
    3948,1056,1511,1811,2086,2246,5,4833,966,1686,2086,2246,2966,10,2313,1626,1966,2056,2701,2791,366,891,2943,1076,
    1597,2097,2161,2176,0,1076,1597,2097,2161,2176,0,9,9] [s544_61] = true := by
  decide +kernel
theorem x544_61 : ExclK d544 s544_61 :=
  runC_sound d544_right p544_right (exk1 x544_57 (exk1 x544_60 exk0)) r544_61

def s544_62 : St := ((0x30e38010410038a184304081c0870182408f20c300d1618630e1801871c15820800c30c13c20501c20489,
    0x112e7c020c18028e3882060807ce11c1820000001019321c7204100c861c71040001c70c23800003670817,
    0x10f4083021c0104a0c38608010470c18205020c068d040c7b0a0245870c23860021870c11820071834483),
    0x40000000040000000000000000000000000000000000000000000000000000000000000000000)
def z544_62 : List (ℕ × ℕ × ℕ × List ℕ × List ℕ) := []
set_option maxRecDepth 100000 in
theorem r544_62 : d544.runC (d544.endsC p544 [] z544_62) [
    693,51,156,786,5,3453,51,156,786,5,3633,51,156,786,5,723,2058,51,156,786,5,1968,2346,4216,0,3423,51,966,2346,4308,
    156,786,5,2086,2176,2811,1443,1246,0,156,786,5,51,966,2346,2088,1426,4308,156,786,5,1442,2161,0,156,786,5,51,3423,
    783,4136,4143,4331,4346,4856,10,156,5,4221,4251,5,156,786,5] [s544_62] = true := by
  decide +kernel
theorem x544_62 : ExclK d544 s544_62 :=
  runC_sound d544_right p544_right exk0 r544_62

def s544_63 : St := ((0x30e3c810410078a19c304081c0870182408f20c300d161c630e1801871c15820801c30c13c20501c20489,
    0x112e7d020c18028e3882060807ce11c1820404083019361c7204100c861c71040001c70c33800003670817,
    0x11f4083021c010ca0c38608030470c18205021c068d040c7b0a0245871c23860021870c11c20071c34483),
    0x40000000000000000000000000000000000000000000000000000000000000000000000000000)
def z544_63 : List (ℕ × ℕ × ℕ × List ℕ × List ℕ) := []
set_option maxRecDepth 100000 in
theorem r544_63 : d544.runC (d544.endsC p544 [s544_62] z544_63) [
    4083,966,1686,2086,4226,4316,4331,10,4833,966,1686,2086,2246,2966,10,2313,1626,1966,2056,2701,2791,891,963,156,5,
    2086,4226,4316,4331,10,4353,881,2086,2246,2966,10,1083,721,2418,2346,4226,4316,4331,10,4226,4316,4331,10,4053,9,
    4218,881,2086,2246,2966,10,2088,872,1501,0,4308,2246,2966,10,56,881,2441,3423,2816,2896,1441,4878,783,4331,10,3877,
    3966,5,2246,2966,10,2246,2966,10] [s544_63] = true := by
  decide +kernel
theorem x544_63 : ExclK d544 s544_63 :=
  runC_sound d544_right p544_right (exk1 x544_62 exk0) r544_63

def s544_64 : St := ((0x30e38830a18038a18c386001c0870182408f20c300d1618630e1801871c15820800c30c13820501c20489,
    0x112e78020c18028e3882060807ce11c1820000083019321c720c180c861c73020801c70c23020003670817,
    0x30d4083021c028ea0c38608038670c18201020c068d040c7b0a0245870c23860021870c11820071834483),
    0x0)
def z544_64 : List (ℕ × ℕ × ℕ × List ℕ × List ℕ) := []
set_option maxRecDepth 100000 in
theorem r544_64 : d544.runC (d544.endsC p544 [] z544_64) [
    3453,4136,4147,4331,4346,4581,5,723,2058,2346,3961,0,2088,4788,966,1426,1442,1501,1621,1697,2161,0,966,1426,1442,
    1501,1621,1697,2161,0,3423,4878,51,4581,156,786,5,56,5066,783,4331,4346,4581,4686,10,2811,4581,4686,4702,5047,156,
    892,1341,1501,1606,0,4581,4686,4856,4867,4941,10,3423,4878,51,4581,156,786,5,56,783,4331,4346,4581,4686,10,4581,
    4686,4941,2246,2966,10,4581,4686,4856,4867,4941,10] [s544_64] = true := by
  decide +kernel
theorem x544_64 : ExclK d544 s544_64 :=
  runC_sound d544_right p544_right exk0 r544_64

def s544_65 : St := ((0x30e38830a1c078a18c386081c0870182408f20c300d1618630e1801871c15820801c30c13c20501c20489,
    0x112e7d020c18028e3882060807ce11c1820000083019361c720c180c861c73020801c70c23820403670817,
    0x30f4083021c028ea0c3860803c670c18205021c068d040c7b0a0245871c23860021870c11820071834483),
    0x0)
def z544_65 : List (ℕ × ℕ × ℕ × List ℕ × List ℕ) := []
set_option maxRecDepth 100000 in
theorem r544_65 : d544.runC (d544.endsC p544 [s544_64] z544_65) [
    4353,881,2086,2246,2966,10,1083,721,1511,4136,4308,4856,4871,4946,10,2246,1803,2966,10,2441,3981,4581,4686,5,4473,
    966,2086,4226,4316,4331,10,693,4311,881,2441,2716,3451,1966,3438,1246,0,1246,0,3768,3453,881,2176,2441,2896,4216,0,
    2088,1621,2341,2791,5066,5043,881,0,872,1501,0,4136,4308,4856,4871,4946,10,56,881,2441,3423,2816,2896,1441,4878,783,
    4331,10,3861,3966,5,2246,2966,10,2246,2966,10,9] [s544_65] = true := by
  decide +kernel
theorem x544_65 : ExclK d544 s544_65 :=
  runC_sound d544_right p544_right (exk1 x544_64 exk0) r544_65

def s544_66 : St := ((0x30e3c830a1c078a19c386081c0870182408f20c300d161c630e1801871c15820801c70c13c20501c20489,
    0x112e7d020c18028e3882060807ce11c1820404083019361c720c180d861c73020801c70c33820403670817,
    0x31f4083021c028ea0c3860803c670c18205021c068d041c7b0a0245871c23860021870c11c20071c34483),
    0x0)
def z544_66 : List (ℕ × ℕ × ℕ × List ℕ × List ℕ) := []
set_option maxRecDepth 100000 in
theorem r544_66 : d544.runC (d544.endsC p544 [s544_65] z544_66) [
    4083,51,966,1686,2086,4136,4308,156,336,791,892,1071,10,161,791,1811,1966,2332,2707,4147,4216,5,993,721,4611,4788,
    3861,3876,3981,5,1056,1701,2421,2946,4503,3051,5,4226,4316,4331,10,4833,4788,1686,2086,10,1686,2086,2246,2966,10,
    2313,3421,4611,1626,4788,3861,3876,3981,5,891,2086,333,156,5,4226,4316,4331,10,9] [s544_66] = true := by
  decide +kernel
theorem x544_66 : ExclK d544 s544_66 :=
  runC_sound d544_right p544_right (exk1 x544_65 exk0) r544_66

def s544_67 : St := ((0x30e3c830e1c078a19c386081c0870182408f20c300d161c730e1801871c15820801c70c13c20501c20489,
    0x112e7d020c18028e3882060807ce11c1820404083019361c720c180d861c73060801c70c33820403670c17,
    0x31f4083021c038ea0c3860803c670c18205021c068d041c7b0a0245871c23860021c70c11c20071c34483),
    0x0)
def z544_67 : List (ℕ × ℕ × ℕ × List ℕ × List ℕ) := []
set_option maxRecDepth 100000 in
theorem r544_67 : d544.runC (d544.endsC p544 [s544_63,s544_66] z544_67) [
    4593,3948,1056,1626,2086,4226,4316,4331,10,2223,1966,2056,2701,2791,1091,1626,2088,1426,1442,2161,0,4226,4316,4331,
    10,993,721,1056,1701,2316,2421,4053,3051,5,4226,4316,4331,10,9,2223,1966,2056,2701,2791,1091,4788,996,1076,2086,
    2322,3776,4136,4151,5,996,2086,4226,4316,4331,10,9] [s544_67] = true := by
  decide +kernel
theorem x544_67 : ExclK d544 s544_67 :=
  runC_sound d544_right p544_right (exk1 x544_63 (exk1 x544_66 exk0)) r544_67

def s544_68 : St := ((0x30e3c830e1c078e19c386081c08700a0408720c3005061c330e1801870c21820801c70c01c20501e20480,
    0x112e7d020c18028e3883060807ce11c1820404083001361cfa0c1801861c73060800c70c33820400860c10,
    0x31f4083021c038ea0c3860803c670c18205021c00000218730e0245861c23860021c70c11c200f1c3040a),
    0x20000000000000000000000000)
def z544_68 : List (ℕ × ℕ × ℕ × List ℕ × List ℕ) := []
set_option maxRecDepth 100000 in
theorem r544_68 : d544.runC (d544.endsC p544 [s544_55] z544_68) [
    2313,1966,2056,2701,2791,4086,2088,1426,1442,2161,0,1091,4833,156,5,4353,156,5,1068,881,3861,3768,621,5,621,5,3981,
    4068,156,5,156,5,1083,721,4361,3453,691,707,1336,1426,0,3633,707,1246,1336,0,4083,1616,1791,10,2418,3951,3423,4053,
    156,2346,4248,261,891,5,3776,4311,10,511,617,691,707,1966,1981,2056,2071,2161,0,2346,3776,3861,3877,3966,5,4226,
    4308,2966,10,2966,10,9] [s544_68] = true := by
  decide +kernel
theorem x544_68 : ExclK d544 s544_68 :=
  runC_sound d544_right p544_right (exk1 x544_55 exk0) r544_68

def s544_69 : St := ((0x30e3c830e1c078e19c386081c08701a2408f20c380d161c730e1801871c35820801c70c13c20501e20489,
    0x112e7d020c18028e3883060807ce19c1820404083019361cfa0c180d861c73060801c70c33820403e70c17,
    0x31f4083021c038ea0c3860803c670e18205021c068d061c7b0e0245871c23860021c70c11c200f1c3448b),
    0x0)
def z544_69 : List (ℕ × ℕ × ℕ × List ℕ × List ℕ) := []
set_option maxRecDepth 100000 in
theorem r544_69 : d544.runC (d544.endsC p544 [s544_68,s544_61,s544_67] z544_69) [
    2686,1518,9,318,3861,3951,3966,4056,4136,4143,881,1511,2086,2231,2246,2316,10,2086,2231,3771,3876,5,3258,4317,4611,
    4503,1626,2086,4226,4241,10,2086,4226,4241,10,4233,56,5058,881,1511,1811,2086,2441,341,996,1061,10,993,721,1686,
    2231,4611,3423,2941,4323,4503,1701,2421,2966,10,1811,2441,3772,3861,5,1701,2421,2966,10,1701,2421,2946,2966,10,9,9] [s544_69] = true := by
  decide +kernel
theorem x544_69 : ExclK d544 s544_69 :=
  runC_sound d544_right p544_right (exk1 x544_68 (exk1 x544_61 (exk1 x544_67 exk0))) r544_69

def s544_70 : St := ((0x30e3c830e1c078e19c386081c08701a2418f20c380d161c730e1801871c37820801c70c13c20501e30489,
    0x132e7d020c18028e3883060807ce19c1820404083019361cfa0c180d871c73060801c71c33820403e70c17,
    0x31f40830a1c038ea0c3860803c670e18205021c068d061c7b0e0245871c33860061c70c11c200f1c3448b),
    0x0)
def z544_70 : List (ℕ × ℕ × ℕ × List ℕ × List ℕ) := []
set_option maxRecDepth 100000 in
theorem r544_70 : d544.runC (d544.endsC p544 [s544_31,s544_33,s544_69] z544_70) [
    243,3951,4136,3063,516,621,1251,1986,5,2988,516,621,1251,1986,5,3258,516,621,1251,1986,5,1623,516,621,1251,1341,
    1681,1696,1786,1801,0,1803,521,626,1256,1346,1501,1516,1606,0,9,1456,3063,4611,5066,48,516,621,1251,1986,5,318,516,
    621,1251,1986,5,1503,341,521,626,701,971,1256,1346,1426,1991,2161,10,9,9] [s544_70] = true := by
  decide +kernel
theorem x544_70 : ExclK d544 s544_70 :=
  runC_sound d544_right p544_right (exk1 x544_31 (exk1 x544_33 (exk1 x544_69 exk0))) r544_70

def s544_71 : St := ((0x30e3c830e1c078e19c386081c08701a2418f60c380d161c730e1801871c37860801c70c13c20501e30489,
    0x133e7d020c18038e3883060807ce19c1820404083019361cfa0c180d871c73060801c71c33820403e70c17,
    0x31f40830e1c038ea1c3860803c670e18205021c068d061c7b0e0245871c33860061c70c11c200f1c3448b),
    0x0)
def z544_71 : List (ℕ × ℕ × ℕ × List ℕ × List ℕ) := [(1,1,0,[90,204,276,312],[17,228,258,330])]
set_option maxRecDepth 100000 in
theorem r544_71 : d544.runC (d544.endsC p544 [s544_29,s544_70] z544_71) [
    2913,361,2441,3071,4076,4091,321,1621,1711,1518,246,1456,1981,2086,0,886,976,1062,1507,1592,2221,0,1353,361,991,
    1081,3063,3951,4136,4611,5066,243,3776,5,873,3776,3861,3877,3966,5,2688,696,1431,3776,5,1968,3776,5,693,3776,5,4503,
    51,4581,5043,4856,4053,156,257,3427,3877,4147,4687,4957,14,4241,4331,10,3877,3966,5,4226,4346,4308,4062,4151,5,4241,
    10,9,9] [s544_71] = true := by
  decide +kernel
theorem x544_71 : ExclK d544 s544_71 :=
  runC_sound d544_right p544_right (exk1 x544_29 (exk1 x544_70 exk0)) r544_71

def s544_72 : St := ((0x31e3c830e1c078e19c386081c08701a2418f61c380d161c730e1801871c37870c01c70c13c20501e30489,
    0x133e7d020c18078e3d83060807cf19c1820404083019361cfa0c180d871c73060801c71c33820403e70c17,
    0x31f41830e1c038ea1c3870803c670e18305061c068d061c7b0e0245871c33860061c70c11c200f1c3448b),
    0x0)
def z544_72 : List (ℕ × ℕ × ℕ × List ℕ × List ℕ) := []
set_option maxRecDepth 100000 in
theorem r544_72 : d544.runC (d544.endsC p544 [s544_71] z544_72) [
    4983,2721,3441,3456,2221,246,966,1501,1353,781,887,1516,1606,0,1811,2346,3066,3766,3966,0,1233,2221,2311,3776,4136,
    246,881,1501,1788,991,3066,4142,4306,10,1081,2236,2326,5,1323,2221,2311,4311,246,881,1501,1518,1081,3066,3766,3966,
    0,1081,2236,2326,5,2823,361,2346,3066,4251,4356,1711,1801,1788,251,1456,2161,2176,0,976,1066,1507,1592,2221,0,9] [s544_72] = true := by
  decide +kernel
theorem x544_72 : ExclK d544 s544_72 :=
  runC_sound d544_right p544_right (exk1 x544_71 exk0) r544_72

def s544_73 : St := ((0x31e3d830e1c078f19c3860c1c08701a2418f61c380d1e1c730e1801871c37870c01c70c13c20501e30489,
    0x133e7d020c18078e3d83060c07cf19c1820404183019361cfa0c180d8f1c73060801c71c33830403e70c17,
    0x31f41830e1c078fa1c3870803c670e18305061c068d061c7b0e0247871c33860061c70c11c300f1c3448b),
    0x0)
def z544_73 : List (ℕ × ℕ × ℕ × List ℕ × List ℕ) := []
set_option maxRecDepth 100000 in
theorem r544_73 : d544.runC (d544.endsC p544 [s544_72] z544_73) [
    2448,51,156,1456,3756,3861,723,257,1251,2707,3766,5,3771,5,3753,521,626,991,1081,1236,1256,1346,1976,2441,3066,2703,
    782,872,1501,0,246,966,1352,1981,2071,0,4203,516,621,991,1081,1236,1431,2441,3066,1966,2703,782,872,1501,0,246,966,
    1246,1352,1981,2071,0,4803,2816,3446,3461,2221,2311,4136,246,966,1501,2086,1353,781,887,1516,1606,0,1811,2346,3066,
    4142,4306,10,9] [s544_73] = true := by
  decide +kernel
theorem x544_73 : ExclK d544 s544_73 :=
  runC_sound d544_right p544_right (exk1 x544_72 exk0) r544_73

def s544_74 : St := ((0x71e3d870e1c078f1dc3870c1c08701a2438f61c380d1e1c730e1801871c37870c01c78e1bc20501e38489,
    0x133e7d060c18078e3d83060c07cf19c1830404183019361cfe0c180d8f1e7b060c01cf1e33830403e78c17,
    0x71f41830e1c078fa1c3870803c770e18305061c068d061c7f0e02c7871e33870061c70e19c300f1c3468b),
    0x0)
def z544_74 : List (ℕ × ℕ × ℕ × List ℕ × List ℕ) := []
set_option maxRecDepth 100000 in
theorem r544_74 : d544.runC (d544.endsC p544 [s544_73] z544_74) [
    768,4121,4136,4151,4206,4226,4241,4316,4331,10,948,3846,3951,3966,3981,4056,4116,4136,4147,4206,4311,4476,4496,5,
    3843,996,1716,1083,261,5,262,786,5,228,3951,3966,3981,4056,4116,4136,4151,5,3078,3756,3772,3861,3966,5,4113,1091,
    1721,993,356,10,357,1061,10,4713,51,156,246,996,2223,261,0,261,5,5073,56,161,251,341,1091,2313,266,0,356,10,858,
    2686,3756,3861,3423,2221,3771,5,3771,5,9] [s544_74] = true := by
  decide +kernel
theorem x544_74 : ExclK d544 s544_74 :=
  runC_sound d544_right p544_right (exk1 x544_73 exk0) r544_74

def s544_75 : St := ((0x71e3d870e1c078f1dc3870c1c18701a2c38f61c380f1e3c770e1c01871c37870c01c78e1bc30501e38489,
    0x173e7d060c18079f3d83060c07cf1dc1830404183019363cfe0c180d8f3e7b060c03cf1e33830403e78c17,
    0x71f41870e1c078fe1c3870c03c770e1c305061c068f061c7f0e02c7871e338700e3c70e19c300f1c3468b),
    0x0)
def z544_75 : List (ℕ × ℕ × ℕ × List ℕ × List ℕ) := []
set_option maxRecDepth 100000 in
theorem r544_75 : d544.runC (d544.endsC p544 [s544_74] z544_75) [
    603,776,951,2361,3761,3776,3866,4206,4311,966,1511,1626,1686,1707,3877,3966,5,1953,766,946,1501,1591,1681,2221,2236,
    2311,2326,2416,3081,991,1081,1241,5,2538,4211,4226,4317,4476,4496,4581,4692,4836,4856,4871,5,2358,3756,3772,3861,
    3966,5,3168,4206,4226,4317,4476,4496,5,3543,776,951,4076,4091,4251,4356,966,1511,1626,1686,1707,3756,3776,5,2193,
    231,242,766,946,1501,1681,2221,2242,2701,2726,5,9] [s544_75] = true := by
  decide +kernel
theorem x544_75 : ExclK d544 s544_75 :=
  runC_sound d544_right p544_right (exk1 x544_74 exk0) r544_75

def s544_76 : St := ((0x71e3d870e1c078f1dc3870c1c18701a2c38fe1c380f1e3c7f0e1c038f1e3f870c03c78e1bc30501e38689,
    0x1f3e7d060c18079f3d83060c07cf1dc183040418301b3e3cfe0c180f8f3e7b060c03cf9e3b830403e78e1f,
    0x71f43870e1c078fe1c3870c03c770e1c305061c068f0e3c7f0e02c78f1e3b8700e3c78e19c300f1e3c68b),
    0x0)
def z544_76 : List (ℕ × ℕ × ℕ × List ℕ × List ℕ) := []
set_option maxRecDepth 100000 in
theorem r544_76 : d544.runC (d544.endsC p544 [s544_75] z544_76) [
    2928,46,136,156,0,1488,371,521,701,1076,1966,2056,2701,2791,3756,3776,3861,3877,3966,5,1578,516,1966,2701,3756,3772,
    3861,5,1728,321,516,606,617,1056,1791,2226,2246,2257,2686,3427,3751,3776,5,1818,56,521,611,617,791,1526,2316,2421,
    2532,2686,3427,3751,3776,5,1098,606,0,2208,511,1231,1246,1336,1966,1981,2071,2701,2716,2806,5,138,4116,4136,4151,
    4206,4221,4241,4311,4331,10,9] [s544_76] = true := by
  decide +kernel
theorem x544_76 : ExclK d544 s544_76 :=
  runC_sound d544_right p544_right (exk1 x544_75 exk0) r544_76

def z544_77 : List (ℕ × ℕ × ℕ × List ℕ × List ℕ) := []
set_option maxRecDepth 100000 in
theorem r544_77 : d544.runC (d544.endsC p544 [s544_76] z544_77) [
    21,36,126,216,506,591,756,846,1836,3096,3186,3276,3561,3741,4106,4821,5096,1218,46,136,156,766,781,961,981,0,9] [((d544.bs.getD 0 0,d544.bs.getD 1 0,d544.bs.getD 2 0),0)] = true := by
  decide +kernel
theorem x544_77 : ExclK d544 ((d544.bs.getD 0 0,d544.bs.getD 1 0,d544.bs.getD 2 0),0) :=
  runC_sound d544_right p544_right (exk1 x544_76 exk0) r544_77

end MixSeven
end OMA.S_g_gasca_maeztu_7

theorem OMA.solution : OMA.R_g_gasca_maeztu_7_R1_H3_R1_H2_R1_H2_R1_H2_R1.H3 := by
  classical
  intro A B C Q a0 b0 c0 p q r P N d ne x y z pts
  have H : OMA.S_g_gasca_maeztu_7.CarrierNumbers (fun a b c => a*b*c = 1) (fun x y => y*P = x) A B C :=
    ⟨⟨x.1,y.1,z.1⟩,⟨x.2.1,y.2.1,z.2.1⟩,⟨x.2.2,y.2.2,z.2.2⟩⟩
  exact OMA.S_g_gasca_maeztu_7.MixSeven.mix_claim OMA.S_g_gasca_maeztu_7.MixSeven.d544_right
    (OMA.S_g_gasca_maeztu_7.MixSeven.excl_of_start OMA.S_g_gasca_maeztu_7.MixSeven.x544_77) H.plain a0 b0 c0 p q r Q pts