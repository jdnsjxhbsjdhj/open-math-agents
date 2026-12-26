import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1
import Mathlib

/-!
# Gasca-Maeztu for n = 7, step H1 of R1.H3.R1.H2.R1.H2.R1.H2.R1.H4.R1

Three sets of seven numbers other than 0, with four positive numbers each and many solutions of
a*b*c = 1, each defect at most 9. At most three points are on five lines of solutions.

Outline.
* List each set with the positive numbers first, each sign class by absolute value. Two different solutions
  (i, j, m) of the positions with the same signs are not comparable. This bounds the solutions of each number by
  the longest chains in a table of possible cells.
* On a line, the order of a number a and of -1/a give the order of the other two numbers. So the possible sets of
  five solutions on a line are cliques in a table.
* The logarithms of the absolute values satisfy a linear equation for each known solution. Combinations of these
  equations make two different numbers equal, or give further solutions.
* Turning the three sets, and inverting all numbers while exchanging two sets, act on the cells. So after one cell
  of an orbit is excluded, the whole orbit is removed. There are 21 such steps.
* A certificate splits on single cells until the bounds fail, the equations give a contradiction, or no four sets of
  five cells with at most one common cell are left. The checker is proved correct, and the kernel runs it, in 87
  pieces. Each piece is one packed number.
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
def turn (r : ℕ) (t : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  match r with
  | 0 => t | 1 => (t.2.1,t.2.2,t.1) | _ => (t.2.2,t.1,t.2.1)
/-- The sets of four patterns that the counts do not exclude. -/
def rest : List (ℕ × ℕ × ℕ × ℕ) :=
  [(3,4,5,13),(4,5,12,13),(3,4,13,14),(4,12,13,14),(3,4,5,22),(3,4,13,22),(4,5,13,22),(4,12,13,22),(4,13,14,22),
    (12,13,14,22),(4,5,21,22),(4,13,21,22),(13,14,21,22),(3,4,22,23),(4,13,22,23),(12,13,22,23),(4,21,22,23),(13,21,22,23)]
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
/-- The numbers `a i` and `b j` are in a solution. -/
def Has (a b c : ℕ → ℝ) (i j : ℕ) : Prop := ∃ m < 7, a i+b j+c m = 0
/-- The number of solutions with the number `a i`. -/
noncomputable def cnt (a b c : ℕ → ℝ) (i : ℕ) : ℕ := ((range 7).filter (Has a b c i)).card
/-- Three increasing lists of seven numbers with at least three solutions each and small defects. -/
structure SevenEach (a b c : ℕ → ℝ) : Prop where
  ma : ∀ i j, i < j → j < 7 → a i < a j
  mb : ∀ i j, i < j → j < 7 → b i < b j
  mc : ∀ i j, i < j → j < 7 → c i < c j
  ra : (∀ i < 7, 3 ≤ cnt a b c i) ∧ ∑ i ∈ range 7, (6-cnt a b c i) ≤ 9
  rb : (∀ i < 7, 3 ≤ cnt b c a i) ∧ ∑ i ∈ range 7, (6-cnt b c a i) ≤ 9
  rc : (∀ i < 7, 3 ≤ cnt c a b i) ∧ ∑ i ∈ range 7, (6-cnt c a b i) ≤ 9
theorem SevenEach.turn (h : SevenEach a b c) : SevenEach b c a := ⟨h.mb,h.mc,h.ma,h.rb,h.rc,h.ra⟩
theorem lt_of (h : ∀ i j, i < j → j < 7 → a i < a j) {i j : ℕ} (hi : i < 7) (e : a i < a j) : i < j := by
  by_contra n
  rcases Nat.lt_or_eq_of_le (not_lt.mp n) with n | rfl
  · exact absurd (h _ _ n hi) (not_lt.mpr e.le)
  · exact lt_irrefl _ e
theorem le_of (h : ∀ i j, i < j → j < 7 → a i < a j) {i j : ℕ} (hj : j < 7) (e : i ≤ j) : a i ≤ a j := by
  rcases Nat.lt_or_eq_of_le e with n | rfl
  · exact (h _ _ n hj).le
  · exact le_rfl
theorem inj_of (h : ∀ i j, i < j → j < 7 → a i < a j) {i j : ℕ} (hi : i < 7) (hj : j < 7) (e : a i = a j) : i = j := by
  rcases lt_trichotomy i j with n | n | n
  · exact absurd e (h _ _ n hj).ne
  · exact n
  · exact absurd e (h _ _ n hi).ne'
/-- A cell `(i,j,m)` that is a solution. -/
def Sol (a b c : ℕ → ℝ) (t : ℕ × ℕ × ℕ) : Prop :=
  t.1 < 7 ∧ t.2.1 < 7 ∧ t.2.2 < 7 ∧ a t.1+b t.2.1+c t.2.2 = 0
theorem SevenEach.eq_of_le (h : SevenEach a b c) {s t : ℕ × ℕ × ℕ} (hs : Sol a b c s) (ht : Sol a b c t)
    (x : s.1 ≤ t.1) (y : s.2.1 ≤ t.2.1) (z : s.2.2 ≤ t.2.2) : s.1 = t.1 ∧ s.2.1 = t.2.1 ∧ s.2.2 = t.2.2 := by
  obtain ⟨s1,s2,s3,s4⟩ := hs
  obtain ⟨t1,t2,t3,t4⟩ := ht
  have p := le_of h.ma t1 x
  have q := le_of h.mb t2 y
  have r := le_of h.mc t3 z
  exact ⟨inj_of h.ma s1 t1 (by linarith),inj_of h.mb s2 t2 (by linarith),inj_of h.mc s3 t3 (by linarith)⟩
theorem SevenEach.fits (h : SevenEach a b c) {s t : ℕ × ℕ × ℕ} (hs : Sol a b c s) (ht : Sol a b c t) : fit s t = true := by
  by_cases e : s.1 = t.1 ∧ s.2.1 = t.2.1 ∧ s.2.2 = t.2.2
  · simp [AddSeven.fit,e.1,e.2.1,e.2.2]
  · have x : ¬(s.1 ≤ t.1 ∧ s.2.1 ≤ t.2.1 ∧ s.2.2 ≤ t.2.2) := fun n => e (h.eq_of_le hs ht n.1 n.2.1 n.2.2)
    have y : ¬(t.1 ≤ s.1 ∧ t.2.1 ≤ s.2.1 ∧ t.2.2 ≤ s.2.2) := fun n => e (by
      obtain ⟨p,q,r⟩ := h.eq_of_le ht hs n.1 n.2.1 n.2.2; exact ⟨p.symm,q.symm,r.symm⟩)
    simp only [AddSeven.fit,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',
      Nat.beq_eq,Nat.ble_eq,← Bool.not_eq_true]
    exact Or.inr fun n => n.elim (fun k => x ⟨k.1.1,k.1.2,k.2⟩) fun k => y ⟨k.1.1,k.1.2,k.2⟩
/-- `M` contains all solutions. -/
def Good (a b c : ℕ → ℝ) (M : ℕ) : Prop :=
  ∀ i j m, i < 7 → j < 7 → m < 7 → a i+b j+c m = 0 → M.testBit (49*i+7*j+m) = true
theorem Good.land {M N : ℕ} (h : Good a b c M) (k : Good a b c N) : Good a b c (Nat.land M N) := by
  intro i j m hi hj hm e
  change (M &&& N).testBit _ = true
  rw [Nat.testBit_land,h i j m hi hj hm e,k i j m hi hj hm e]; rfl
theorem SevenEach.cnt_le (h : SevenEach a b c) {M i : ℕ} (hM : Good a b c M) (hi : i < 7) : cnt a b c i ≤ row M i := by
  have hs : ∀ j, lab M i j < 128 := fun j => Nat.mod_lt _ (by norm_num)
  have n : ∀ j < 7, ∀ m < 7, a i+b j+c m = 0 → bit (lab M i j) m ≠ 0 := fun j hj m hm e =>
    lab_spec hm (hM i j m hi hj hm e)
  have H := ((((((((Holds.start fun j m => a i+b j+c m = 0).next (hs 6) (n 6 (by omega))).next (hs 5)
    (n 5 (by omega))).next (hs 4) (n 4 (by omega))).next (hs 3) (n 3 (by omega))).next (hs 2) (n 2 (by omega))).next
    (hs 1) (n 1 (by omega))).next (hs 0) (n 0 (by omega))).2 7 le_rfl
  let l : ℕ → ℕ := fun j => if x : Has a b c i j then x.choose else 0
  have hl : ∀ j ∈ (range 7).filter (Has a b c i), l j < 7 ∧ a i+b j+c (l j) = 0 := by
    intro j hj
    have x := (mem_filter.mp hj).2
    simp only [l,dif_pos x]; exact x.choose_spec
  refine H _ l (fun j hj => ⟨Nat.zero_le _,mem_range.mp (mem_filter.mp hj).1,hl j hj⟩) fun j hj k hk e => ?_
  refine lt_of h.mc (hl k hk).1 ?_
  have := h.mb j k e (mem_range.mp (mem_filter.mp hk).1)
  linarith [(hl j hj).2,(hl k hk).2]
theorem okRow_of {f r : ℕ → ℕ} (h : ∀ i < 7, f i ≤ r i) (h3 : ∀ i < 7, 3 ≤ f i)
    (h9 : ∑ i ∈ range 7, (6-f i) ≤ 9) : okRow r = true := by
  simp only [sum_range_succ,sum_range_zero,zero_add] at h9
  have a0 := h 0 (by omega); have a1 := h 1 (by omega); have a2 := h 2 (by omega); have a3 := h 3 (by omega)
  have a4 := h 4 (by omega); have a5 := h 5 (by omega); have a6 := h 6 (by omega)
  have b0 := h3 0 (by omega); have b1 := h3 1 (by omega); have b2 := h3 2 (by omega); have b3 := h3 3 (by omega)
  have b4 := h3 4 (by omega); have b5 := h3 5 (by omega); have b6 := h3 6 (by omega)
  simp only [okRow,Bool.and_eq_true,Nat.ble_eq]
  refine ⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩ <;> omega
theorem SevenEach.ok (h : SevenEach a b c) {M : ℕ} (hM : Good a b c M) : okRow (row M) = true :=
  okRow_of (fun _ hi => h.cnt_le hM hi) h.ra.1 h.ra.2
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
theorem CarrierNumbers.turn {A B C : Finset ℝ} (H : PlainNumbers A B C) : PlainNumbers B C A :=
  ⟨⟨H.seven.2.1,H.seven.2.2,H.seven.1⟩,⟨H.three.2.1,H.three.2.2,H.three.1⟩,⟨H.nine.2.1,H.nine.2.2,H.nine.1⟩⟩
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
/-- All sets of `d` cells in `N` that are pairwise related by `f`, with the cells `acc` added. -/
def cl (f : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ
  | 0, _, d, acc, l => bif Nat.beq d 0 then acc :: l else l
  | n+1, N, d, acc, l => bif Nat.beq d 0 then acc :: l else bif Nat.beq N 0 then l else
      cl f n (Nat.sub N (2^Nat.log2 N)) d acc
        (cl f n (Nat.land (Nat.sub N (2^Nat.log2 N)) (f (Nat.log2 N))) (d-1) (Nat.lor acc (2^Nat.log2 N)) l)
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
open Finset
open scoped Classical
/-- The points `(u,v)` for `A, B, C` become the points `(v/u,1/u)` for `B, C, A`. -/
theorem mul_turn_points {A B C : Finset ℝ} (Q : Finset (ℝ × ℝ))
    (hQ : ∀ p ∈ Q, p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ 5 ≤ ((A ×ˢ B).filter fun t =>
      (∃ c ∈ C, t.1*t.2*c = 1) ∧ t.1*t.2+t.1*p.2+p.1 = 0).card) :
    ∃ R : Finset (ℝ × ℝ), R.card = Q.card ∧ ∀ p ∈ R, p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ 5 ≤ ((B ×ˢ C).filter fun t =>
      (∃ c ∈ A, t.1*t.2*c = 1) ∧ t.1*t.2+t.1*p.2+p.1 = 0).card := by
  refine ⟨Q.image fun p => (p.2*p.1⁻¹,p.1⁻¹),card_image_of_injOn fun p hp q hq e => ?_,fun p hp => ?_⟩
  · have e1 : p.2*p.1⁻¹ = q.2*q.1⁻¹ := congrArg Prod.fst e
    have e2 : p.1⁻¹ = q.1⁻¹ := congrArg Prod.snd e
    rw [e2] at e1
    exact Prod.ext (inv_injective e2) (mul_right_cancel₀ (inv_ne_zero (hQ q (mem_coe.mp hq)).1) e1)
  · obtain ⟨p,hp',rfl⟩ := mem_image.mp hp
    obtain ⟨u,v,w⟩ := hQ p hp'
    refine ⟨mul_ne_zero v (inv_ne_zero u),inv_ne_zero u,w.trans ?_⟩
    refine card_le_card_of_injOn (fun t => (t.2,(t.1*t.2)⁻¹)) (fun t ht => ?_) fun s hs t ht e => ?_
    · obtain ⟨m,⟨c,hc,k⟩,l⟩ := mem_filter.mp (mem_coe.mp ht)
      obtain ⟨m,n⟩ := mem_product.mp m
      have ec : (t.1*t.2)⁻¹ = c := inv_eq_of_mul_eq_one_right k
      have a0 : t.1 ≠ 0 := by intro h; rw [h] at k; simp at k
      have k' : t.2*c*t.1 = 1 := by linear_combination k
      refine mem_coe.mpr (mem_filter.mpr ⟨mem_product.mpr ⟨n,by simp only [ec]; exact hc⟩,⟨t.1,m,?_⟩,?_⟩)
      · simp only [ec]; exact k'
      · simp only [ec]
        have : t.1*p.1*(t.2*c+t.2*p.1⁻¹+p.2*p.1⁻¹) = 0 := by
          have i : p.1*p.1⁻¹ = 1 := mul_inv_cancel₀ u
          linear_combination p.1*k'+(t.1*t.2+t.1*p.2)*i+l
        exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero a0 u)
    · obtain ⟨-,⟨c,-,k⟩,-⟩ := mem_filter.mp (mem_coe.mp hs)
      have e1 : s.2 = t.2 := congrArg Prod.fst e
      have e2 : s.1*s.2 = t.1*t.2 := inv_injective (congrArg Prod.snd e)
      have b0 : s.2 ≠ 0 := by intro h; rw [h] at k; simp at k
      exact Prod.ext (mul_right_cancel₀ b0 (by rw [e2,e1])) e1
theorem MulFor.of_turn {A B C : Finset ℝ} (h : MulFor B C A) : MulFor A B C := fun Q hQ => by
  obtain ⟨R,c,k⟩ := mul_turn_points Q hQ
  rw [← c]; exact h R k
/-- The claim for sets with `s` positive elements. -/
def MulType (s : ℕ × ℕ × ℕ) : Prop := ∀ A B C : Finset ℝ, PlainNumbers A B C → 0 ∉ A → 0 ∉ B → 0 ∉ C →
  (posPart A).card = s.1 → (posPart B).card = s.2.1 → (posPart C).card = s.2.2 → MulFor A B C
theorem MulType.turn {p q r : ℕ} (h : MulType (q,r,p)) : MulType (p,q,r) := fun _ _ _ H hA hB hC e f g =>
  MulFor.of_turn (h _ _ _ H.turn hB hC hA f g e)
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
end MixSeven
namespace MixSeven
open AddSeven Finset
def rho (p i : ℕ) : ℕ := bif Nat.blt i p then p-1-i else p+6-i
theorem rho_a : ∀ p < 8, ∀ i < 7, rho p i < 7 ∧ rho p (rho p i) = i ∧ (rho p i < p ↔ i < p) := by decide +kernel
theorem rho_eq (p i : ℕ) : rho p i = if i < p then p-1-i else p+6-i := by
  unfold rho; by_cases h : i < p
  · rw [if_pos h,show Nat.blt i p = true from Nat.blt_eq.mpr h]; rfl
  · rw [if_neg h,show Nat.blt i p = false by rw [← Bool.not_eq_true,Nat.blt_eq]; exact h]; rfl
theorem rho_b {p i j : ℕ} (hp : p < 8) (hj : j < 7) (e : i < j) (k : j < p ∨ p ≤ i) :
    rho p j < rho p i ∧ (rho p i < p ∨ p ≤ rho p j) := by
  rw [rho_eq,rho_eq]; split_ifs <;> omega
theorem rho_bool (p : ℕ) (hp : p < 8) (i : ℕ) (hi : i < 7) : rho p i < 7 ∧ rho p (rho p i) = i ∧ (rho p i < p ↔ i < p) ∧
    ∀ j < 7, i < j → (j < p ∨ p ≤ i) → rho p j < rho p i ∧ (rho p i < p ∨ p ≤ rho p j) :=
  ⟨(rho_a p hp i hi).1,(rho_a p hp i hi).2.1,(rho_a p hp i hi).2.2,fun _ hj x y => rho_b hp hj x y⟩
open scoped Classical
/-- The inverse numbers, in the order of a list again. -/
noncomputable def rv (p : ℕ) (f : ℕ → ℝ) (i : ℕ) : ℝ := (f (rho p i))⁻¹
variable {p : ℕ} {a b c : ℕ → ℝ}
theorem rv_rho (hp : p < 8) {i : ℕ} (hi : i < 7) (f : ℕ → ℝ) : rv p f (rho p i) = (f i)⁻¹ := by
  rw [rv,(rho_bool p hp i hi).2.1]
theorem Ord.rv (hp : p < 8) (h : Ord p a) : Ord p (rv p a) := by
  refine ⟨fun i hi k => ?_,fun i hi k => ?_,fun i j e hj k => ?_⟩
  · obtain ⟨x,-,y,-⟩ := rho_bool p hp i hi
    exact inv_pos.mpr (h.pos _ x (y.mpr k))
  · obtain ⟨x,-,y,-⟩ := rho_bool p hp i hi
    exact inv_lt_zero.mpr (h.neg _ x (by by_contra n; have := y.mp (by omega); omega))
  · obtain ⟨x,-,-,y⟩ := rho_bool p hp i (e.trans hj)
    obtain ⟨u,w⟩ := y j hj e k
    have x' := (rho_bool p hp j hj).1
    change |(a _)⁻¹| < |(a _)⁻¹|
    rw [abs_inv,abs_inv]
    exact inv_strictAnti₀ (abs_pos.mpr (h.ne x')) (h.mono _ _ u x w)
/-- One set is reversed, the other two are also exchanged: no row has fewer solutions. -/
theorem cnt_rv {x y z : ℕ → ℝ} (hp : p < 8) (hz : Ord p y) (i : ℕ) :
    cntM x y z (rho p i) ≤ cntM (rv p x) (rv p z) (rv p y) i := by
  have g : ∀ j, ∃ m, HasM x y z (rho p i) j → m < 7 ∧ x (rho p i)*y j*z m = 1 := fun j => by
    by_cases k : HasM x y z (rho p i) j
    · obtain ⟨m,u,w⟩ := k; exact ⟨m,fun _ => ⟨u,w⟩⟩
    · exact ⟨0,fun n => absurd n k⟩
  choose m hm using g
  refine card_le_card_of_injOn (fun j => rho p (m j)) (fun j hj => ?_) fun j hj j' hj' e => ?_
  · obtain ⟨u,w⟩ := mem_filter.mp (mem_coe.mp hj)
    have u := mem_range.mp u
    obtain ⟨s,t⟩ := hm j w
    refine mem_coe.mpr (mem_filter.mpr ⟨mem_range.mpr (rho_bool p hp _ s).1,rho p j,(rho_bool p hp _ u).1,?_⟩)
    rw [rv_rho hp s,rv_rho hp u,rv,← mul_inv,← mul_inv,show x (rho p i)*z (m j)*y j = 1 by linear_combination t,inv_one]
  · obtain ⟨u,w⟩ := mem_filter.mp (mem_coe.mp hj)
    obtain ⟨u',w'⟩ := mem_filter.mp (mem_coe.mp hj')
    obtain ⟨s,t⟩ := hm j w
    obtain ⟨s',t'⟩ := hm j' w'
    have e : m j = m j' := by
      have := congrArg (rho p) e
      rwa [(rho_bool p hp _ s).2.1,(rho_bool p hp _ s').2.1] at this
    rw [← e] at t'
    have n : x (rho p i)*z (m j) ≠ 0 := fun k => by
      have : x (rho p i)*z (m j)*y j = 1 := by linear_combination t
      rw [k,zero_mul] at this; exact zero_ne_one this
    exact hz.inj (mem_range.mp u) (mem_range.mp u') (mul_left_cancel₀ n (by linear_combination t-t'))
theorem row_rv {x y z : ℕ → ℝ} (hp : p < 8) (hz : Ord p y)
    (h : (∀ i < 7, 3 ≤ cntM x y z i) ∧ ∑ i ∈ range 7, (6-cntM x y z i) ≤ 9) :
    (∀ i < 7, 3 ≤ cntM (rv p x) (rv p z) (rv p y) i) ∧ ∑ i ∈ range 7, (6-cntM (rv p x) (rv p z) (rv p y) i) ≤ 9 := by
  refine ⟨fun i hi => (h.1 _ (rho_bool p hp i hi).1).trans (cnt_rv hp hz i),?_⟩
  refine (sum_le_sum fun i _ => Nat.sub_le_sub_left (cnt_rv hp hz i) 6).trans (le_trans (le_of_eq ?_) h.2)
  exact sum_nbij' (rho p) (rho p) (fun i hi => mem_range.mpr (rho_bool p hp i (mem_range.mp hi)).1)
    (fun i hi => mem_range.mpr (rho_bool p hp i (mem_range.mp hi)).1) (fun i hi => (rho_bool p hp i (mem_range.mp hi)).2.1)
    (fun i hi => (rho_bool p hp i (mem_range.mp hi)).2.1) fun i _ => rfl
theorem Mix.rv (hp : p < 8) (h : Mix p p p a b c) : Mix p p p (rv p a) (rv p c) (rv p b) :=
  ⟨h.oa.rv hp,h.oc.rv hp,h.ob.rv hp,row_rv hp h.ob h.ra,row_rv hp h.oa h.rc,row_rv hp h.oc h.rb⟩
def cellT (n : ℕ) : ℕ := 49*(n/7%7)+7*(n%7)+n/49
def cellR (p n : ℕ) : ℕ := 49*rho p (n/49)+7*rho p (n%7)+rho p (n/7%7)
theorem cellT_parts {n : ℕ} (hn : n < 343) : cellT n < 343 ∧ cellT n/49 = n/7%7 ∧ cellT n/7%7 = n%7 ∧ cellT n%7 = n/49 := by
  obtain ⟨x,y,z⟩ := cell_parts (i := n/7%7) (show n%7 < 7 by omega) (show n/49 < 7 by omega)
  exact ⟨by unfold cellT; omega,x,y,z⟩
theorem cellR_parts (hp : p < 8) {n : ℕ} (hn : n < 343) : cellR p n < 343 ∧ cellR p n/49 = rho p (n/49) ∧
    cellR p n/7%7 = rho p (n%7) ∧ cellR p n%7 = rho p (n/7%7) := by
  have x := (rho_bool p hp (n/49) (by omega)).1
  have y := (rho_bool p hp (n%7) (by omega)).1
  have z := (rho_bool p hp (n/7%7) (by omega)).1
  unfold cellR; omega
theorem cellR_two (hp : p < 8) {n : ℕ} (hn : n < 343) : cellR p (cellR p n) = n := by
  obtain ⟨-,x,y,z⟩ := cellR_parts hp hn
  rw [cellR,x,y,z,(rho_bool p hp (n/49) (by omega)).2.1,(rho_bool p hp (n%7) (by omega)).2.1,
    (rho_bool p hp (n/7%7) (by omega)).2.1]
  omega
theorem cellT_three {n : ℕ} (hn : n < 343) : cellT (cellT (cellT n)) = n := by
  obtain ⟨x,y,z,w⟩ := cellT_parts hn
  obtain ⟨x',y',z',w'⟩ := cellT_parts x
  rw [cellT,y',z',w',z,w,y]; omega
theorem sol_turn {n : ℕ} (hn : n < 343) : SolN b c a (cellT n) ↔ SolN a b c n := by
  obtain ⟨x,y,z,w⟩ := cellT_parts hn
  unfold SolN; rw [y,z,w]
  exact ⟨fun k => ⟨hn,by linear_combination k.2⟩,fun k => ⟨x,by linear_combination k.2⟩⟩
theorem sol_rv (hp : p < 8) {n : ℕ} (h : SolN a b c n) : SolN (rv p a) (rv p c) (rv p b) (cellR p n) := by
  obtain ⟨hn,e⟩ := h
  obtain ⟨x,y,z,w⟩ := cellR_parts hp hn
  refine ⟨x,?_⟩
  rw [y,z,w,rv_rho hp (by omega),rv_rho hp (by omega),rv_rho hp (by omega),← mul_inv,← mul_inv,
    show a (n/49)*c (n%7)*b (n/7%7) = 1 by linear_combination e,inv_one]
theorem Four.turn (F : Four a b c) : Four b c a := by
  obtain ⟨T,cT,h⟩ := F
  refine ⟨T.image fun t => (t.2*t.1⁻¹,t.1⁻¹),?_,fun s hs => ?_⟩
  · rw [card_image_of_injOn fun s hs t ht e => ?_,cT]
    have e1 : s.2*s.1⁻¹ = t.2*t.1⁻¹ := congrArg Prod.fst e
    have e2 : s.1⁻¹ = t.1⁻¹ := congrArg Prod.snd e
    rw [e2] at e1
    exact Prod.ext (inv_injective e2) (mul_right_cancel₀ (inv_ne_zero (h t (mem_coe.mp ht)).1) e1)
  · obtain ⟨t,ht,rfl⟩ := mem_image.mp hs
    obtain ⟨u,v,w⟩ := h t ht
    refine ⟨mul_ne_zero v (inv_ne_zero u),inv_ne_zero u,w.trans (card_le_card_of_injOn cellT (fun n hn => ?_) ?_)⟩
    · obtain ⟨m,o,l⟩ := mem_filter.mp (mem_coe.mp hn)
      have m := mem_range.mp m
      obtain ⟨x,y,z,w⟩ := cellT_parts m
      refine mem_coe.mpr (mem_filter.mpr ⟨mem_range.mpr x,?_⟩)
      simp only [OnL]; rw [y,z,w]
      refine ⟨by linear_combination o,?_⟩
      have a0 : a (n/49) ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul_eq_one o)
      have i : t.1*t.1⁻¹ = 1 := mul_inv_cancel₀ u
      have : a (n/49)*t.1*(b (n/7%7)*c (n%7)+b (n/7%7)*t.1⁻¹+t.2*t.1⁻¹) = 0 := by
        linear_combination t.1*o+(a (n/49)*b (n/7%7)+a (n/49)*t.2)*i+l
      exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero a0 u)
    · intro n hn m hm e
      rw [← cellT_three (mem_range.mp (mem_filter.mp (mem_coe.mp hn)).1),
        ← cellT_three (mem_range.mp (mem_filter.mp (mem_coe.mp hm)).1),e]
theorem Four.rv (hp : p < 8) (F : Four a b c) : Four (rv p a) (rv p c) (rv p b) := by
  obtain ⟨T,cT,h⟩ := F
  refine ⟨T.image Prod.swap,?_,fun s hs => ?_⟩
  · rw [card_image_of_injective _ Prod.swap_injective,cT]
  · obtain ⟨t,ht,rfl⟩ := mem_image.mp hs
    obtain ⟨u,v,w⟩ := h t ht
    refine ⟨v,u,w.trans (card_le_card_of_injOn (cellR p) (fun n hn => ?_) ?_)⟩
    · obtain ⟨m,o,l⟩ := mem_filter.mp (mem_coe.mp hn)
      have m := mem_range.mp m
      have k := sol_rv hp ⟨m,o⟩
      obtain ⟨x,y,z,-⟩ := cellR_parts hp m
      refine mem_coe.mpr (mem_filter.mpr ⟨mem_range.mpr x,k.2,?_⟩)
      rw [y,z,rv_rho hp (by omega),rv_rho hp (by omega)]
      have a0 : a (n/49) ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul_eq_one o)
      have c1 : (c (n%7))⁻¹ = a (n/49)*b (n/7%7) := inv_eq_of_mul_eq_one_left o
      have i : a (n/49)*(a (n/49))⁻¹ = 1 := mul_inv_cancel₀ a0
      rw [c1]
      change (a (n/49))⁻¹*(a (n/49)*b (n/7%7))+(a (n/49))⁻¹*t.1+t.2 = 0
      linear_combination (a (n/49))⁻¹*l-t.2*i
    · intro n hn m hm e
      rw [← cellR_two hp (mem_range.mp (mem_filter.mp (mem_coe.mp hn)).1),
        ← cellR_two hp (mem_range.mp (mem_filter.mp (mem_coe.mp hm)).1),e]
def symB (p A : ℕ) : Bool := Nat.blt A (2^343) && (List.range 343).all fun n => !A.testBit n ||
  (A.testBit (cellT n) && A.testBit (cellR p n))
def orbL (p n : ℕ) : List ℕ := [n,cellT n,cellT (cellT n),cellR p n,cellT (cellR p n),cellT (cellT (cellR p n))]
/-- `B` has all cells of `A` that are not in the orbit of `n`. -/
def delB (p A B n : ℕ) : Bool := (List.range 343).all fun k => !A.testBit k || (B.testBit k || (orbL p n).any (Nat.beq k))
/-- A configuration with all solutions in `A`. -/
def Cfg (p A : ℕ) (a b c : ℕ → ℝ) : Prop := Mix p p p a b c ∧ Four a b c ∧ ∀ n, SolN a b c n → A.testBit n = true
theorem symB_mem {A n : ℕ} (s : symB p A = true) (hn : n < 343) (h : A.testBit n = true) :
    A.testBit (cellT n) = true ∧ A.testBit (cellR p n) = true := by
  rw [symB,Bool.and_eq_true] at s
  have := List.all_eq_true.mp s.2 n (List.mem_range.mpr hn)
  rwa [h,Bool.not_true,Bool.false_or,Bool.and_eq_true] at this
theorem Cfg.turn {A : ℕ} (s : symB p A = true) (h : Cfg p A a b c) : Cfg p A b c a := by
  refine ⟨h.1.turn,h.2.1.turn,fun n k => ?_⟩
  have hn := k.1
  have x := (cellT_parts hn).1
  have k1 := (sol_turn hn).mpr k
  have k2 := (sol_turn x).mpr k1
  rw [← cellT_three hn]
  have y : A.testBit (cellT (cellT n)) = true := h.2.2 _ k2
  exact (symB_mem s k2.1 y).1
theorem Cfg.rv {A : ℕ} (hp : p < 8) (s : symB p A = true) (h : Cfg p A a b c) : Cfg p A (rv p a) (rv p c) (rv p b) := by
  refine ⟨h.1.rv hp,h.2.1.rv hp,fun n k => ?_⟩
  have hn := k.1
  obtain ⟨x,y,z,w⟩ := cellR_parts hp hn
  have q : SolN a b c (cellR p n) := by
    refine ⟨x,?_⟩
    rw [y,z,w]
    have e := k.2
    simp only [MixSeven.rv] at e
    rw [← mul_inv,← mul_inv,inv_eq_one] at e
    linear_combination e
  rw [← cellR_two hp hn]; exact (symB_mem s x (h.2.2 _ q)).2
theorem cfg_good {A : ℕ} (s : symB p A = true) (h : Cfg p A a b c) : GoodT a b c (A,A,A) := by
  have g : ∀ {a b c}, Cfg p A a b c → GoodM a b c A := fun {a b c} h i j m hi hj hm e => by
    obtain ⟨p1,p2,p3⟩ := cell_parts (i := i) hj hm
    exact h.2.2 _ ⟨by omega,by rw [p1,p2,p3]; exact e⟩
  have l := s
  rw [symB,Bool.and_eq_true] at l
  exact ⟨Nat.blt_eq.mp l.1,g h,g (h.turn s),g ((h.turn s).turn s)⟩
/-- A symmetric table is excluded. -/
def ExclS (p A : ℕ) : Prop := ∀ a b c, ¬Cfg p A a b c
/-- **One cell of an orbit is enough.** -/
theorem orb_step {D : Dat} (R : D.Right) (e : D.p = p ∧ D.q = p ∧ D.r = p) (hp : p < 8) {A B n : ℕ} {S : St}
    (s : symB p A = true) (hn : n < 343) (t : D.yesK (n/49) (n/7%7) (n%7) ((A,A,A),0) = S) (x : ExclK D S)
    (d : delB p A B n = true) (y : ExclS p B) : ExclS p A := by
  have hit : ∀ a b c, Cfg p A a b c → ¬SolN a b c n := fun a b c h k => by
    subst t
    have m : Mix D.p D.q D.r a b c := by rw [e.1,e.2.1,e.2.2]; exact h.1
    refine x a b c m h.2.1 ⟨yes_good R m (cfg_good s h) (by omega) (by omega) (by omega) k.2,fun q hq => ?_⟩
    change (0 ||| 2^(49*(n/49)+7*(n/7%7)+n%7)).testBit q = true at hq
    rw [Nat.zero_or,Nat.testBit_two_pow,decide_eq_true_eq] at hq
    rw [← hq,show 49*(n/49)+7*(n/7%7)+n%7 = n by omega]; exact k
  intro a b c h
  refine y a b c ⟨h.1,h.2.1,fun k hk => ?_⟩
  have z := List.all_eq_true.mp d k (List.mem_range.mpr hk.1)
  rw [h.2.2 k hk,Bool.not_true,Bool.false_or,Bool.or_eq_true] at z
  refine z.resolve_right fun z => ?_
  have h1 := h.turn s
  have h2 := h1.turn s
  have n1 := (cellT_parts hn).1
  have r0 := (cellR_parts hp hn).1
  have r1 := (cellT_parts r0).1
  have rr : ∀ {a b c}, Cfg p A a b c → ¬SolN a b c (cellR p n) := fun {a b c} h k => by
    have := sol_rv hp k
    rw [cellR_two hp hn] at this
    exact hit _ _ _ (h.rv hp s) this
  simp only [orbL,List.any_cons,List.any_nil,Bool.or_false,Bool.or_eq_true,Nat.beq_eq] at z
  rcases z with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hit _ _ _ h hk
  · exact hit _ _ _ h2 ((sol_turn hn).mp hk)
  · exact hit _ _ _ h1 ((sol_turn hn).mp ((sol_turn n1).mp hk))
  · exact rr h hk
  · exact rr h2 ((sol_turn r0).mp hk)
  · exact rr h1 ((sol_turn r0).mp ((sol_turn r1).mp hk))
/-- The last table: a row has too few solutions. -/
theorem orb_end {D : Dat} (R : D.Right) (e : D.p = p ∧ D.q = p ∧ D.r = p) {A o : ℕ} (s : symB p A = true) (ho : o < 3)
    (x : D.ok o (A,A,A) = false) : ExclS p A := fun a b c h => by
  have m : Mix D.p D.q D.r a b c := by rw [e.1,e.2.1,e.2.2]; exact h.1
  have := ok_of R m (cfg_good s h) ho
  rw [x] at this; exact Bool.noConfusion this
/-- From the first symmetric table to the first state. -/
theorem excl_of_sym {D : Dat} (e : D.p = p ∧ D.q = p ∧ D.r = p) {A : ℕ}
    (t : (D.bs.getD 0 0,D.bs.getD 1 0,D.bs.getD 2 0) = (A,A,A)) (x : ExclS p A) :
    Excl D (D.bs.getD 0 0,D.bs.getD 1 0,D.bs.getD 2 0) := fun a b c m F g => by
  rw [e.1,e.2.1,e.2.2] at m
  rw [t] at g
  refine x a b c ⟨m,F,fun n k => ?_⟩
  have hn := k.1
  have := g.2.1 (n/49) (n/7%7) (n%7) (by omega) (by omega) (by omega) k.2
  rwa [show 49*(n/49)+7*(n/7%7)+n%7 = n by omega] at this
end MixSeven
namespace MixSeven
open AddSeven Finset
open scoped Classical
/-- The first `n` tokens of `L`. -/
def dec : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n+1, L => frc (Nat.land L 16383) fun t => frc (Nat.shiftRight L 14) fun L => t :: dec n L
/-- The first `n` cells of `L`, with 9 bits each. -/
def decC : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n+1, L => frc (Nat.land L 511) fun t => frc (Nat.shiftRight L 9) fun L => t :: decC n L
/-- The relation at the start of `L`: 5 bits for `m`, `x`, the numbers of cells in `P` and `N`, 9 bits for `y`. -/
def relQ (L : ℕ) : ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  frc (Nat.land L 31) fun m => frc (Nat.land (Nat.shiftRight L 5) 31) fun x =>
  frc (Nat.land (Nat.shiftRight L 10) 31) fun p => frc (Nat.land (Nat.shiftRight L 15) 31) fun n =>
  frc (Nat.land (Nat.shiftRight L 20) 511) fun y => frc (Nat.shiftRight L 29) fun R =>
    (m,x,y,decC p R,decC n (Nat.shiftRight R (Nat.mul 9 p)))
/-- `T` has the positions in `Q`, with 20 bits each. -/
def Dat.endsQ (D : Dat) (P : Pack) (Q T : ℕ) (G : List St) (k : ℕ) (S : St) : Bool :=
  match k with
  | 0 => finF P S.1.1
  | 1 => G.any (sameK S)
  | k+2 => D.certC S (relQ (Nat.shiftRight Q (Nat.land (Nat.shiftRight T (Nat.mul 20 k)) 1048575)))
/-- **An accepted packed certificate excludes its state.** -/
theorem runQ_sound {D : Dat} (R : D.Right) {P : Pack} (W : P.Right D) (Q T : ℕ) {G : List St}
    (hG : ∀ g ∈ G, ExclK D g) (n L : ℕ) {S : St} (h : D.runC (D.endsQ P Q T G) (dec n L) [S] = true) : ExclK D S := by
  refine runK_sound R (E := D.endsQ P Q T G) (fun k S y => ?_) (runC_eq R _ _ [S] ▸ h)
  match k, y with
  | 0, y => exact endsK_sound R W (Z := []) hG 0 S y
  | 1, y => exact endsK_sound R W (Z := []) hG 1 S y
  | k+2, y => exact endsK_sound R W (Z := [_]) hG 2 S (certC_imp y)
end MixSeven
namespace MixSeven
open AddSeven
def d444 : Dat := ⟨4,4,4,
  [0x3ffffffc00001ffffffe00000ffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
    0x7ffffc0000003ffffe0000001fffff0000000fffffffffffffffffffffffffffffffffffffffffffffffff,
    0x7ffffffffffffffffffffffffffffffffffff000007ffffff800003ffffffc00001ffffffe00000fffffff,
    0x7fffffffffffffffffffffffffffffffffffffffff80000007ffffc0000003ffffe0000001fffff0000000,
    0x3ffffffc00001ffffffe00000ffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
    0x7ffffc0000003ffffe0000001fffff0000000fffffffffffffffffffffffffffffffffffffffffffffffff,
    0x7ffffffffffffffffffffffffffffffffffff000007ffffff800003ffffffc00001ffffffe00000fffffff,
    0x7fffffffffffffffffffffffffffffffffffffffff80000007ffffc0000003ffffe0000001fffff0000000,
    0x3ffffffc00001ffffffe00000ffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
    0x7ffffc0000003ffffe0000001fffff0000000fffffffffffffffffffffffffffffffffffffffffffffffff,
    0x7ffffffffffffffffffffffffffffffffffff000007ffffff800003ffffffc00001ffffffe00000fffffff,
    0x7fffffffffffffffffffffffffffffffffffffffff80000007ffffc0000003ffffe0000001fffff0000000],
  [0x7ffffc0000003ffffe0000001fffff0000000fffff80000007ffffc0000003ffffe0000001fffff0000000,
    0x3ffffffc00001ffffffe00000fffffff000007ffffff800003ffffffc00001ffffffe00000fffffff,
    0x7ffffc0000003ffffe0000001fffff0000000fffff80000007ffffc0000003ffffe0000001fffff0000000,
    0x3ffffffc00001ffffffe00000fffffff000007ffffff800003ffffffc00001ffffffe00000fffffff,
    0x7ffffc0000003ffffe0000001fffff0000000fffff80000007ffffc0000003ffffe0000001fffff0000000,
    0x3ffffffc00001ffffffe00000fffffff000007ffffff800003ffffffc00001ffffffe00000fffffff],
  [0xf1e3f870e1c078f1fc3870e03c78fe1c3870e1c380f1e3c7f0e1c078f1e3f870e03c78f1fc38701e3c78f,
    0xf1e3f870e1c078f1fc3870e03c78fe1c3870e1c380f1e3c7f0e1c078f1e3f870e03c78f1fc38701e3c78f,
    0xf1e3f870e1c078f1fc3870e03c78fe1c3870e1c380f1e3c7f0e1c078f1e3f870e03c78f1fc38701e3c78f],
  [0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe000000000000,
    0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc000000000000000000000000,
    0x7ffffffffffffffffffffffffffffffffffffffffffffffff8000000000000000000000000000000000000,
    0x7ffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000,
    0x0,
    0x1ffffffffffff0000000000000000000000000000000000000000000000000,
    0x3ffffffffffffffffffffffff0000000000000000000000000000000000000000000000000,
    0x0,
    0x1ffffffffffff,
    0x3ffffffffffffffffffffffff,
    0x7ffffffffffffffffffffffffffffffffffff,
    0x7fffffffffffffffffffffffe000000000000fffffffffffffffffffffffffffffffffffffffffffffffff,
    0x7fffffffffffc000000000000000000000000fffffffffffffffffffffffffffffffffffffffffffffffff,
    0xfffffffffffffffffffffffffffffffffffffffffffffffff,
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
    0xffffffffffffffffffffffffffffffffffffe000000000000,
    0xffffffffffffffffffffffffc000000000000000000000000,
    0xffffffffffff8000000000000000000000000000000000000,
    0x0,
    0xfffffffffffffffffffffffffffffffffffffffffffffffff,
    0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
    0x3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
    0x7ffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000,
    0x7ffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000001ffffffffffff,
    0x7ffffffffffffffffffffffffffffffffffff0000000000000000000000003ffffffffffffffffffffffff,
    0x7ffffffffffffffffffffffffffffffffffff0000000000007ffffffffffffffffffffffffffffffffffff,
    0x7fffffffffffffffffffffffe0000000000000000000000000000000000000000000000000000000000000,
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
theorem d444_right : d444.Right := by
  refine ⟨?_,?_,?_,?_,by decide⟩ <;> decide +kernel
def p444 : Pack := ⟨0x7fffffffffe03ffffffffff00000000000000000000000000000000000000000000000000000000000000001ffffffffc000ffffffffffc0000000000fe00000000007f00000000003f80000000000000000000000000007ffffff800003ffffffffff000000001fff800000000fffc000000007ffe0000000000000000000000000000000000000000000007ffffc07fffffffffe03ffffffffff01ffffffffff80fffff800000000000000001fc0000000000fe00000fffff8001ffffffffc000ffffffffe0007ffffffff0003fff000000000000000003fff000000001fff8001fffff000007ffffff800003ffffffc00001ffffffe00000fe000000000000000007ffffc0000003ffffe03ffffe0000001fffff0000000fffff80000007ffffc000000000000000000000000000000001ffffffffff80000000000000000000000000000000000000000000000007f000000000000000000000000007fffffffffe00000000007f00000000003f80000000001fc0000000000fffc00000000000000000000000001ffffffffff800000000fffc000000007ffe000000003fff000000001fffff01fffff0000000000000000000000003ffffe03ffffffffff01ffffffffff80ffffffffffc07fffffffffe0007ffe000000000000000007f000007ffffc000ffffffffe0007ffffffff0003ffffffff8001ffffffffc00001fc00000000000000000fffc000fffff800003ffffffc00001ffffffe00000fffffff000007ffffff8000000000000000000000001fffff01fffff0000000fffff80000007ffffc0000003ffffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003f80000000001fc00000000000000000000007f00000000003f80000000001fc0000000000fe00000000007ffe000000003fff000000000000000000000fffc000000007ffe000000003fff000000001fff800000000fffff80ffffffffffc07ffffc000000000001fffff01ffffffffff80ffffffffffc07fffffffffe03ffffffffff0003ffffffff8001fff8000000000003ffffe0007ffffffff0003ffffffff8001ffffffffc000ffffffffe00000fffffff000007f0000000000007ffffc00001ffffffe00000fffffff000007ffffff800003ffffffc0000003ffffe0000000000000000000fffff80000007ffffc0000003ffffe0000001fffff000000001ffffffffff80ffffffffffc07fffffffffe00000000000000000000000000000000000000000000000000007ffffffff0003ffffffff8001ffffffffc000000000001fc0000000000fe00000000007f0000000000000001ffffffe00000fffffff000007ffffff8000000000003fff000000001fff800000000fffc0000000000000000000000000000000000000000000000000000000007ffffc07fffffffffe03ffffffffff01fffff000007f00000000003f80000000001fc00000000000000000fffff8001ffffffffc000ffffffffe0007ffe00000fffc000000007ffe000000003fff0000000000000001fffff000007ffffff800003ffffffc00001fc00001fffff0000000fffff80000007ffffc00000000000003ffffe0000001fffff0000000fffff800000000ffffffffffc07fffffffffe03ffffffffff01ffffffffff80000000000000000000000000000000000000003ffffffff8001ffffffffc000ffffffffe0007ffffffff0000000000007f00000000003f8000000000000000fffffff000007ffffff800003ffffffc00001ffffffe000000000000fffc000000007ffe0000000000000000000000000000000000000000000000000000000000000000000001fffff01ffffffffff80fffff800003f80000000001fc0000000000fe00000000007f000000000000000003ffffe0007ffffffff0003fff000007ffe000000003fff000000001fff800000000fffc0000000000000007ffffc00001ffffffe00000fe00000fffff80000007ffffc0000003ffffe0000001fffff00000000000000fffff80000007ffffc000000007fffffffffe03ffffffffff01ffffffffff80ffffffffffc07fffffffffe0000000000000000000000000001ffffffffc000ffffffffe0007ffffffff0003ffffffff8001ffffffffc000000000001fc0000000000000007ffffff800003ffffffc00001ffffffe00000fffffff000007ffffff8000000000003fff00000000000000000000000000000000000000000000000000000000000000000000000000000000007ffffc07ffffc00001fc0000000000fe00000000007f00000000003f80000000001fc00000000000000000fffff8001fff800003fff000000001fff800000000fffc000000007ffe000000003fff0000000000000001fffff000007f000007ffffc0000003ffffe0000001fffff0000000fffff80000007ffffc00000000000003ffffe000000003ffffffffff01ffffffffff80ffffffffffc07fffffffffe03ffffffffff01ffffffffff8000000000000000ffffffffe0007ffffffff0003ffffffff8001ffffffffc000ffffffffe0007ffffffff000000000000000003ffffffc00001ffffffe00000fffffff000007ffffff800003ffffffc00001ffffffe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fe00000000007f00000000003f80000000001fc0000000000fe00000000007f00000000000000000000001fff800000000fffc000000007ffe000000003fff000000001fff800000000fffc000000000000000000003ffffe0000001fffff0000000fffff80000007ffffc0000003ffffe0000001fffff00000000000000,
  0x1ffffffffff80ffffffffffc07fffffffffe03ffffffffff0000000000007f00000000003f800000000000007ffffffff0003ffffffff8001ffffffffc000ffffffffe000000000000fffc000000007ffe00000000000001ffffffe00000fffffff000007ffffff800003ffffffc000000000001fffff01ffffffffff80fffff80000000000000000000000000000000000000000000000000000000000003ffffe0007ffffffff0003fff000007f00000000003f80000000001fc0000000000fe000000000000000007ffffc00001ffffffe00000fe00000fffc000000007ffe000000003fff000000001fff8000000000000000fffff80000007ffffc000000000001fffff0000000fffff80000007ffffc0000003ffffe0007fffffffffe00000000000000000000000000ffffffffffc07fffffffffe03ffffffffff01ffffffffff8001ffffffffc000000000001fc00000000000003ffffffff8001ffffffffc000ffffffffe0007ffffffff000007ffffff8000000000003fff00000000000000fffffff000007ffffff800003ffffffc00001ffffffe0000000000000000000000007ffffc07ffffc000000000000000000000000000000000000000000000000000001fc00000000000000000fffff8001fff800003f80000000001fc0000000000fe00000000007f00000000003fff0000000000000001fffff000007f000007ffe000000003fff000000001fff800000000fffc000000007ffffc00000000000003ffffe000000000000fffff80000007ffffc0000003ffffe0000001fffff0003ffffffffff01ffffffffff800000000000007fffffffffe03ffffffffff01ffffffffff80ffffffffffc000ffffffffe0007ffffffff0000000000000001ffffffffc000ffffffffe0007ffffffff0003ffffffff800003ffffffc00001ffffffe000000000000000007ffffff800003ffffffc00001ffffffe00000fffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fe00000000007f00000000000000000000001fc0000000000fe00000000007f00000000003f80000000001fff800000000fffc000000000000000000003fff000000001fff800000000fffc000000007ffe000000003ffffe0000001fffff00000000000000000007ffffc0000003ffffe0000001fffff0000000fffff80000000000000000000000000000000000000000000000000001ffffffffff80ffffffffffc07fffffffffffc0000000000fe00000000007f000000000000000000000000007ffffffff0003ffffffff8001ffffffffffff000000001fff800000000fffc00000000000000000000000001ffffffe00000fffffff000007fffffffffffc07fffffffffe03ffffffffff01fffff0000000000000000000000000000000000000000000000000fffff8001ffffffffc000ffffffffe0007ffe000000000000000007f00000000003f80000000001fc00001fffff000007ffffff800003ffffffc00001fc00000000000000000fffc000000007ffe000000003fff0003ffffe0000001fffff0000000fffff8000000000000000000000001fffff0000000fffff80000007ffffc00000000000000000000000000000000000000000000000000000000000000007fffffffffe03fffffffffffe00000000007f00000000003f80000000001fc00000000000000000000000001ffffffffc000ffffffffffff800000000fffc000000007ffe000000003fff000000000000000000000000007ffffff800003fffffffffffe03ffffffffff01ffffffffff80ffffffffffc07ffffc0000000000000000000000000000000000007ffffc000ffffffffe0007ffffffff0003ffffffff8001fff800000000000000001fc0000000000fe00000fffff800003ffffffc00001ffffffe00000fffffff000007f000000000000000003fff000000001fff8001fffff0000000fffff80000007ffffc0000003ffffe0000000000000000000000007ffffc0000003ffffe00000000000000000000000000000000000000000000000000000000000000000000000000001ffffffffffff00000000003f80000000001fc0000000000fe00000000007f000000000000000000000000007fffffffffffc000000007ffe000000003fff000000001fff800000000fffc00000000000000000000000001ffffffffffff01ffffffffff80ffffffffffc07fffffffffe03ffffffffff01fffff0000000000000000000000003ffffe0007ffffffff0003ffffffff8001ffffffffc000ffffffffe0007ffe000000000000000007f000007ffffc00001ffffffe00000fffffff000007ffffff800003ffffffc00001fc00000000000000000fffc000fffff80000007ffffc0000003ffffe0000001fffff0000000fffff8000000000000000000000001fffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000003f80000000001fc0000000000fe00000000007f00000000003f80000000001fc00000000000000000000007ffe000000003fff000000001fff800000000fffc000000007ffe000000003fff000000000000000000000fffff80ffffffffffc07fffffffffe03ffffffffff01ffffffffff80ffffffffffc07ffffc000000000001fffff0003ffffffff8001ffffffffc000ffffffffe0007ffffffff0003ffffffff8001fff8000000000003ffffe00000fffffff000007ffffff800003ffffffc00001ffffffe00000fffffff000007f0000000000007ffffc0000003ffffe0000001fffff0000000fffff80000007ffffc0000003ffffe0000000000000000000,
  0x183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c18300000000000001020408102040810204081020408102040810204081020408102040810204081020408102000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c380000000000003c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c780000000000007cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf8000000000000fdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdf878f1e3c78f1e00000000000060c183060c183060c183060c183060c183060c183060c183060c183060c184f9f3e7cf9f3c0000000000004081020408102040810204081020408102040810204081020408102040810dfbf7efdfbf7800000000000000000000000000000000000000000000000000000000000000000000000001c3870e1c38700000000000070e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c0183060c18306000000000000f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c0102040810204000000000001f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7c0000000000000000000000003f7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efc3c78f1e3c78f1e3c78f1e3c7800000000000183060c183060c183060c183060c183060c183060c183060c27cf9f3e7cf9f3e7cf9f3e7cf00000000000010204081020408102040810204081020408102040810204086fdfbf7efdfbf7efdfbf7efde00000000000000000000000000000000000000000000000000000000000000e1c3870e1c3870e1c3870e1c000000000001c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e00c183060c183060c183060c18000000000003c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e00810204081020408102040810000000000007cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e0000000000000000000000000000000000000fdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7e1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e0000000000001e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3c0000000000013e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3f7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf780000000000037efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7870e1c3870e1c3870e1c3870e1c3870e1c387000000000000070e1c3870e1c3870e1c3870e1c3870e1c387060c183060c183060c183060c183060c18306000000000000060c183060c183060c183060c183060c183060408102040810204081020408102040810204000000000000040810204081020408102040810204081020400000000000000000000000000000000000000000000000000000000000000000000000000000000000000f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f60c183060c18000000000000078f1e3c78f1e3c78f1e3c78f9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9e4081020408100000000000004f9f3e7cf9f3e7cf9f3e7cf9fbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbc000000000000000000000000dfbf7efdfbf7efdfbf7efdfbc3870e1c3870e1c3870e1c3870e1c3870e1c3f0e1c3870e1c00000000000001c3870e1c3870e1c3870e1c383060c183060c183060c183060c183060c183f1e3c78f1e3c0000000000000183060c183060c183060c1830204081020408102040810204081020408103f3e7cf9f3e7c00000000000001020408102040810204081020000000000000000000000000000000000003f7efdfbf7efc000000000000000000000000000000000000078f1e3c78f1e3c78f1e3c78f1e3c78f1e3c7b060c183060c183060c1830600000000000001e3c78f1e3c7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf20408102040810204081020400000000000013e7cf9f3e7cfdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efde00000000000000000000000000000000000037efdfbf7efde1c3870e1c3870e1c3870e1c3870e1c3870e1f870e1c3870e1c3870e1c3870000000000000070e1c3870e1c183060c183060c183060c183060c183060c1f8f1e3c78f1e3c78f1e3c78f0000000000000060c183060c18102040810204081020408102040810204081f9f3e7cf9f3e7cf9f3e7cf9f00000000000000408102040810000000000000000000000000000000000001fbf7efdfbf7efdfbf7efdfbf00000000000000000000000003c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3d83060c183060c183060c183060c183060c1800000000000027cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e790204081020408102040810204081020408100000000000006fdfbf7efdfbf7efdfbf7efdfbf7efdfbf7ef00000000000000000000000000000000000000000000000000e1c3870e1c3870e1c3870e1c3870e1c3870fc3870e1c3870e1c3870e1c3870e1c3870e1c00000000000000c183060c183060c183060c183060c183060fc78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c0000000000000081020408102040810204081020408102040fcf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7c0000000000000000000000000000000000000000000000000fdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efc000000000000,
  0x78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f0000000000004f9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9e000000000000dfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbc0000000000001c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c38000000000000183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183000000000000010204081020408102040810204081020408102040810204081020408102040810204081020000000000000000000000000000000000000000000000000000000000000000000000000000000000000183060c1830600000000000001e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c790204081020400000000000013e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf00000000000000000000000037efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfc3870e1c3870000000000000070e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1fc78f1e3c78f0000000000000060c183060c183060c183060c183060c183060c183060c183060c183060c1fcf9f3e7cf9f00000000000000408102040810204081020408102040810204081020408102040810204081fdfbf7efdfbf00000000000000000000000000000000000000000000000000000000000000000000000000c183060c183060c183060c18000000000000078f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c8102040810204081020408100000000000004f9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e78000000000000000000000000000000000000dfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efe1c3870e1c3870e1c3870e1c00000000000001c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870fe3c78f1e3c78f1e3c78f1e3c0000000000000183060c183060c183060c183060c183060c183060c183060fe7cf9f3e7cf9f3e7cf9f3e7c0000000000000102040810204081020408102040810204081020408102040fefdfbf7efdfbf7efdfbf7efc000000000000000000000000000000000000000000000000000000000000060c183060c183060c183060c183060c18306000000000000060c183060c183060c183060c183060c18306040810204081020408102040810204081020400000000000004081020408102040810204081020408102040000000000000000000000000000000000000000000000000000000000000000000000000000000000000070e1c3870e1c3870e1c3870e1c3870e1c387000000000000070e1c3870e1c3870e1c3870e1c3870e1c3870f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f0000000000000f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f0000000000001f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3f7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf0000000000003f7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf3060c183060c183060c183060c183060c18301e3c78f1e3c7800000000000183060c183060c183060c183020408102040810204081020408102040810213e7cf9f3e7cf000000000000102040810204081020408102000000000000000000000000000000000000037efdfbf7efde0000000000000000000000000000000000003870e1c3870e1c3870e1c3870e1c3870e1c38070e1c3870e1c000000000001c3870e1c3870e1c3870e1c3878f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78060c183060c18000000000003c78f1e3c78f1e3c78f1e3c78f9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf80408102040810000000000007cf9f3e7cf9f3e7cf9f3e7cf9fbf7efdfbf7efdfbf7efdfbf7efdfbf7efdf8000000000000000000000000fdfbf7efdfbf7efdfbf7efdf983060c183060c183060c183060c183060c180f1e3c78f1e3c78f1e3c78f1e00000000000060c183060c1810204081020408102040810204081020408109f3e7cf9f3e7cf9f3e7cf9f3c0000000000004081020408100000000000000000000000000000000000001bf7efdfbf7efdfbf7efdfbf78000000000000000000000001c3870e1c3870e1c3870e1c3870e1c3870e1c03870e1c3870e1c3870e1c38700000000000070e1c3870e1c3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c03060c183060c183060c18306000000000000f1e3c78f1e3c7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7c0204081020408102040810204000000000001f3e7cf9f3e7cfdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efc0000000000000000000000000000000000003f7efdfbf7efcc183060c183060c183060c183060c183060c078f1e3c78f1e3c78f1e3c78f1e3c78f1e3c780000000000008102040810204081020408102040810204084f9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf0000000000000000000000000000000000000000000000000dfbf7efdfbf7efdfbf7efdfbf7efdfbf7efde000000000000e1c3870e1c3870e1c3870e1c3870e1c3870e01c3870e1c3870e1c3870e1c3870e1c3870e1c000000000001e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e0183060c183060c183060c183060c183060c18000000000003e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e01020408102040810204081020408102040810000000000007efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7e0000000000000000000000000000000000000000000000000⟩
theorem p444_right : p444.Right d444 := by constructor <;> decide +kernel
end MixSeven
namespace MixSeven
open AddSeven
def q444 : ℕ := 0x2a15068b44c8642c964b2590b040152b95ba9d4773b900743a1d0bc5e2914861aea8687438d3792894381c07434178a42149a4bede0b45a190c840201002c0a0035a10d41286a35164a610080402003a2a84c86420100803a1d0bc52005ac2389ba5d2953b97c8e220884692fb71b8d3689209045e170bcc94ba86890e84361b094351a874349940a04ea6f2ccc86420100805952ea196469686a351188c40180c2a1024a210e060301682c16048bd4ba868719321188c460802815498fb8ce03a1d0d02c160b3bd2aa8658ea59a687434178bc2d506f251285f2c888200a0503d2aa86571a4d2248c46200bc4550a83ed66702c96474160b5452aa8640d859a85123a1d0bc15027526d36832f97c201007252f0c51ba94381c0c05a1d05a02ea5aa40c8462310080004a421752cce0702c8e82c16a1b793489329188029084b109a8640de5a1c0743a1802a04e34d1a8c0600b040200f426a1964521cde4d100740a9940a04ea599186816080a509a86050271b7974701a042330e6c3616864230281416426a17db8d148a1d0d02c108cb5d6864321688c0a0526909a86571f71b75a295389c692fb77b5daeb3359948e59426a18a2d0c6632d1686009a5409748442180660f01ce109a86651f6f379828b45842590e74b617691489181434426a1a4c3936953594ca62e9648166b33b8ec7629082111138d346b2f964b21708ba56677208ec762f178310868628dd20100742f178a602f12f964a6160b0401284283435a254e0461802a56e34d26908600b041a07454349a1c3a1c9a1d0ea633198c6626952311a54745435087190a6400802a8908481c0743414859147454350751c074340b05a95206c1908c460502a0474543388a250c85f2302aa10859a2474341a058b2745433168b44c8461a042592c71b74e03a1d02a8a745432b80ba9ba53088468b076bb5cca3b1485ce474543196ea6d2a83208b9f6ef59acce26b2c85d08745432c8facd063a1a0a693084a190a653170281e745432c903c166891dcca34ea4a20cb22e170a45064d47329037966713296659087526d0683238b844745430e77ba56683230be871f6f3792a892f88a5874542d8599ac8e471480e58ea4d9c4be530b85ea474543146ea0c8c40148a602ea5d1c0a6530b059367454350a54ca043408042893896480e03a140290474543328d469e0b33899671208a3a92a6b358a014745432c9022914841d0ea8908351a8c8602d16880745431f77b7974844202a04e371a69208a3085876745432b77accbe4614842a0d74a964a62f0b048e798a26e36c225126423439d2e942210e034091cf40c05d46a2f94c8d146e9c0803a1d0bc5210322a28a3c1ba40148a406fb753a8a62f0b0402473cc302781a8b2530b00e28df32100802f14820e748a65148726880280852a110859918140a081cf10d120f0778250762898c8234d759994820039c418fbedc6dd4a1ac514995bbda2b33285c0a739854a80bc1ae841854240d168ad114104d18f50c212a832f8a4532c812cd1259178426263d43136eb74e0401841dc6d1481182c100518f50d1240b33811853508a26912530b0401463d42de481688c1005439d470300e860169018f50d41bc95200c0152c75268c0600b040b263d43498cb79b0b31d4ca1ce971a68b4401d98f50c521cea4d164211a8d37966701a028c863d433259918802914cb134892c94c2c103218f50c39d49a32100211a6c2e8e03a1a058b463d435075360c83a17cc9e0f03816868102098f50c51badd4a10015077534566340b0585263d432c8a439283a1854205025999068163498f50cadf6f075268d5508a345a29432164a663d4343779188c10055263ee3200e82c168c98f50c09c63a1a0bc2d1f6f190a64005028e063d432c6f17c800a054e204e31d0d05e168998f50c09de601a058211f6f190804018028e063d4319598e8682f17c7d28832f964200a3818f50c65c6dd4a0c020fb77ba566700b028d263d43447dbc142711dd4234d74d99482221418f50d4234dd4190045447dbc166702c8592a63d42d84d980b41701cc9d495239046030a918f50d4211086c26d133890409bca1389648e63d434a6f1c4be5f01ce258f14491c8e2fa098f50ce1d46a3217c8d506f22512401d00c5063d431f71b752a7135c05dee9599dcca412c98f50c521cd86c2685102813a9bcb338040d663d42fb7535d666b1dc51bad14d99482280b18f50bed4283238ec5d1f6ea6cca53208a1d263d42fb77ba5aeb33bc7dc6dd68a54e2280518f50cb2349a351185f5081250e0590b0241e63d43205aa45164005451766a35184c2101d18f50c51d4911d0e82d448d378d4611a02a5863d430e4a244c2460547dbcc1458e868167498f50a511484200e814ba5a1a8d4611a0418263d43436baccd446054e1c69a418e82c0f31a0187268ca590852a5714599c07416a194f5145134602d058211a5a118803b18000c608658ea4d240c016a837974651d0c01e63403506f2ccd45a054c9d49a482102c0131841963a4e0590b02a92de3290074290018c10c820eea4d14c21508d361664005014c63060eef71a68a6108fba5b0b3200281663303328a1c0742f14d4204842c840141331a81963a9ba9a200c2a0d86c2e868160418c90c81aeb33216814fb7526d086008048c6a06290778250d42f90481b0b33202826635031f749c074348cbbcc84623040141629ea277b6166640b02a1ce34a1a860100218c50b5d20642d118150e451c0743418010c628626fb6ba0c742e83c05e0642c8a416633050875251062e0b481bcb338964680031822a543a04d81a0ba592084378b40a0918d314adde771d88a9313813a4ca4717c68a7a8a571a4d17c6822a840966591d0280e63205506c190b20a054c9d4701a0c0200831921993a90846200428ad83818074160618cd0d29ae8a180c0072b789c4c05a2d000c608e04f0452102c038a37cd464301680063045506b9a8b21601cc9d464230bc200f31a028d37934892980e04ea59990b2460018c10d41b0b43516807327526908401801cc6406a0d1301682c0395ba88c40180c01063243146ea50e060303ede2b548118801331a82963a968640a83e88de4a1c0b4340018c1152a40702982407508a1a8803314800c6085f6ea2310013146ba692a59298596853d4543843a52a849644ddeb4450405e5354332843c1205aa8409ba8a300402a53543017835d085a7db8da28a300400653543136ba24a62f8fb4566832c8413453543317835ca629a8345a2b32c8413453543506c1682c0a963a8d44618040c853543435a2408c0a9c38d348430059b053542dd4d194b21095ba966701d05a8653543434aa248c2f95ba566702f859ac535434a8d3756670a241dd49a4485814535435083ba82c16a5481ba460802874535431f752108016a1c65b065230c25853542b423100600a4d210c0340b040c853542ba351a8c0104d24114401d0588c53542d84d1802c166f250d44618040c8535432c77a108c10a1b792a702d0c1765354349813605e169647dbc6a14840c8535434977b785210963a5d27017858c85354308380e85e168fb79064008029c6535430244918802f98c80e0592985a86535434989bbd7410a1c1dd2e94d0c1a2535432b8a3a8803aa1c69b0601a028605354344a24213434a4ce228b4320e91253543499c4516864a2512109a448d074535431a6bacc140a98c51d49b17842a2535434983c1d362f98c7e32d759841c453542ba420e868305a240c85a2d0291453543024211880108a360e05a1d059d453543438d468e030a4c8228642d040685354290321682c0a87228d43418042105354307420e868168a374c85a20029d453543448d3c0680aa8451d4641d040e053543448d1c0680aa8451d4641d041e0535431a781c0680aa8451d4641d042885354344781c06816a8451bc6420042105354294450e868105a190c85a200290853543086c0e82c0a813793634080412a53543506c240b40a9c3a8ee3a180c02e53543508a240b410a2439d470300c1bc5354294420e868105a190c85a200291453543206e990b40a813a920340b0402253542b332190800a4a241083a1a040c2535432b8a190800aa540506341a040b253543204a2108c10a83ed66642005a5453543027526d201090361668a1d028a453543508d2ccc847a2439e09438165ae535430e3b9005e29a842112530b05a8653542d859990b22f6f251065f148402c5354307778e868168fb74c84020028e053543076b9902c0a80b74d434080407453542e9719a85e16a1bbdbc641482a58535431f87360740a81409c690230410853543024d0d02c1087250e03a148291253542891d0d05e166f190be4014829b053543498140868109647e32d81d029de535432b8cb8dc610a1c4dd2d71a0287453543196c2ccc80a8438d28891d0a4b2535430871a5074298cb7934531a0408c5354349450e8683095c7cc85a2d029f6535430e71a28c8308cb7920841a04080535432c843c07416a2409bc64200b904535432c90438740aa240a043417058445354338993bd2846a1cb1bc9a200b8445354349873bd2a6b9644dd29b3b8b84453543388fb78740a99409c6461704044535432b8fb75366ba1c05a2953b8b844535431f80b74ca4189bedae771d8b844535435083b5d366595c05d4a1388b850535431f8f94c68168a3edde46230b9ba53542dd4d994a6417db5d666b238ee0253542dd4d9c4b2176baccd647238a4a653543076ba54d65380b4566652090476535432c3b9c4762ea84091265238463653543087525106469037966702c8d0be53543026c2cd06598437936892994c8e5354308719a8a62e8fb6166832002942535431f6c225063a843a4e06a298b81e535432c8438cb22e9c47dbc831a0a4ee535430271a845c2e9c47ddeb31482a9453543208d378e040a542210f03511a645354332993c0e016a24e1bc9a350bd6653542fb7db78d61187421a2953288966535434481408c8409646a106a1d08850535431478360d446903a9bc701d08850535434381409287096466109a350885053543447dba88016a5481ba34110405c535430e689185e2f8fb79bc5f11029c6535432b839acbe2298bed6689208bd7453542894191c822f6f1c4d65f2c889a253542e33597cb21174acce23b1d8bd3653543387db8d362f99439dea132888ee53543328425512229640966832c840a6535434381361666596421c69b448885053543086f26d12228136166832c858a6535432c903a96683a8451ae94448881c535431a6ba6cca5f7dbc166712c8eca653543508d374b222a23edd489230bcca53542d1599648e0395ba9365f2985ea4535428a4211880038a1c0c8602d05a42535434538180b41695ba90846200c194535430178a408c108a374e0601d0c0a653543208d379b09a84409e0ea4a11868535430780bc1d49490469bad74d00c2a5354301751a8c85f9034512831d00c4453543329036166899c409d4944197c68535431a75251065f903c166892c80c5c53542ea421807416782d0d45a2300d26535432c752690840a8361686a2d00c5e53542ea599c0b2168a3793489200a60453543388a269285fa840966b32000c4453542d8481682c039fba8c840180c2a453543506ea511252a535d66642f918825354332994696670a24e2109a350a01e53543328a439b0949648210de598ecc0535434984409bcb39944e1cd84d0a012535431a4a1c0a416902ccc846200a0be53543017528506188a451ae9b3b8a224535433171a6cca4195ba566711d8ecb2535432c74ae908609c3bd68642d1688053543446f250e05a963a968642303c0653543146ba6914307dba9687030024665354350813a9668399451e09a4494c745354302421802a038a378d233180c1e05354332813a96a1096451b0bb1d02868535432c8d1c4b20aa5420d66514804a510656ea4197c8d506e994b2590594ac0d41a2944484256f0509a85212296618fb5d205a084e1d270300c00a529830271a5114468cb79348432804a5105bc531d84235027196480168c90d514b1bc701d02a6502329182004294a17dba908600b451bc642d0c01e52c030e752685e10843c1741605038a578658b42310015325096868160594ac0d0db0ba200be70f05a168200f2960283ba9683a0b451ba9b2d0402652d03017820c68108a35cc83a1804ca5a0688dd4a1641532752ccc8160094a20c21de9a320a635024a1c05e04294a1599a8b2109c4c92864298a65843545506c2ccc859963a942832f840a588640b33216415144da24742f0394a80c7dbab4450d1f6e35d1dcc01329681a4c212a53174b23eb32c9040052843496e9945e229638cee5f2c800a5089c66a321185eef419c068170414a90b79285f11041b0b3320bc2c012944183ba8d46411469b0b34a02804528c4dd3597c44116c20c762f0b848a598a3ed8321641502749c068300994b40bbd666b2c80dd49b4aa0cbe00294616c2408c03a84fdd4642d0429643545146e9a8c03080bc520840b004a5106a0b33816407454a224802f0714af132920701d059ae6a321186012296618a361344018409e2b5230581252a8544962690658a54c9666429838a5785c6dd4d90450ef6bacc76170614ad0d41d484230268af0351682c0e295e2a83a9064604d15e06a2c8581c52bc5426f1a8c2349638d224620020a548628f0450c240ea421802040216a189bbd14308fba508600b11885a8665136c256590274ad02029216a199469b08496409c68a0800c85a8628d72d0c1f6ea421802064216a195c656890a1c1d2a8a3010485a85f6d15a22a02d74aa10b441216a180b8cb4307dba508600519085a8602ea5a24228d15d228c05a216a1a4c4e0eef98c7e32e30802885a86871f74b62930277b8c200a216a14aa0c762968accca590835885a85deb32c85a86de4d97c5333216a18a3612a2996409d4b3084c485a8658f04184288d84aa245eba216a195c05205a9c3ed348a3028485a85e09a2d059d495351186065216a19947d685a9644d348a3019085a8689389026aa1328d2cc8059216a1a1a248c109c3a4e0530b36085a864089230421cf0381642cde216a12f9642c106e900742f14b4485a8692b44805a86dd4d22860d1216a1a4acce016a1a691246080e885a8634f04d10240ea4a9c07465216a189bbce016a1c7dbc6a084c885a8640ea598ea28f04d2248070216a18cba4be2f8fbbd1259081c085a84b2530802a28401d0bc5320216a1782d08c0a8a379343a1840885a8534602d05a94b4230e86144216a142118800a719c0b43a0b3a485a8610842302a28de380e860f0216a1963c0c00aa8378ca3a181dc85a85d46a29841e083200a4142f216a18738d3410843a566460516485a85bcb33502a64e34d2402d50216a1a2360b20a963a9063a0819085a8689384a1669532598d0200a216a171a68b21074acce03b17a4085a8628f05d1c640ea5a240202f216a1813bc68108fb61283a0526885a8657142d042871a6c0d05eef216a19c47d0816a2439de7014ba485a85bc6420029b08a1d0d02c5a216a16f190800a993a4e0340b52485a8604e9380d293146c1907544216a17d9c0be3a98c7cc8532050c85a8693075a192571f5d2102030216a1a4bed120a98c7dd46414bc085a8602642c85a571a351185f50216a14a225060a752ccd46417bc085a861064298a65902419642132216a1321005e0a992406816084fc85a8664b3320a6589a44a0c2070216a196409061099451b06414ba885a8626a14482a04ea599dc20df216a1a1ae8e064a4a512083080bc85a8664b338192589a4820c2030216a1992cce064962691283080a485a869313350d2871f7519074f0216a1842ccc80a8726d06340811c85a85aeb332029ba9b418d02047216a1992506810962d0c8400521085a8508460802a28701d0c02d20216a16c26914347dba968701d44c85a85f6ea4204226d832168143a216a16c190b40a813a908340845085a86591338182871f84190b519216a1a4c09141099465d270183bc85a86288a1d0c204ea4218020d8216a1a4a410810a1ae8e0641825085a85b0642d02a58ea388e86151216a1a8190800a98bc0e0340b37485a8658ea5a04288d85d0d05e5f216a1873a9283a813c174340b0c085a8604ea0b0421cf0200a4145f216a1a83a8d410a1bc112700520885a8686ba3004270f05a1682cdf216a1a82d12010a1bc1747017ba085a8665024a242590e4d1a85e15216a1751c07416a5360c846054b085a86572075042a11a6b8d02c46216a195c51a2a1a83edaeb4050bc85a85143a1a059bc642d10014d8216a196439d4609c481bc5a1a10085a86950232182651a77a1068e3216a1751186010781c0b416051a885a85b0891a05a1cea321006121216a183ba8c8609037514340805885a8662f01a05aa0dd321001470216a18a360c80a80ba908340816485a86a0dd2d02a7101751186108216a18d3c0680a8a3a8c83a1821085a8628de320c204f0418d02c39216a19c451b09496421d4b32016485a8534642f8592889230e85e59216a1a835d668998ba942832f8ec85a860eea5999228dd4a2242016216a1843a966648a37928890805885a8640de59a261cea4da0cbe3b216a183ba936839035d6689050b885a865714781c2a0fb7520c2029216a1a54e13464a84c92889080bc85a8534642c859bc94380e852d8216a195c05124698bedbc702cb6085a8658ea1d0bea0d8321641470216a19c45204949646610b3050a085a85b03a1a05a58e9231001549216a195b8c8c10a4c4dae340b46485a8686901a04270e33210060d8216a1599c0c80a4d22506340816485a8634d85985a1ce34a0a42003216a13214c800a6c20c74340b37885a860ee3320be40dd418d02047216a16b9908c0a95b8ce03a0b50c85a85c6a13005a3edd5a1001500216a1a1b74683095b8d205a0b22885a8694dd1a0c256e3481682c83216a18d38c5e16a2481bc29054cc85a8604e33005a3ede421001470216a138190b40a4d2290834082d085a85b0642f82a04ef448d02119216a19944d28469647d683a0b0c085a85c6de4a041e0d85a0d02c61216a195c65ba10a4c1dae640b1c085a86871f5d0d2930e71a50c0de216a16b9908c0a80b74e0340841c85a8602dd1a0425707749181549216a183b8c741689b7536340825485a8610d83202a04de380d02046216a1811c0681084360c8460537885a85bc9a1a041b0b4321181484216a171a508c1074acce0340b22485a8632b31a0420ee94a14c14d1216a18ca6906348138d28702cb6085a860ee31d0a632d1598d02094216a180ba468168cb5cc846051c085a863270320c23e944521020b4216a18cb60c80a8138d288a082d085a85746423029ba9a450d020d7216a171990b4168cb7508340841c85a8632dd1a0420ee3321682c84216a178251124675268c85f0b02885a863e6b238463277208ec5c58216a196421de0a99451b094172cc85a86651f873629308813785c28216a1873c0800a8a360742e0b08885a861cf0380d228d8321185c22216a1a84c4ca47a54acee3b170a085a8634712c8ee02ea4491c82dd216a16bacc682995ba942531754085a8695016e9065707751ac8e65216a14a1c0b2534d20c80341482885a8656ef599de951f6ea55071a216a195a24ee3ba8374d6652cbc085a85ba6b3294d9489418ec2e28216a195ba8a62ea83750634149dc85a8664ef59a2670e94da0c5c10216a1963a9422ea835d66341494885a863e944184287084d1905d31216a190379123b843a8d6471704085a8610ea4d9de40de50a24765f216a1782ccd43475251063a170a085a86349a4190240b338164745f216a1873a9062e9037966890526c85a8659082302a85026f0d020e2216a19638c8c2ea8379663414aec85a8626ef5999632e34aa0c5c28216a1a2268c016993c128461132885a8686fb3b8ee93013291c4428216a18a409e04790469bc3b110a085a8626fb779c23f196b9904428216a18a3c1a240903a9ae3a110a085a863e954488a92fb599ac5f32216a1841acb2478cb7906411db8c85a8610652388a86fb3b9642349216a1a4acc822f95ba5425f1132885a8686de2f85e7ee97191c5eea216a1599c0c8594a22506460805885a85f6e34d97e3ed1599948e77216a16e9c0d45968a2506462014c85a85b0954191dbc9b32904440a216a1964656683a1c212a891104085a8506462002a28702c8e82d1a216a14d22468227dacce0590542085a861c9a44842631a599c02d43216a1599c0b2166f26912401134485a86a108448ee651a3b97c2217216a195ba9065fa837966652caa085a8634de4d99604ea4aa0c8e53216a18a26cee5fa8409666523cb085a8604b3321021094448e84428216a181251067084268d4641102485a84c85f2c845f689208ec5f02216a180bc166898d37536832f91c85a8694fb782cea11a6ea504415216a14a20c8c10599c0c8590b22485a86588a1c84294d83218014f1216a16f1c07403993a8c8460852c85a85b06a30041bc70200e86046216a15a1a88c038a268c8600b48485a85b0831d00e64ea3214c214b216a181304c84087250e03a1805485a84c846200a5f6702c8e82d01216a18091880297d9c0b23a0b19085a8602ea5a11a28dd4d228c090216a15a1c074038a268c8600848485a85ba944180e56ea599902d4b216a1a83a92a71a53bd426b0182085a8640f05d22a34ea4a240c034216a190361348a813a92870300d085a8640de2d00e04ea4a1802c9b216a1599c0c8164a24108460818485a85ae9a3214d94b3380e85e2e216a1a82cc740396451345f0842485a860e9a3205a02dd4a1c020d7216a1a2bc12870a83a966642016085a86952b8a17e8931901640609216a190374e003a841dd4640b52c85a86a1146c1928902781c00609216a180bc4c85a8d3452060018b885a86886a2300ea114320e82d21216a1842e8c8308d361689001b8c85a8688ea4811aa1146e990b4fb216a1a22512046a83756a642036085a8692d74d85e86dd509ac5082216a1a54216646a243934401402485a86651974ace93136f26d1277216a19c379280a9936166340b14c85a86949a3205a8894351185052216a1a8469d483a5451e0701403c85a85d2b33285dc6dd4a9ac50d0216a1a2481bc70a8439e083078b885a861ce94d22a32de5d1c07440216a1a1ce1348aa4cc97484078a485a8670de1a0c2590e719801f12216a16f1681203993a866300ad4085a85bc590480e64ea198bc2d51216a16e964120398ba8662f0b54485a86a102752d2651478268b43a216a198c69ae90a841dba8a0485485a8688ea230c2a1146e9681300216a1813a8660f8a360c65a04a1085a8671142d056950e420fc0663216a1a843868109c480c846051a885a8658c11a042709432184146a216a1961a868109c250c8610530485a86946a30842a08b200e82c46216a14d22c6816962ecd446054c885a863edd298d1f6e33b97c0242082e36b8e85313689642204210a183bc0a6168a37480300810910cae34830551204651484c84a09f6ea3005a40de329680042082fb48118150e4d0d06002210619947ccb497da28600a148cb51409c68a23469bc841d8388480602ef5a11a32de4d1801642302fb4517c2d0e321685e0f21201a1ba9a26099482285a02108514c9e07029d41b0b41d00884185ae8929859bab4200a404420c3386f1a861326c2408e002102198ba90810a2361200a06108d0d41c63a08511e0400503884785c69417841e0b4200d000420451f6ea10150271a40ee002104195bbcee11a835cca170790900b8d362e0bbc166471d8008408a56ea3b8baa0dd328a426425030271a685d1f6c2cc220821122a4accd647a226cee5f06108d0cb1bc5f08cfdb0651780484105bc8920889b0b32c85c04420c35084194452c8a1c45e0e211e18d360d434813c4c84006108d0b74e05f113610646178488498a62651788a58832f8ec0042044dd350bc44d14197c8e00210229647dbc3999409de460390880bedba390541da2340b020844856864230c134843005c0e422031a6c26c070275254e20021041782cca60375254be2905908c11a8be5908224803a1804c84a06a0dd1480e58ea2f9180042045507514c214578118520921141963bc8c10a837cc8400010820d0ce064185416a94080088418a56e33b96292dd418ec0e42202942f94820b3200e85e07211019c38d3428993a566110710900cca1cea07ce240de050308468664ea421028ad8351801842343506ba0c072b8a1c05e04210a18a35d28307dbc568400010810b7534703035d826a230388478604ea598fe28d84d16424424c29a4521080b4381a8c20c211a16f0d0532c751642d4a192a1813a45f1f6f0e85246192a14a224a72c599c4b339192a17db8cb3136b8d05210192a17dba85f2b8a3c05344192a141904526b2c94c223b192a1718e852e96894c22d8192a180ba567136ea68b246192a184378a70e6c20cb289192a174b5ca6e368964200a192a1782d0b4ea4aa10c065192a190194b4fb7524080d6192a18999460fb71a4020d6192a195bbd09436c194c042192a1a2360612c782102064192a184254612c8fad02142192a18cba5091377a28b460192a180b8c611f68ad0149a192a198c682d4a80b7420d7192a180b4420fb6b9ac1465192a198bc0b55068ae8749a192a19035c52fb751005e34192a17dba85f01780d0523a192a183b442cfb6e9c41465192a195c1c153180994206b192a195c1c1531808d0203a192a1964801550810d02c46192a1993602d2c6f1c41465192a19637821326c2542c9b192a196420153281194206b192a1a22545f2b782cc20d6192a18720cb3086f224a6d8192a198b5c532b68a242064192a174b605eef6f0a42016192a18d3605f206f0a42016192a1a248053508d14c2c46192a1782ccb2ea4aa0cbe65192a1782cc81446c26cbf33192a1901186150811802d32192a19591861507d9802d20192a1a84c5694495a692064192a1a4c082d2c8c9181434192a16ba54152b71a682142192a16ba6908d159a28e089192a180acc213889a685f50192a1599185e9a4197c2c6a192a1899a8bf0e77a0c74de192a177a242107749a85f01192a1a82cc214483a685f01192a1782e8e0ea4d240200a192a16ea68b301752cc8d14192a1a241d294a7dacc2029192a183a508cfb6ea6880d1192a16bacc2cdd4a20c2064192a17db8c8d1f6f194a691192a1903a96714782511264192a1a4bbc2143749c05e83192a19011815508a0e82d44192a18f9a8b5194d210c0b4192a14218014b4328e86095192a14d18020b4380e86084192a18a240b50775210c0d7192a16f0d060fb751802d19192a1a8250b54a4d0d0600a192a1a4c6509438fa28b460192a18ca10c1438fa28b549192a14d22820b4380e85253192a1899c0151f719a820ef192a189bbd351f71a54d465192a19c4202d3287100203a192a1993a4e1496f1a82016192a1a1c21d5388cc51bd0e192a1963a8c14a6f0d06016192a175250754a782686950192a1963a8c1496f0d06015192a1a840969328a268600a192a1a548135508d250d464192a15a1006094421802064192a1a24b13550992550891192a1811802d206f0ec60f1192a19648021388d25060ba192a1a840915328c9c0600f192a199100612c351802064192a174ad0e0e34d228200a192a18cb786102749802c3a192a1963bd69436c254c041192a1961c015384d19460c1192a196268c1324a1186016192a1a4c08812c8c9c07464192a1782cc14e34d2402070192a1599c0d49a44a0c8059192a19938c532c74a0c1464192a1a1b60152c719a82064192a1598e85e9a4197c2070192a1903787502781642c29192a184194a72c8a1c0b349192a1a84502144901c0146a192a18d14c15027196420d7192a18fb78a702719185e0a192a1810d05f2c8f9641549192a1a5480ef508d1c48e41192a14d190b52c5d1c07538192a199451b138813a968ba192a1a51182144381682c84192a1963a821496c1901469192a14514c2144381805350192a138180531f4514c2113192a1781c014ea4d24020ba192a18fa282113381805253192a1a4a4021388f99052fb192a14a22820b4321005253192a14a21020b4321005259192a1842408138901c0c150192a17da40753190190a743192a16f25014d15a0d02c53192a17da2875328d190a744192a16c0e85f01781005319192a14a21020d85a1902cde192a16ba5074d15a1908084192a18a344c8fb782101430192a18fb5d28fb77ad0e084192a195a1021446b99052e9192a14a22820ba321005e5f192a18fa50b4fb77ae88cdd192a1809908d2b871c07538192a1873605f026f17c203a192a18110053196c14c14e3192a184190b32b8d20c8143192a1a535cc92b77a24202e192a19c251072c842ccd502192a1960e85f323217c5289192a1a24e1294a962cc2029192a18d3bcef1f751902c03192a1599c4c89444a0c2028192a16c1902d2c6f1a82132192a15d1c014ea4d24020f0192a19637421386c1902c71192a18420c15328a1c45f51192a1841c453196c20c20e2192a18725021085d1902c8a192a19c25075325d190808a192a19647c754981190c08a192a199451df43813a8c05a192a1a1c6815498a0e82c46192a148118210e380e86102192a1a4a10c143451186016192a18d1801514450e86084192a199450b543813a8c0ef192a1813a8c1328a3bcb543192a1a5268c132902e88d0e192a16f240690e75190c11a192a16f25020d85a1902c84192a199450c94481228685a192a19647d154981190c03a192a1993a82138782281490192a18122821328d1c06150192a1870e861024811c2071192a1811c4b5196c21074e2192a17da282d2b8c9dc6150192a16e9001507750e82d1a192a18d3746107781682c40192a16e9c06907751908d1a192a1a4c5061438f9681439192a1a4c502d448c918143a192a16e8e860d14811c2071192a16ea28692b752408f51192a18d14c2d44871005338192a1990d0532c750e85ef0192a17519080ef450d0202f192a1994808d50811802c30192a1a82282144381805253192a1a540969328a2505203192a1752102114781c0531f192a19c40969328a36174ea192a1992510943812d0c913192a1a19c05f505a1a8209c192a1a82102143781c052e8192a17db74e1076c1908c41192a18a3c081449035c692b192a195c51294a7dad0685a192a16f10021086c0e82d02192a1a537861506c2282c70192a1840d02d2b871001531192a1a81902d444a1dc60b5192a1963a8c1506c2286870192a1813a861206c1681440192a19c1dc61506c2402cef192a1380e860d14811820dd192a1a21c0bf38782108cdf192a1843c06120689802039192a16b9681502751802121192a17791861506c1802d39192a16c19060fb77a102112192a1961c07550811908120192a18096868fb7518074f0192a1a834421317828460c1192a135118609a481682cba192a195c807550809908070192a198bc0615068a402070192a17dbc02d206e9906090192a199450c92c8d20c1429192a1991c061508120c2113192a14a21020b3389906090192a1a835c692b75284c0bb192a1750e82d1a6f1001508192a190378b502751808e3b192a1a217c53504494c2070192a17820c1514689905efb192a1599902cdd4a21020d8192a17dba967146ea505216192a1813a82107780a4142e192a19c20cb33284224a702192a1a2420d54a8120c2029192a1a51182144381642c83192a1a82ccd54477a6912e9192a14a11852fb4d1642d01192a19011853507d9642d2b192a184250a72b812cc8131192a13210052944216420b4192a1a83791332751dcbe3b192a1420e82d1335118611f192a1a84082132899c06083192a199438213889b7814e3192a1a8190b52c749c0c0d7192a17db8cc11f6ba106870192a14a21020d8599902cdd192a1a1acc693871a50a6d8192a1599902d0e4a20c2108192a16c20c1508719a85319192a16ea5014d1598d02c53192a1900e8211a7810014ea192a18fba4d549813bcc92c192a1a1a68c93289a50e108192a16f0d0532c719642d43192a16c2cc153871a685349192a16c0d02d2c6f1001532192a16f0e86102749802d19192a17197c8eef6e94c68ca192a177b78a6e36c11c5e11192a174a6880ef5d1c07490192a177a68531f68ae82d0e192a1778d020e3321005e83192a18c9182149899002d43192a16c1908d2c6f1c07532192a196378e1326c1908c3a192a14d0d0532c5d118153f192a1872501502598d02c53192a1899c0bf1f4494c2029192a18fb8c2113779c0146a192a18f8d053497d97c1531192a14d14c20b3380e85289192a19c44c532c8cacc2094192a18c8d05f1f4a164149a192a1813a4b3196f0e85216192a18138c5f1f6c20c1470192a1749642d196f0e85302192a1a4a5107434d190b23a192a1991908d2c6f1c074d8192a18cacc690771a50b2d7192a171a50b3196bacc6907192a183ba5371968acc2022192a18116421196c0e85eef192a18cb8cc91377a24685f192a18fb442d196ea6860ba192a174a50e1196ba68c901192a18fb601502719c06084192a199360c92c6f1c07446192a1961c075326c1908cde192a189b61350274ad0e08a192a189bbc691971990c08a192a17db8d15196f2106847192a18138d15196f2101416192a1963bc21506c1902c77192a196228754981190c11f192a14a18014b4350d06084192a13210060944218020b4192a18f9a82119781c014ea192a168ad0153271a686150192a183a288d196e9c0c0ef192a171a2820e95a1c0149a192a171a2881196ba1068fb192a16e9c06938719908d44192a171ae82d196ead01501192a16e9c460d14811c203a192a16b9902cdd4a22820ba192a1450d020d73216814d1192a17822880ea35180200a192a17514c5ef0418ec526b192a1902cc8d144d17c2c0a192a19043877148111c5c22192a183bc02d1a6e9005c58192a18fb74cafb719dc5c22192a198b5ccb2b6e9c47647192a18fb74d701749dc5c28192a18a1042f448d11c234a192a180bbc23146ba6c5cb3192a18fc1cc9137d9c05c22192a180bc023146b8e85c51192a1a4c4ce3438fa24825f192a18a2248d0e751c0a6d8192a1841908d2b871c07531192a1840e81532810d0212c192a1a5469074490224b25f192a168a2422dd388ec5247192a16ea0c82d7599ac8e9b192a1689642f016e9045307192a1959dc7742809948f12192a1779c0a71f68a0c8101192a177b7452e96511c5c33192a17db8ce11f6b994a660192a16b9905d2b77a24214a192a1a226cef50599ac8e5f192a17514c5cf0598ec529c192a1a8374cb2b719dc5c21192a17dba9131a6e9945217192a1a53c143508d35d3701192a1a5405bb318d35c8e41192a198c812b2b8d26c5c28192a1753445cf06e8ec5248192a17db8cb31a6b994a672192a17837422ea6b8b82e28192a18d345070178224a65f192a1963c0ef50689942e0a192a1689dc5d506e9ac534b192a1813a8e3206c224765f192a14a22474b335190b283192a132164a6831d0d0520a192a18a10053087514c2cde192a19620c214584190531b192a18720c53084494c2e41192a14494c22b3388ec529b192a1a81948f2c901dc7702192a1961005d38900d0531b192a19c20c2144841c05d1f192a19c408692c871001416192a16f26c6932752548f4b192a17820c2d136f1a85d00192a1842685d328facc2144192a1a1ba4ef49719ac8e3b192a19638cd732749944428192a189bed371980a544428192a17d9ac2301329044452192a17db75370768a548e41192a171b448eef6e8ec442e192a1a4bed072b8fa24442e192a17da0c1514689905ef0192a18417c2d38901185f50192a16f224830e781c4b320192a14197c2eb33591c5e9b192a168a8506d74d9dc4416192a177a0c2ee33591c5e3b192a17497c8f0e779648308192a1a1c7db14983bbc4427192a1a1ba4bf2a89bbcb2fa192a14a20cbeb3321005e10192a14190014e33516420e9192a1419182113381642d19192a16ba6844d1599c05e90192a17db8c5f1f6b9944470192a168acccafb71a6d2120192a12f9642e89238e85e6a192a184379130e6c20cb253192a1811642349840ec4542192a19638cef496f1944428192a174b7822e36c1642e53192a19638cb3496f0d04415192a14d0d0452c59918153f192a199469b149813782015192a15099444fb599dc230e192a17db8d371968accca89192a18cb5ccafb719c4b253192a1a819445457d9dc5f0f192a1a8374cb2c719dcbe53192a1a820c8f44901dcb31a192a14d20c80b3381a8b289192a1a2480b3508d20c8070192a1840e82d1a6f10014ea192a1781642d1a6f9005f09192a1994382338840ec2e41192a1599185ede4d17c44d1192a18d0ec4544811642339192a1812cce1084d2244428192a19c2684550812cc2121192a18d378e308782242c2e192a168acc8edd4a0ec4403192a16c1641508718e45312192a19c1901532480d02060192a16ea28072b752402f52192a18099080fb351642029192a196180213232100606a192a18a360c10278ad0809b192a18a3753501752cc8c59192a16e9a80731751902d4b192a16e9c074d1481182030192a16b96806fb751802121192a1a84208f32901dc826b192a1a5409212c902e8d695192a19035d750775250c034192a1a841c8f31901dc826b192a1a84b169449924c6009192a18d3c08120750e8200a192a1963a8e1506c228062f192a1813c1131a6c1a85c0f192a183b5c2d016e900203a192a15a0e8609a421802070192a18a2691301752cce0d7192a18d345070175190a634192a1a8164072c751185edf192a14a1c0bf50599908144192a1a83a9294a782680609192a14d22420b3380e85253192a1752cce1456ba691332192a14a118209a321002c6a192a18a2691302752cceedf192a18a2686150812cc072a192a18a360bf0278acc809b192a1a8378072a751185e58192a18d3c0d520751907434192a18a3793502752d08c5a192a1781c0075075190214b192a1a21a807328a1902d0f192a195a68615068ad006e3192a18a19061447da40072a192a198ad0c94495a6d2151192a18a1906144812400731192a1962402b50871906121192a1a837cc132779186008192a18a1a8211a419001459192a18d3a8a71478160522e192a1a51dca7504191c522f192a17d9c4b1073291c5218192a1903a9671478250b033192a14a118532c4d1602d31192a199420bf38811485e22192a1a814875449917c8d3f192a16f1005f08781482d13192a1598d05e942f9481439192a19946567438726c5016192a1994652b2c89a6c5022192a16f2cc150e71a685118192a16f2686932752508d4a192a1a24e0514a992cc209b192a13511844d1381482cd7192a13591c44d1389482ed7192a183b5d37016ea84e277192a1a1b752b2b74acc8e59192a17dbbc771f689948e77192a17db742307689942e6b192a18fb44cafb781dc7648192a17dbbcef1f6c1948e42192a14d22908b4381a8b440192a19c480532c8d17c1e33192a171a6914e95a1c01410192a14218014b4350d06094192a1812d007328a2506151192a17dad0072b8a2506151192a1599a852944494c1233192a198a0c532b4494c1233192a198c68e15083a24122e192a178268075075250134a192a18a3c0d520752101229192a19c3c135506c2cc1222192a18a378b502752d08c9a192a1782288d1a6f9c0c109192a149a101eb4318fc6060192a1a84381338813c02ad8192a18d2d4d5144a22c7434192a17db5d830768a51226a192a17db5d750768a51146a192a198b5cc92b68a402030192a1810d02d0e4a18414c1192a1963a923506f22c6846192a135190c29448a2c74bb192a148a2c80bb381a8c29a192a19c4082d2c871a82064192a1993042138782ec14ea192a18a3613502752d4e08b192a16c24474de351842016192a1962ec753274ad468e3192a1873a821388d37c1533192a1a23a8d54a782101430192a18d35d2138782280a319834a6ba4270f04503c6380656b31d4c52a83008c620c81bc3a813c08e1318e8189b79750e752d02031c430e74ad228de5d04063886950217cca405a000c610c0966168726ca60018c21a1b74692b7191c2431cc3071d0be645f080146330632d1324b1d26a028c660cad12119c194521318e8198bbd43506ba6c2431cc2d732089a2830801c63405ba6b113456617010c630cc8be119f8ec5e0918d41718e45eef298282631d02dd49969a2ba2301c63405ae5f0b4fc802f020c660c81a2037dbc42c0818d418a250b11a598d01e31c02fb2f8460e6518004631061c70294211246058c6c0c81ba0983bc02c0818d216b97c2d0e200bc083194320420ea346a3082c6360528944821074340804174b432190c840200c0148a426a1748bdde590b91c43a85f6e389b44683a10ea18d20e286b2c8ec43a85b095963a5434910ea19622670651484443a86269a8faccd69010ea16c19658e338d0c43a85345f8facc751310ea1843a632de0805843a869430a81682c4610ea174ad1c6954519443a8634d8843c0b46010ea1843c234d83016843a86105a8d360c0f010ea18cb6210ef2d18043a8626d780b8c200a10ea180a1226d1453a443a854260a82d0814310ea16b919baa13030443a85f66095c7cb54910ea198bc2a0dd1d11843a85f6ea8d344ca6b10ea198bc2a0dd359dc43a8632d180bbc522f10ea195c4e87014aa6c43a866319a4c1d36a110ea168859ba9b14ae843a860eef8fb74e27710ea1898a63284081c443a8634d8843c0522f10ea1963a692d84aa8443a8658109c25452ba10ea14a82936340810043a8634d883bc0522e10ea17794e86d82fce043a864010843c02cde10ea1a20c2a053080fc43a848c2f8f9642d1910ea1a5406571a3519043a85ba9a68accee8410ea18394df6b32025043a86329aa4c05292b10ea1a511aa0590b0bc43a860e307d97c203310ea184255f6b40808843a85f6108425452bb10ea174a0e26de44c3843a85de468fb78810810ea1718bdde83051a843a8474298d14c151410ea17505a32de0540443a86930195c65349410ea19590270943030443a869465963a8d4d110ea16f1a9a28a0b0a443a86580a99194528a10ea145059bc6a14b4443a8626d88138c200a10ea1988c258900519443a86049098c81094310ea1a499658ea3836043a85de3475250c0bb10ea17811aa0de1d4c843a8568466f268a6d110ea19626aa1024ac8443a852890902e8cb1b10ea18125659134d50843a86580a99194609110ea14a8293465081c043a86580a98994609010ea16f1c5b08a0b0a443a8692de993a4ee6b10ea1718e9d253050a443a866320a5408be5a10ea19946a89022c94c43a8694b3a2251126410ea11d0c2045f0841c43a84742f7816414ea10ea171a25d2b332a5443a85c65974a0c686410ea16c19658e33850843a850610899c05f1f10ea17485a94de084e443a85d27177a28202f10ea1388bdde830838843a86560a988d05e5f10ea1812261c6a1485843a862889873a908df10ea1960ea89021a45043a86860a994502d0f10ea142042887014d2443a86942f993bc52d110ea1a48be651f14c0843a85e03475190c08a10ea18f842267017a0c43a8688899c3a508d810ea145042106414bec43a863e29a4bec5f2b10ea17d842106414a2843a8568295d14c5e5f10ea1320be5690084e043a85f6408cb6068ea10ea16c2260eea4245043a860e0a98c50214410ea1779c23ed73540443a85a2166e9a8528910ea14a17ddeba1a3a843a85286077ad068e310ea135040c840050d043a86322f8f9642c4610ea18c8d1f6ea2036043a86340a80ba820d710ea16b8a5a259080e843a85666a98a51072b10ea16ba260eea41c5043a8694dd98ba82c0a10ea195ace6294419a843a85288395acce33810ea15099128770805843a86591aa5408c86a10ea1a2226711a41c2043a868870a4a0c202810ea15d19234944848043a850610a21c05f5010ea18d1c23e89080b843a8694d89c3bc522e10ea17d98202341802843a85a2406b9a8b48a10ea14218168902d2e843a8686909c3bd08d810ea1a1c0a65194222843a86049098c7d094210ea15a10286a13054043a86711aa4c38201510ea1200c1de5a083a443a861090871c0c04610ea12982a283a1848443a866519a1c09148410ea1a4c1e631950a6c43a85f64083a50b4ba10ea1a490286a12d2d443a8634308f968203f10ea1a4bee571f2d18043a8662e9a234574b510ea19021286fb484a843a852016871a85f0110ea18110240d81d3c043a86a0baa5285207110ea19905a94de053a843a85e053a2360c13910ea1a224262f041b4043a866520a1c085e2210ea18105a1c6a14a2443a85ae3495ba8814a10ea195a86a0d74a3bc43a8568706ba6908d110ea1a18c2a0840b1dc43a86946495c68d50110ea1959dea0de323c043a85e01690378210810ea19c482a10e2011843a86706095a40806310ea1a810270ef2337443a86a0719c480ef0e10ea19c3c288d74820c43a8688d198bc1089010ea17821288d1484c443a8688d1993c1089110ea1959c2a0d7323c043a8694de95ba82c0310ea13b8c2a0840b50c43a85baa16bae88c5910ea198c8295014822843a85283a4d190807010ea18c8d228942d2d443a864029a54085f3210ea1962ce7094421c443a86569aa8405292010ea1a82ce889a2f8e843a85e00a750e85e5910ea14a14df6b32041c43a861c408417c2c2f10ea1448bd065f1494c43a85de9aa8345292c10ea1993c288d11788843a868890a82ccc89310ea1a836258f050a5443a8640b38a26cbe3b10ea1a182a64e30b37843a85a2647dba4d51910ea178029c63a1794843a85ae9083bbd151910ea1873a626de5d2d043a85685a5d210c09010ea14210286702d52443a852016871a8610210ea195b8e86de1a11c43a8604708426908b410ea18720e26de483c043a867094962cce28410ea174ad226de5d43843a8604de99439b13810ea16c1aa04ef3847c43a86580a988d0605f10ea11a0c2585f054c443a86646496228745a10ea16f0d256e323d0c43a860ee989b5d74b410ea171991d2841a16843a8574845a240b46010ea14d16664ba234fc43a85080a719a852e810ea19c16a92d82fbb843a8656e3a1b5c684010ea18f85a32461796443a8686fb95c64a65910ea1a1c0a65192996443a8692de993a48c3a10ea16c02a04e30844c43a85d277a4b74c92a10ea1599c60e9441be843a85deb371a6cbe3b10ea16e981ae90231c043a85d29077ae8c89410ea18c9c23e8a2018043a86269a8fad0746010ea17490232d81d40843a852884962d0d53210ea1780d1c6643020c43a85143a99190b52c10ea16ea29aeba3ba8443a86326489a5114b410ea16e9020eef2347c43a8534608fad0751310ea15d1c2709a454c843a85de468fb74810710ea148059ba711836043a86103081180203a10ea18a1aa40841d98443a85e00a750e85c5810ea16c19258f03854043a86029595c4d374310ea18f85e26771720843a86631fa4c045c2810ea16b8ee02ea20c6843a86026595c50d74410ea19004234401716043a84a6118a104531a10ea184196571438d0c43a86a010a21c05c8210ea18face26a11704043a8512476e9c4b2d710ea180bc240d7359c443a84e23b4d994829510ea1418ee026529bec43a86289b902cc765f10ea183bbe32d7170a043a85ba5368acc8e9b10ea18fba6931377d0c43a8688d198ba4a65810ea1a4bbe871f74c4c43a8662efa1b445c2210ea198a0e890144c6843a85ba836bacceea110ea1a837662f03b9ac43a8602418d35c76ea10ea1a82ce8aa11704443a868a9ba52cc765810ea16bacdbaa1419dc43a85ba596ba248e7110ea1652cdba942991c43a860ef08d35c5c2810ea180baa34d70504043a84d6538120c830810ea168a5658e94dd2843a86626596224765a10ea18fb7a10ef2310043a85b094963bd435010ea15982a289b1748043a84d647388ec2e1110ea13294e58831dcc843a851211751c45cef10ea15984628a11747c43a85660a8a2685d1f10ea150a0e10b33bc3843a8640a1a8421373210ea19c48287081708443a85b059843a8a71410ea1a82ce8a9a1702843a8604b387268a64610ea19c4829508170a043a86109b99481435010ea1902ce28941700c43a85de0a719a85c8210ea14d20e64b33bcfc43a85661171a845cee10ea1718b9e0b30527043a863e898c9dc5c1610ea14485dd277173b843a8536344a91c141710ea16f02a64e30bd1043a85deb371a505c0310ea1749de92de35cc843a8658109c190448210ea17db8e26d8329c843a852a227dacc210710ea14491e1c712cc2043a85123b751acbef010ea19008a86fb17cac43a85063b719acb2e910ea1719de84de32cac43a85426b4d9dc824710ea17d8460e651120843a8692de95ba4ee6410ea17185e26df08c2443a8602647da0c745310ea17197ddeb31da6c43a8686d198bbc442e10ea19c3be86d72f94843a861c6b98c4cef4210ea19547e92fb2f96843a8656e3a135cca7010ea17788a86d117cc843a8658b39c254441010ea19638e86d1329a843a8658b398a54440910ea1a1c0a6519110a043a85666571a5512e910ea1598d1c6952fbc043a85d25f77a24746a10ea1418ee286b2cc6843a86865fa82cc8ea810ea14491e32772fc7c43a868677a820c8e6010ea135118e03a0b04043a852822962cc2d3f10ea17826aa0d14acb043a86869aa82ccd49010ea1842261c712c91c43a86705999224826b10ea18405e34de08ba843a8566178725444fb10ea16f2261cea41c5043a8610899c469074410ea18a17e40b31da6c43a85d45f78224686410ea15985a1c94113ec43a86890299468442810ea1a20d255141d40043a84be176e9045ed710ea168acdba9b1105843a853646508ec2c1110ea1a234662f0110b843a8602f08d3445e2910ea18a34602ea110a043a86a083a21c05e1010ea144919ba702cb5c43a85e022a23445f3210ea159859ba941132843a865714a2420684110ea14d17ea0b31cd0c43a85bc296c1642c4010ea1598d28a942fd4443a86025a7da28726310ea168981ae391803c43a84d46099240813810ea15a00e289517c8443a8568038a2505f2010ea19c25258b32014c43a85bc406c1802c3010ea16c119ba702d22443a865653a2becb31b10ea12d05e34471848043a8634037dba820d810ea1963aa94d80183c43a85bc306c1802e4110ea18411e40de20bc043a85ae906e9c4c04710ea13b982a08a23d2843a86283090210066310ea16e9a9a2902398443a8640b48a250c03410ea18097e63202cd2843a85ba2f6b97c2e4110ea18391e40dd20bc043a86105f9c480b34a10ea18d345f6ea1d0d043a8602f18a3445e2210ea16e9a9a2890b0a443a85063a80990a6fb10ea1779c2a0d7354c843a8632538a100521110ea16c165bc401485843a8658f0a837cc87710ea1900ea04f02036043a85ba306897c2c3910ea1a526aa0ba3524043a8664409c1a8c09010ea1951c2a1073248443a85ba30652402c6310ea14805dba641832843a86344090164202f10ea175191e08a018bc43a86589098990600910ea1320c258900bcfc43a86889ba52d0745910ea18d14e28411484443a863241899c4b08210ea1960ea626429a0843a86343b8a1acb08210ea174995c69544acc43a860e657da24222910ea19014a28401784443a861047871c4a48210ea1a1b7a64e3238ec43a853652992cc8f3f10ea199042703a1416043a8528588cacc691410ea190191f6f03534443a8632957dba536d110ea18991e870e20ce043a860e9b98c81435010ea1808460e3b1416043a85a25898ba4a74410ea16e8460ee30bc4c43a86866595b8ce2d710ea18fa2632702f90043a86a00fa51c0608b10ea1962ce70942990043a86048a841a8b44010ea18120e106a2990043a869508994681e0910ea19622670641484043a85b00a8138c1f1210ea14a0293434078fc43a85b00a813a81f1910ea16c22a10ea4245043a868ad89c3a8a65810ea18a37a1cea5a2e843a8628de873a9068910ea1870a5f6890a98843a85bc306c1802a3f10ea1a5026651a0b43c43a8534164a118123310ea18d1aa408a048bc43a86889aa82d0122f10ea1813061c9a1805443a852015871a4610210ea19c24e58ba1f96843a84d233318fc120f10ea1750cde05a018c043a847e30a81681f4a10ea11983cc63f049a443a860415871a4609010ea14200e28631848043a85200f9c18c612c10ea1198c2586004cc843a86105a812287e6910ea195b066294489a843a8576706ba6916d110ea14d185a2c12337443a85d4b58a345770110ea16c119ba7030a4043a86629195b04d49410ea16091a1c9a30c0843a86583a99190c29110ea1458d1d46430bc043a86043496450754410ea1719a9de84050c043a84e061a8210814310ea1a8469d4844210013448a3c0e06a2d16800738432b80ad120902d4c60e9545210c0602098f50a288c401d0c0609a42180c05a0b0416863d42fb753a8742f08469e0de380d0520a3b98f50ce228d84d1901532813a966701a040b263d43507db75065995c05d4772f94c76535432b80a40b41098c1d2a8a300c1825354350a5469660aa24e240ea4d0a5b053542b438168b4165d2290846200c12053543026f254800a95c51b09a1d05a8453543508d360800a96481d4701d040c853542b3381c0b2164d225064620040745354319380e86816a4c38c8402002a7053542fb6f0e8520a8d345a23417859de5354350750e82c16a5481ba460802a0e53543147525074108d3c166401a028be535432c59990800a9c251063a1a0a4b2535432b75224a62ea837566652c8a5505354349599ac8e2f95ba536772f88994535431a6f224762f813a9065f2c85ca653542702c94c2c038a1908c40178a642535433290469b0d89642204f075100685354332813a966709c451b09a350a01e535429145900740a5d9a8d4611a04128535432b5991880299c268b2530b01ca540692d8321005f32779c0b4100394a80d0d289023042a0ba321002c0b29581a82290803a29c0c8602d04082435451a6b9a85f0178990b240018d086a8a3ed85996610e34d17c520a216a1994212a8496409688a080a485a85f6b32c84226d74a97c52f0216a189bbd122f8fba5065f0b11885a86951444842711a7520c2cde216a199250e05f9c48134652cc6c85a8687027519259197820c142f216a1a4c1de084a23edd4a14825885a8514841a041687132168149b216a1781c06816a8378c840054c885a85ae640b029ba6a1a0bc205f216a19c378c83095c39de840844885a8566642c8592889419182070216a1719802c10a23788030054cc85a856670320592889419182059216a177accc82974a5112531796485a8664d8320c259026f240210e216a16e990600a68a4068160810085a85c6902d05a32dd420d060fb216a15a190b40a4da290834081c485a85c68a1d0c1deb4321681494216a18a374c01083bc1683b0b26c85a8688943802a58e34d1a820d1216a195a6cee41a4b5d2a6b23ba485a85ba944182a56ea599a82d4a216a17835d12537534506411702885a8610ea4a14e40d859994b290216a1719dcd65977225063b0b8b885a85bc9a2f889b0b33b8ec5e73216a18720cb21184379123b1134485a866446200c25870300e82c64216a168accc8466ea50e03a1103c85a85a2c132101ba94380e86015216a16f22480039c3a8c8590b52c85a8628d84a16a04ea5a900060a216a1a8469ba94a53ede0b32314c85a85c6dd4d905d2d75991c7659216a183b8d346480ba566701a16485a8657194811a930e351800e42202e33214c5cf0448d0520b21182719ac5c2978224a63b00108112d0e0341825108600883884786a0d82300e58f1200581c423c52c448be64652f8a47632543087494e04e32c84014325432c74ad264e34a9687632543136ba55f6e95a04052325432c750bea0de328a4ee32542fb7484226d74a8a56832542b43b829c69a45059d032542ba380c134902d04074325429a42059686a230c0c0325434a1d0c263202d0420e32542e34d041e0b43802922325432c4d042a0d84a829e232543027185a40de420292232542de35041b08a1d058b4325432c6f26a64d84a9188232543206f0a604f02c85874325425f2c829123a1a0bcc83254295380a6589a448426232542de1d0a604e92c85a3232543384aa1258b4480405e32542e96c181dede2d0402c32542e959829c69a44840e032543081a059f6de20029a2325432c4182a6514320a63432542b3320a52889298408032542ea1d04234f02002a403254349812d265144d168763254332200c28702300422632542843002a288a1d0c23432543448122a6514321686832543498a3628702751c0d432543143216a88fb450d25632542fb4da2a32d15a191c4325429a480a604ba380be1032542d81d05a04de200421032543086c05a04de38840d632542fb6e8420ed132058d432543206f192570e781aa6232543318d25295074d190e0325432c3b982a0de32169d232543144816a1cea42181bc32542dd200420ed71d05a0232543506e99256f048118c032542f05085aa0dd4a0425432542ea3504294d83202a5832543449c26e9532598405032542b33802a289a448423432543434d0d292e34a0e9d232543011a04257071d02a6232543438c8429313200588c32543073202a02891a040b23254270298590646200a4b232543504504264e9380c1a2325431f6ea11f6e3481dcca32542e368a41dedd420282c32542ea5999228f04a22640325431f6e9ae26d13b8b84432543134a1c23eb332100be325431974a0e26ef44964be3254350320a6591a380ba0e3254320599923494418b85032542d11a05a58de2002a7232542894191d66773896542325431a6c20e10f04494cbe32542f059995d495418b850325432c8402a65021a04074325429a1a04128701d028d432542e34a9c5deb332904be32543497191e86e93b8ecd632543495999658e34d225a232542b3350d1c694448e9d2325432c599aa64944488850325432c779dea0d83291c84325432c3b8eea1023291e4032543024a1c240d84d191e0325429a4484234b33802a28325432b80a2662fb41964a6325429a4197d66701c8bc1e325428430029c68a1c8c1d032542831d0a4d459298408032542902d059ba8a200c1ae32543077511a28dd3816908325432b750bea0d72c80c7e32543502d00e58ea230c1be32543017800df6ea1d0bcb432542944494d6664200a42032543144d0bea1015980e5432542ea4190228d7351660232543443800ea1143204242325431a599aa2894448e86832542d81d0be04f12c8423632543072d05a34dd200c1e032543505a9928894380c01e32543144d16a04ea5a919be32543144a169f6ea5a901b032543328d2ce890e4d0a02a32543507525294f04d0d074325432c841aa65023203c12325432c2002a64d81a059bc32542ef2302a3ee31d05a2632542ea200be40590881063285a25f084e07430020c660c69bc891a08a04ea59990b2164d94d509c0e05a1d059348a4211880105a14d50c1de1206e8402c21d42ef0538d362f5a08750a54149b32840e221d42d12cc05d4538a08750ba566e34aa24ca21d431344c1dd2836b88750bec1501328c12221d43195a44d288a3208750d25af2b749c0c821d43207552a28f0a208750ae8e1074d22a0221d431a2052a103a9908750d24d5434d2256621d433274d25bc3a2308750c7c15144d0c16a21d432c204e1285a5d08750b8cb4e9420d0c821d4349814b2329a4a08750cc9d3496f1acee21d43082fce23e59a488750cc8cb2c418284421d43496c4b1d2703208750c39b1388137a6421d431a35481143a3008750a28211a380be3e21d42fb17cae3e29a488750a685f1f5a02a2821d43010b438d42f4808750d0c5349298588c21d432b50d25ae947408750c1d07146ba25d421d429414bed74168708750a5120ef5d191d221d43491a4b1d4466f88750d10692c8a0ea0421d4344054ca28108408750cc8b54968981dc21d43074a3ed74402d08750d260f318d2853821d42f041d11bc909f88750c20c8fb418404421d43446bce1e0b46088750c507544810d25821d434417d4168105088750d1143505a0405e21d43444d541683a3008750cc8a744811824221d434414d28a6102008750d29af2b751c4ca21d4320235421c409c08750cca4150841a8e021d42d123379345a5d88750cb0e34a6c191d221d424018480a6108988750c69a30178168c021d423a18344c0106b88750b7860d8300588021d4344814c634844488750b448cdd4d1697421d42d130405e05a8d08750a242d0e350a60421d4294484816664898875097c2d0e200c21221d434a17d40b2162308750d113550598e8be21d431a1a450c8594188750a242138320a65821d432050d4210949588750cace1496b991d221d4307323ed12101488750a242cdd350a5a221d42642d46908348a08750b60c92c749c29221d42e923525bc3a9908750c4daf0774ad17421d42e9203bcb4101808750ba48d496e8ea6221d429a454c974709c08750c64210774859ba21d42ef083a4802f2c88750cc8692c2c8285221d43024a4b2329aa488750b5d292b77a86a021d430774c65ba100b08750acc8edd4a14d9421d43133847d06101788750a6909025a1c21021d431f4a3edde9a6888750c0915328ca128621d434345525686a4d08750ba42d196e8420e21d42ef083a480302d08750b5c692b719028621d42fb77c7da2944d08750c64c11f45100e021d4234183ecbe0a8008750d11294a599911221d42d15d37534290a88750c50b3087514db021d425908c2076298108750acc8edd4d94da221d432b44cc4ca591d88750a242f1a3b8ba3e21d42a123a6cee413588750c69a301780a45e21d435059d11422e0808750d416743508b81e21d42fb2cc0468290508750c39e11a6f0b85021d42530545074298d08750c21e11f6f0402a21d429529cb166419c087509a85d204482a3621d429a29c0966468708750d28ef504491cbe21d429a17541660aa288750d402d4a230b8b021d432c2ccc868290508750c38b3084491ce221d429b0ba548e0a1a08750bc166e34a8b80621d43020842074222908750bedbd2b873466221d430e4dc0966472988750accc9134a2263221d42fb71c4da2653588750c7ce307779ddba21d4264114b106109c88750c4db108748885021d4349324b1d2706c08750c68d520448e8be21d4289234fce0599c88750c21d5146c164a621d42de1136106173908750a84ca953b8442e21d429544c6966658a08750c39350259918a621d43142cc6906343208750b74e2d7448585021d424617d40b216a508750a50a72c598e66221d42831d4c8c8539608750ce075322f8405e21d42d701cadd410a588750a28750132169f621d42d73232914101488750cc5072b599ad2a21d42f023541ba3a9888750c5129205980c5c21d42dd4d345664629887509c0b2d744919ba21d42d71d344b2101488750c813550812525821d42ea323c112031708750c51af07752d17421d42ea0b465bc037d08750cb1213f320c02e21d4258084e074299988750c202d206f041e021d42e32c3a5663b4e08750c1ca501599053821d43434acb2269b8108750c81b102789007621d42a11747d66118a08750c4ce343839ae6221d4338184b1200f3188750a50e09a3203c1221d43318d52a0e090788750c05e1206b8241e21d4332184b0c0091988750ad468e34a185de21d430248438d4612388750d41f6dd4502a5701751dc60122966175268a62e0b4816646148280852943502c94c2c10a2918802f14840a588604b32c8be109a4197c5270216a199420a6299640906590819085a85bc65200c258ea381802d49216a18cad08c3089a68c05a0b0e885a866446200a658702c8e82c64216a16c2cc742f6f268be530811885a8602943802a57144d1a82144216a1991c06816a8378c840053c085a8695021a0426514321005283216a16ea1068307db8d205a0b46485a860e642302a02dd380d020d7216a14d20c6810599c0c8590522485a8626701a05a32e33211820e9216a144918200a751c0742e0b3bc85a8610ea238ba40de448ec226c216a199361666596421c69a44c6085a8628f06c05a40ea6f0882028216a18d2688003813a928460837c85a861cd8320be04de480400e422032b779c021506f1902c0921142599c0c8594d22506410390880d41664601d15285f0b0388478a40ea08451e0401494c64a84d45a08228803a1818064a866301204ae0e6a1d19064a85686a1826908600b11864a8640b42345134600b02864a848c40051c074340b19064a86a102084ca34701822864a84c05a0522874341819064a866495184b13460080fc64a84d4530820c803a1496464a8658f0454c9d4641802864a8665144d54204b4050c064a86647014d42048a0848464a85d46423469ba701a41c64a850860082d0c8401825064a8688d145529bc841d11c64a85285a082e8c8401824064a86a0dd084c5e0a10b26c64a85e0700b541bc6a084c864a84c8530520c74341496464a8688dd4a4ade0b30b0bc64a85d42f0b481bc290540864a8688943bd4166640b0b864a85666420251065f080bc64a85ba940836166640b21064a84c846051c074340b10064a85ba940835d74640b22864a85285a0546534341847c64a863e940546534341816864a856834182510860051a864a85d2700538d348a082d064a84e05a0b2288c401818064a8574640b375288a0835c64a850640149a8b253080e864a8640d159c1de09b2990464a8512530baccd64714a6c64a85a24708b74e23b1120864a85c6d120ba5ae3b110a064a8662fb08cae0e3b1114864a860ed141c05ae89110a064a8512831daccd6652ca5464a85143a181a8c05a0810064a848c40181c0c05a0b22864a860e3a0b405ba400835c64a85d4b323451ba9a2cc0464a85d44618541ba5a01ca864a84823b149acb05308a0864a8528830842166640b43864a86269b3bc7d666b2397c64a8536830baccd6471416064a86289a44c09d4b33836064a86891a3552a28641d0d064a84c8642d1001494452107434082d0a6a8602d72d0c1f6d1451802064216a199439b09596409bcb30808885a8566701d059ba9a3514c20d1216a183a29083495c5120702d54085a8534891a0416670321641483216a181166103a1484043a85a2b36ea68a64610ea18d35e02ea0802843a8662e3a1b74141610ea18a0a63453050e843a85d22f77964204010ea1990a6930217c7c43a86029595c4d354210ea15a0edc69a303b843a8602657da0c142210ea19604270951830443a85e00a718e8605310ea189a6a3eb31d17c43a8534404a1c0746410ea174829c63a1494c43a8528464d0d02c0a10ea11d0be025f0841c43a85a2347dba8751a10ea1a4ace86a1449c443a86890899450200a10ea1902128702484c443a85bc706c2288c5a10ea16c0d1f6ea2046443a860e848a36120f110ea18a1823eb41a24c43a86946099480b50210ea19c22a64ba3826843a8692de993a88c3b10ea19916a95023048043a865914a1c08683910ea12d05a94461854043a86a0b4a2268c03a10ea1a80ea64f02337843a84c82996228213910ea15a0a5748417a4043a866429a54085f2010ea1a511aa05a0b0c043a86a064963c0eedf10ea1a8252592050c2443a86a03aa2268c0b410ea1200be40590846843a85ba109c3c02d5110ea11a0a5f6590540443a852889a52ccc94410ea12f859ba4017b5c43a85f61083990528910ea16b82a02ea0846843a84e030a8210214410ea16b99256f03854043a85f60a808d0525910ea17184226d70540443a85bc3a993c08d5010ea16b82a02e30844c43a84a60a718e860f010ea1960ea64642d22843a863e3a89a68c0b410ea1a202a64e30835c43a84ee10509902c9410ea1748d1c6642d21043a863edd83bbcee7110ea15d119ba9a2d34443a8626efa1c7dd34910ea1380ba3e890846843a85de89749a85c0910ea1508baa0b308d1443a85c62e77acc22a210ea1350d0c8400504043a861c0a98c502d4310ea14a889f6b30bc3843a86589aa8409292010ea18d361f6ea0800c43a84ca227da0c230810ea18716634de2fbc043a84d6228120c2f0f10ea168acdba9a1105443a8528227dacc2d0e10ea1a23ee571a110a043a85ba706ba408c6010ea19919258831d14c43a8520466e9c0c0d710ea18118265202d52843a86a09496481350210ea16b94da283201a843a8634848a190b43410ea145119bc702d36043a84e02fa8228214b10ea1a819254f03835843a848c30a814c2d4310ea1a805a86461814c43a852690a82e8c94b10ea19c26a64b33820c43a86340a813a820d810ea18c85e26471414843a85baa16baccee8310ea171a6ddeb31d97c43a86871fa4c4ddee910ea19943a71026f36043a8662d10b4b1ba6a0519464a866495384b134830808864a86711f324b21cf03837c64a85d4600b481bc5a0540864a8665141850e0460050e464a85d49023c81ba8a1a3e864a8566640b43928840842464a84e05f0b2248c401796464a8528830835d66640b37464a860e640b3edba710836064a85d2701a525c6642050c64a8632460552602340b4ac64a8692e30b50dd246050e864a85c69a083a568700522864a86264005465c63a083a464a8604e31847db084051c064a8568700538d348a083a464a85c664183bd08340810064a85f68a08465ae64183bc64a85deb335ba53683170a064a85664717b79365f1134464a85a2b33835d3489110a064a86589a2fd4204b31a45064a86710241cca1089110a064a86346a01c09d4640b37c64a84e05f2ca248c401785864a84d65f08a24823b1796464a85f6d71dc1da2652920864a8664d80b4b1bc6a0819064a8566642c829c694448e85eef216a1779482ee3238bc2031c43146c2691302752d0e01221261750c1e05a050e843a860e957dacc202210ea19591aa0de1a3c443a86929595ba534d010ea19c0c258900819043a852a53962cc753110ea18d1c23e8a080bc43a85e0708fb60c8fb10ea15a0d228942cc6443a84c8297da28210810ea18405a1c401797c43a85d42f78164143a10ea18c8c23e5a0b11843a8692609947cb50210ea14204288701854043a8664709c26914ba10ea1a20a69484081c443a86a0baa5269206a10ea1a825257204d40443a86a10e9c4808c4010ea17d84210641824443a86a10195c81349410ea1a24829514783a843a85ba706ba248c5910ea18d0d228642d21043a85e077a8374c92a10ea19026aa1014a4ac43a84b20a750e85ef010ea14a18240b41a45043a848c308f9682d1910ea171991e0831a18043a860210838e85e5f10ea1963a692d8321c043a8664e3a1b78141610ea1448420e6414bec43a86929496465350210ea1748d1c6642ca0c43a8474296896420d710ea1749c292d8324b043a8664efa8378d47710ea18fa2a32703010043a86588a99190b43a10ea18385a32dd083a443a86268a8cad0c89410ea1a21c2a083080bc43a8506348a190b31a10ea18125259204d54043a85c69477acc685f10ea1840a60459080e843a867016a537420e910ea1598edc69b2fbbc43a86580a990d0445210ea17dbaa34d11a0e843a85f63980a50a6b410ea16e9c1b0892316843a862894902d0062f10ea18d20e28642c8d043a85f6ea8d344060910ea14200e8a641854843a85c69574accca8910ea16b91dba712920843a8602657da0c765310ea1993c2a0de0485443a8640898d1a8be3a10ea174acce0e34d224200a192a1a4ce0c944962e8e0b5192a1a81908143781c068e3192a16e90021386c0e82d33192a1a8469294a90268c86a192a13210060944816820ba192a1718e82113749001519192a14a18020b4321006084192a18a3c1131a7520c5c28192a177accc8e94a20c5c28192a16ba6d12d1599c4b253192a1451186070301682c40192a16e9006107689802d01192a14d210c0b4380e86010192a1964513550812cc062e192a183ba8c91a6e9c00615192a17511861506f168072b192a17da402d0e328c01e31c431a29c5074290508750cc8532c2c8286821d434908510e02942087509c05349420428821d4332184b0c00a1a08750ba8211a6c02a0421d428a1a3a8c8607808750c5021448382a6221d430878481bc100b08750968211a200c24021d42f0053a874302d08750acce1074d20e0221d42530538c74297488750b8c5eef5a0293621d429a2d40974468708750acce1384d20e6421d42e34dbbd660a17087509682d19230c23e21d43131847d08103808750ba460ef2d0408021d432c5a4c928843508750d2605328f8a45e21d430e77c65bc2e140875099044fb418421021d429a08254e00a3288750ba8d6f0448ecbe21d42830b378d4226888750c08211a6c029d421d430259c3934220a88750a690732599c27021d43384d4c974704508750bc006ea320c11621d43431dcc5c6476e88750bece11f6c191e021d42dd4db4566472988750c2061023003c7221d428323100e059298585232542b3380c1349042040d632542942f8416664200bd0632543383202a64891a040b232543132302a3ee31d059de32542e92002a32e31d0422632542de42041b0b4320592832542dd380d20ee33211a2632542b3380a534892984074325426a2c94d06401d0a420325429b298b9deb31d8a5d432542b32000e28942f8424232542b435191288a420e8b432543016b94c52fb68a0cb2103210b50acc8c3917a68be590b02c84605348941859bcb3381a852d8216a199420b4309640914600819085a8664d8234b1bc701d19064a85143a1a190c05a050c064a8626e905465c63a0810064a85c69a083a566700522464a8566640b37528830835c64a85663b14ba93653173bc64a8566700538d3489083a464a850860082d0e03a1826864a86a0d795bc0e06410ea14d182a0b41d51043a86a10296481349410ea1380be3e8a0846843a856864a2251154a10ea16c059bc401818043a86100a99450214410ea14d21204b33841c43a85742f5a240528410ea1a816a94461805843a85d416a5374153110ea1a805a94461796443a8480306c1802cde10ea171991d2831a16443a86262f8fa0c207010ea18982a04e30836043a85f6168725060c110ea19602a64341818043a86a010a21c0608410ea14a02934340b11843a85342e8facc151410ea16f04210f00b48043a86706496224202910ea14a88a58b30bcfc43a86a0dd98bc08c3a10ea1781c2a0d7324ac43a86a0d8963c0e06410ea18385a40dd083c043a85a2586e8ec521810ea17505a94dd01ca843a8640d8813c0803a10ea1a21c2a084080c043a8664ea38525b08a050a464a86109a44c0966702c94c64a85285f052cc72341794864a85ba940835d66640b20c64a852889082ccc8401494c64a8602ea32469ae6a0183c64a84d4602d228803a1804064a8604ea32469b06a0183c64a84be520bacc8e4117a8864a8658de054c9b0340b10064a84ca297da24150010ea17185a86de054c843a86926496468e10910ea1a805a94771822c43a86946095c80b4fb10ea195bc2a0d7321c043a84e02f8fa0c211310ea1718a5d253050e843a85d2168cb78210810ea16e8c1a2900b1a843a85c66b74a0c142810ea132169f68a1d40443a85ae466e9c0b28910ea14d0d128460505843a84741635118207010ea18a1aa4084050c043a84743418190c05a0522864a856870182690860080e864a85663414ba92853173bc64a852853082ccc84014a2464a867016a5438211a10ea1320a5f6890841c43a85ba1083ba42d1910ea19626a93024a46443a86a064963c0e0d810ea1899c23e84080c043a8528898caccc91310ea18f84226701821043a85080a719a860ef10ea17184288d7054c843a84e02fa820c214410ea17d8420e641824043a84e02ea8224214b10ea18a25240b31a17c43a85deb371a6c5c0a10ea16f1c5b0832394c43a8634d8813a8200a10ea14d17ea0b31d51043a85b003963a8214b10ea1230c2a05a0b52843a8468164a118149a10ea14d97c44d15991c5ede192a1381802c8a23100605a192a12c14c2eb32390452a2192a1a21c29284080a443a85d46478228686010ea1a804288a1182d443a86343090168204010ea12c859bc4014b6043a86a06495bc0e0d710ea1480420e64183ec43a85ba1083bc02d2010ea11d0a604590842043a8658f0a8360c87010ea13288a588308ce443a8664539620c746410ea14d20e02b33841c43a8506038a1905f2110ea1961c2a0d8323c043a8520166e9a860d110ea14d1002c94351182064192a16c254152c71a682142192a14521020b4381905293192a1301682c8a231006070192a13216814d1450d020d7192a1a240a59141d0d043a861c29812e82c9b10ea14204226701847c43a85c616a1b74153110ea1990d25860050c043a85063471990b2e910ea11a0c25860054c843a84c8307da40210710ea19c0a658890819043a85663471a50beef10ea16b9a9a2832014c43a8568641825108600810064a856664182512084081c464a86645aa4c08c11f10ea1a20bea083081c043a8688a1a82cc202e10ea130042103a1840843a85c66478210686110ea11d0d02c64231001470192a17184288d8054cc43a85d46478224685f10ea1320a65889084e043a8508038a190612110ea16f02a64ea0b52843a84c80a350d0204010ea1961c292d8323a443a84743081180210810ea159992889444d2843a848c0a4d0d02c9410ea16f02a64e30b50c43a84c85f0522474341796464a85666417a51065f0810064a84b2530520c72341498c64a8520109c1905f2b10ea19604270641824043a86a010a21c05e8310ea1320c25890084e043a84c8164a1dc20a110ea1200a5b0590b37843a84e01635118203a10ea13b8be3e830b44843a85c61089b60150210ea1a805a94461816843a85e08a75190c03410ea1781c2a0d8324b043a84c8600522874341816864a860e297da24206410ea1420d1c6642d3a443a85de89749c45c1010ea16c059bc401114843a84800a350d0206410ea1a222a92b43224c43a848c10380e82c6a10ea16e8c1b0900b1c443a860e307da40206410ea196042706414a2443a85e08975190be3410ea14a1c13464200e843a84c85a0522874341818064a8508348a190b51a10ea17785dd2471716043a85b0836f1c0441510ea1a20c2a084081c043a84b40a750e860f010ea130059bc401836043a85b0166f100525910ea1480427064184b043a852810509902c7710ea13002a6434184b043a85a2116b8ec445210ea168a0dae6b1104043a85e003751905e8a10ea14d19128701d10043a84e0308fa10211310ea13802934650825443a85143418190c05a050e864a85d43078168063310ea11a040c840051a843a85b00a813a8211a10ea1
def t444 : ℕ := 0x376be375b7374d4373fa37320372463717e370b636fee36f2f36e7036dba36d0436c4e36b9836ae236a2c36976368c03681336766366b93661536571364cd3642936385362e13623d36199360f53605135fad35f0935e6535dc135d1d35c7935bd535b3135a96359fb35960358c53582a3578f356f435659355c735535354a3354113537f352ed3525b351c935137350a53501334f8134eef34e5d34dcb34d3934ca734c1534b8334af134a5f349cd3493b348a93481734785346f334661345cf3453d344ab3441934387342f534263341d134148340bf3403633fad33f2433e9b33e1233d8933d0033c7733bee33b6533adc33a53339ca33941338b83382f337a63371d336943360b33582334f933470333e73335e332d53324c331c33313a330b13303132fb132f3132eb132e3132db132d3132cb132c3132bb132b3132ab132a31329b132931328b132831327b132731326b132631325b132531324b132431323b132331322b132231321b132131320b13203131fb131f3131eb131e3131db131d3131cb131c3131bb131b3131ab131a31319b131931318b131831317b131731316b131631315b131531314b131431313b131331312b131231311b131131310b13103130fb130f3130eb130e3130db130d3130cb130c3130bb130b3130ab130a31309b130931308b130831307b130731306b130631305b130531304b130431303b130331302b130231301b130131300b1300312ffb12ff312feb12fe312fdb12fd312fcb12fc312fbb12fb312fab12fa312f9b12f9312f8b12f8312f7b12f7312f6b12f6312f5b12f5312f4b12f4312f3b12f3312f2b12f23a2f1c32f14c2f0d52f05e2efe72ef702eef92ee822ee0b2ed942ed1d2eca62ec2f2ebb82eb412eaca2ea532e9dc2e9652e8ee2e8772e8002e7892e7122e69b2e6242e5ad2e5362e4bf2e4482e3d12e35a2e2e32e26c2e1f52e17e2e1102e0a22e0342dfc62df582deea2de7c2de0e2dda02dd322dcc42dc562dbe82db7a2db0c2da9e2da302d9c22d9542d8e62d8782d80a2d79c2d72e2d6c02d6522d5e42d5762d5082d49a2d42c2d3be2d3502d2e22d2742d2062d1982d12a2d0bc2d04e2cfe02cf722cf042ce962ce282cdba2cd4c2ccde2cc702cc022cb942cb262cab82ca4a2c9dc2c96e2c9002c8922c8242c7b62c7482c6da2c66c2c5fe2c5902c5222c4b42c4462c3d82c36a2c2fc2c28e2c2202c1b22c1442c0d62c0682bffa2bf8c2bf1e2beb02be422bdd42bd662bcf82bc8a2bc1c2bbae2bb402bad22ba642b9f62b9882b91a2b8ac2b83e2b7d02b7622b6f42b6862b6182b5aa2b53c2b4ce2b4602b3f22b3842b3162b2a82b23a2b1cc2b15e2b0f02b0822b0142afa62af382aeca2ae5c2adee2ad802ad122aca42ac362abc82ab5a2aaec2aa7e2aa102a9a22a9342a8c62a8582a7ea2a77c2a70e2a6a02a6322a5c42a5562a4e82a47a2a40c2a39e2a3302a2c22a2542a1e62a1782a10a2a09c2a02e29fc029f5229ee429e7629e0829d9a29d2c29cbe29c5029be229b7429b0629a9829a2a299bc2994e298e029872298042979629728296ba2964c295de29570295022949429426293b82934a292dc2926e292002919229124290b62904828fda28f6c28efe28e9028e2228db428d4628cd828c6a28bfc28b8e28b2028ab228a44289d628968288fa2888c2881e287b028742286d428666285f82858a2851c284ae28440283d228364282f6282882821a281ac2813e280d02806227ff427f8627f1827eaa27e3c27dce27d6027cf227c8427c1627ba827b3a27acc27a5e279f02798227914278a627838277ca2775c276ee2768027612275ad27548274e32747e27419273b42734f272ea2728527220271bb27156270f12708c2702726fc226f5d26ef826e9326e2e26dc926d6426cff26c9a26c3526bd026b6b26b0626aa126a3c269d7269722690d268a826843267de2677926714266af2664a265e5265802651b264b626451263ec2638726322262bd26258261fc261a026144260e82608c2603025fd425f7825f1c25ec025e6425e0825dac25d5025cf425c9825c3c25be025b8425b2825acc25a7025a14259b82595c25900258a425848257ec2579025734256d82567c25620255c4255682550c254b025454253f82539c25340252e4252882522c251d02517425118250bc250602500424fa824f4c24ef024e9424e3824ddc24d8024d2424cc824c6c24c1024bb424b5824afc24aa024a44249e82498c24930248d4248782481c247c02476424708246ac24650245f4245982453c244e02448424428243cc2437024314242b82425c24200241a424148240ec240902403423fd823f7c23f2023ec423e6823e0c23db023d5423cf823c9c23c4023be423b8823b2c23ad023a7423a18239bc2396023904238a82384c237f02379423738236dc2368023624235c82356c23510234b423458233fc233a023344232e82328c23230231d4231782311c230c0230642300822fac22f5022ef422e9822e3c22de022d8422d2822ccc22c7022c1422bb822b5c22b0022aa422a48229ec2299022934228d82287c22820227c4227682270c226b022654225f82259c22540224e4224882242c223d02237422318222bc2226022204221a82214c220f0220942203821fdc21f8021f2421ec821e6c21e1021db421d5821cfc21ca021c4421be821b8c21b3021ad421a7821a1c219c02196421908218ac21850217f4217982173c216e02168421628215cc2157021514214b82145c21400213a421348212ec2129021234211d82117c21120210c4210682100c20fb020f5420ef820e9c20e4020de420d8820d2c20cd020c7420c1820bbc20b6020b0420aa820a4c209f02099420938208dc2088020824207c82076c20710206b420658205fc205a020544204e82048c20430203d4203782031c202c02026420208201ac20150200f4200982003c1ffe01ff841ff281fecc1fe701fe141fdb81fd5c1fd001fca41fc481fbec1fb901fb341fad81fa7c1fa201f9c41f9681f90c1f8b01f8541f7f81f79c1f7401f6e41f6881f62c1f5d01f5741f5181f4bc1f4601f4041f3a81f34c1f2f01f2941f2381f1dc1f1801f1241f0c81f06c1f0101efb41ef581eefc1eea01ee441ede81ed8c1ed301ecd41ec781ec1c1ebc01eb641eb081eaac1ea501e9f41e9981e93c1e8e01e8841e8281e7cc1e7701e7141e6b81e65c1e6001e5a41e5481e4ec1e4901e4341e3d81e37c1e3201e2c41e2681e20c1e1b01e1541e0f81e09c1e0401dfe41df881df2c1ded01de741de181ddbc1dd601dd041dca81dc4c1dbf01db941db381dadc1da801da241d9c81d96c1d9101d8b41d8581d7fc1d7a01d7441d6e81d68c1d6301d5d41d5781d51c1d4c01d4641d4081d3ac1d3501d2f41d2981d23c1d1e01d1841d1281d0cc1d0701d0141cfb81cf5c1cf001cea41ce481cdec1cd901cd341ccd81cc7c1cc201cbc41cb681cb0c1cab01ca541c9f81c99c1c9401c8e41c8881c82c1c7d01c7741c7181c6bc1c6601c6041c5a81c54c1c4f01c4941c4381c3dc1c3801c3241c2c81c26c1c2101c1b41c1581c0fc1c0a01c0441bfe81bf8c1bf301bed41be781be1c1bdc01bd641bd081bcac1bc501bbf41bb981bb3c1bae01ba841ba281b9cc1b9701b9141b8b81b85c1b8001b7a41b7481b6ec1b6901b6341b5d81b57c1b5291b4d61b4831b4301b3dd1b38a1b3371b2e41b2911b23e1b1eb1b1981b1451b0f21b09f1b04c1aff91afa61af531af001aead1ae5a1ae071adb41ad611ad0e1ac581ac0e1abc41ab7a1ab301aae61aa9c1aa521aa081a9be1a9741a92a1a8e01a8961a84c1a8021a7b81a76e1a7241a6da1a6901a6461a5fc1a5b21a5681a51e1a4d41a48a1a4401a3f61a3ac1a3621a3181a2ce1a2841a23a1a1f01a1a61a15c1a1121a0c81a07e1a03419fea19fa019f5619f0c19ec219e7819e2e19de419d9a19d5019d0619cbc19c7219c2819bde19b9419b4a19b0019ab619a6c19a22199d81998e19944198fa198b0198661981c197d2197881973e196f4196aa1966019616195cc1958219538194ee194a41945a19410193c61937c19332192e81929e192541920a191c0191761912c190e2190981904e1900418fba18f7018f2618edc18e9218e4818dfe18db418d6a18d2018cd618c8c18c4218bf818bae18b6418b1a18ad018a8618a3c189f2189a81895e18914188ca1888018836187ec187a2187581870e186c41867a18630185e61859c1855218508184be184741842a183e0183961834c18302182b81826e18224181da1819018146180fc180b2180681801e17fd417f8a17f4017ef617eac17e6217e1817dce17d8417d3a17cf017ca617c5c17c1217bc817b7e17b3417aea17aa017a5617a0c179c2179781792e178e41789a1785017806177bc1777217728176de176941764a17600175b61756c17522174d81748e17444173fa173b0173661731c172d2172881723e171f4171aa1716017116170cc170821703816fee16fa416f5a16f1016ec616e7c16e3216de816d9e16d5416d0a16cc016c7616c2c16be216b9816b4e16b0416aba16a7016a26169dc1699216948168fe168b41686a16820167d61678c16742166f8166ae166641661a165d0165861653c164f2164a81645e16414163ca1638016336162ec162a2162581620e161c41617a16130160e61609c160521600815fbe15f7415f2a15ee015e9615e4c15e0215db815d6e15d2415cda15c9015c4615bfc15bb215b6815b1e15ad415a8a15a40159f6159ac1596215918158ce158841583a157f0157a61575c15712156c81567e15634155ea155a0155561550c154c2154781542e153e41539a1535015306152bc1527215228151de151941514a15100150b61506c1502214fd814f8e14f4414efa14eb014e6614e1c14dd214d8814d3e14cf414caa14c6014c1614bcc14b8214b3814aee14aa414a5a14a10149c61497c14932148e81489e148541480a147c0147761472c146e2146981464e14604145ba1457014526144dc1449214448143fe143b41436a14320142d61428c14242141f8141ae141641411a140d0140861403c13ff213fa813f5e13f1413eca13e8013e3613dec13da213d5813d0e13cc413c7a13c3013be613b9c13b5213b0813abe13a7413a2a139e0139961394c13902138b81386e13824137da1379013746136fc136b2136681361e135d41358a13540134f6134ac1346213418133ce133841333a132f0132a61325c13212131c81317e13134130ea130a0130561300c12fc212f7812f2e12ee412e9a12e5012e0612dbc12d7212d2812cde12c9412c4a12c0012bb612b6c12b2212ad812a8e12a44129fa129b0129661291c128d2128881283e127f4127aa1276012716126cc1268212638125ee125a41255a12510124c61247c123e11234f122bd1222b1219912119120991201911f9911f1911e9911e1911d9911d1911c9911c1911b9911b1911a9911a1911999119191189911819117a21172b116b41163d115c611558114ea1147c1140e113a011332112c411256111e81117a1110c1109e1103010fc210f5410ee610e7810e0a10d9c10d2e10cc010c5210be410b7610b0810a9a10a2c109be10950108e21087410806107981072a106bc1064e105e0105721050d104a810443103de103791031d102c11026510209101ad10151100f5100991003d0ffe10ff850ff290fecd0fe710fe150fdb90fd5d0fd010fca50fc490fbed0fb910fb350fad90fa7d0fa210f9c50f9690f90d0f8b10f8550f7f90f79d0f7410f6e50f6890f62d0f5d10f5750f5190f4bd0f4610f4050f3a90f34d0f2f10f2950f2390f1dd0f1810f1250f0c90f06d0f0110efb50ef590eefd0eea10ee450ede90ed8d0ed310ecd50ec790ec1d0ebc10eb650eb090eaad0ea510e9f50e9990e93d0e8e10e8850e8290e7cd0e7710e7150e6b90e65d0e6010e5a50e5490e4ed0e4910e4350e3d90e37d0e3210e2c50e2690e20d0e1b10e1550e0f90e09d0e0410dfe50df890df360dee30de630dde30dd990dd4f0dd050dcbb0dc710dc270dbdd0db930db490daff0dab50da6b0da210d9d70d98d0d9430d8f90d8af0d8650d81b0d7d10d7870d73d0d6f30d6a90d65f0d6150d5cb0d5810d5370d4ed0d4a30d4590d40f0d3c50d37b0d3310d2e70d29d0d2530d2090d1bf0d1750d12b0d0e10d0970d04d0d0030cfb90cf6f0cf250cedb0ce910ce470cdfd0cdb30cd690cd1f0ccd50cc8b0cc410cbf70cbad0cb630cb190cacf0ca850ca3b0c9f10c9a70c95d0c9130c8c90c87f0c8350c7eb0c7a10c7570c70d0c6c30c6790c62f0c5e50c59b0c5510c5070c4bd0c4730c4290c3df0c3950c34b0c3010c2b70c26d0c2230c1d90c18f0c1450c0fb0c0b10c0670c01d0bfd30bf890bf3f0bef50beab0be610be170bdcd0bd830bd390bcef0bca50bc5b0bc110bbc70bb7d0bb330bae90ba9f0ba550ba0b0b9c10b9770b92d0b8e30b8990b84f0b8050b7bb0b7710b7270b6dd0b6930b6490b5ff0b5b50b56b0b5210b4d70b48d0b4430b3f90b3af0b3650b31b0b2d10b2870b23d0b1f30b1a90b15f0b1150b0cb0b0810b0370afed0afa30af590af0f0aec50ae7b0ae310ade70ad9d0ad530ad090acbf0ac750ac2b0abb40ab3d0aac60aa580a9ea0a97c0a90e0a8a00a8320a7c40a7560a6e80a67a0a60c0a59e0a5300a4c20a4540a3e60a3780a30a0a2a50a2400a1db0a1760a11a0a0be0a0620a00609faa09f4e09ef209e9609e3a09dde09d8209d2609cca09c6e09c1209bb609b5a09afe09aa209a46099ea0998e09932098d60987a0981e097c2097660970a096ae09652095f60959a0953e094e2094860942a093ce0937209316092ba0925e09202091a60914a090ee090920903608fda08f7e08f2208ec608e4608dd808d6a08cfc08c8e08c2008bd608b8c08b4208af808aae08a6408a1a089d0089860893c088f2088a80885e08814087ca0878008736086ec086a2086580860e085c40857a08530084e60849c0845208408083be083740832a082e0082960824c08202081b80816e08124080da080900804607ffc07fb207f6807f1e07ed407e8a07e4007df607dac07d6207d1807cce07c8407c3a07bf007ba607b5c07b1207ac807a7e07a34079ea079a0079560790c078c2078780782e077e40779a0775007706076bc0767207628075de075940754a07500074b60746c07422073d80738e07344072fa072b0072660721c071d2071880713e070f4070aa070600701606fba06f5e06f0206ea606e4a06dee06d9206d3606cda06c7e06c2206bc606b6a06b0e06ab206a56069fa0699e06942068e60688a0682e067d2067760671a066be0666206606065aa0653c064e9064840643a063f0063a60635c06312062c80627e06234061ea061a0061560610c060c2060780602e05fe405f9a05f5005f0605ebc05e7205e2805dde05d9405d4a05d0005cb605c6c05c2205bd805b8e05b4405afa05ab005a6605a1c059d2059880593e058f4058aa0586005816057cc0578205738056ee056a40565a05610055c60557c05532054e80549e054540540a053c0053760532c052e2052980524e05204051a80514c050f0050940503804fdc04f8004f2404ec804e6c04e1004db404d5804cfc04ca004c4404be804b9504b4b04b0104ab704a6d04a23049d90498f04945048fb048b1048670481d047d3047890473f046f5046ab0466104617045cd0458304539044ef044a50445b04411043c70437d04333042e90429f042550420b041c1041770412d040d1040750401903fbd03f6103f0503ea903e4d03df103d9503d3903cdd03c8103c1303bae03b4003ad203a7603a1a039be0396203906038aa0384e037f2037a80375e03714036ca0368003636035ec035a2035580350e034c40347a03430033e60339c0335203308032be032740322a031e0031960314c03102030b80306e0302402fda02f9002f4602efc02eb202e5602dfa02d9e02d4202ce602c8a02c2e02bd202b7602b1a02ad002a8602a3c029f2029a80295e02914028ca0288002836027ec027a2027580270e026c40267a0261e025c2025660250a024c0024760242c023e2023980234e02304022ba0227002226021dc0219202148020fe020b40206a0202001fd601f8c01f4201ef801e9c01e4001de401d9a01d5001d0601cbc01c7201c2801bde01b9401b4a01b0001ab601a6c01a22019d80198e01944018e80188c01830017d4017780172e016e40169a0165001606015bc0157201528014de014940144a013ee0139201348012fe012b40126a01220011c40117a01130010e60109c010520100800fbe00f7400f2a00ee000e9600e3a00dde00d8200d3800cee00ca400c5a00c1000bc600b7c00b3200ae800a9e00a5400a0a009ae009640091a008d0008860083c007f2007a80075e00714006ca0068000636005da0059000546004fc004b2004680041e003d40038a00340002f6002ac0026200218001ce001840013a000de000940004a00000
def s444_0 : St := ((0xf1e3f870e1c078f1fc3870e03c78fe1c3870e1c38000000070e1c00000003870e00000001c38700000001,
    0xf1e3f870e1c078f1fc3870e03c78fe1c3870e1c38000000070e1c00000003870e00000001c38700000001,
    0xf1e3f870e1c078f1fc3870e03c78fe1c3870e1c38000000070e1c00000003870e00000001c38700000001),
    0x1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x444_0 : PLift (ExclK d444 s444_0) := ⟨runQ_sound d444_right p444_right q444 t444 exk0 1
  0x0 (by decide +kernel)⟩
def s444_1 : St := ((0xf1e3f870e1c078f1fc3870e03c78fe1c3870e1c380102040f0e1c00810207870e00408103c38700204082,
    0xf1e3f870e1c078f1fc3870e03c78fe1c3870e1c380000007f0e1c0000003f870e0000001fc3870000008e,
    0xf1e3f870e1c078f1fc3870e03c78fe1c3870e1c38000000070e1c00000003870e00000003c38701e3c78e),
    0x2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x444_1 : PLift (ExclK d444 s444_1) := ⟨runQ_sound d444_right p444_right q444 t444 exk0 5
  0x151c53813784cf (by decide +kernel)⟩
def s444_2 : St := ((0xf1e3f870e1c078f1fc3870e03c78fe1c3870e1c3803060c1f0e1c0183060f870e00c18305c3870060c104,
    0xf1e3f870e1c078f1fc3870e03c78fe1c3870e1c3800003c7f0e1c00001e3f870e00000f1dc3870000470c,
    0xf1e3f870e1c078f1fc3870e03c78fe1c3870e1c38000000070e1c00000007870e03c78f1dc38701e3c70c),
    0x4)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x444_2 : PLift (ExclK d444 s444_2) := ⟨runQ_sound d444_right p444_right q444 t444 exk0 18
  0x54714e04de133c1ff49751f440dd0284064fe23704db2368cd583524d3a (by decide +kernel)⟩
def s444_3 : St := ((0xf1e3f870e1c078f1fc3870e03c78fe1c387000000010e1c780000038f1e38000001c78f1c000101e38708,
    0x3870e1c000001c3870e000001e1c3870e1c38010e1c7f0e1c038f1e3b870e01c78f1dc38701e38708,
    0xf1e3c000000078f1e00000003c78f0000010e1c38010e1c7f0e1c038f1e3b870e01c78f1dc38701e38708),
    0x100000000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x444_3 : PLift (ExclK d444 s444_3) := ⟨runQ_sound d444_right p444_right q444 t444 exk0 5
  0xdd83670c342fe (by decide +kernel)⟩
def s444_4 : St := ((0x71e3d870e1c078f1fc3870e03c78ee1c386020408010e1c790204038f1e38810201c78f1c408201e38708,
    0x3d870e1c00001fc3870e00008ee1c386061c38010e1c7f0e1c038f1e3b870e01c78f1dc38601e38708,
    0x71e3c000000078f1e00000203c78ee1c386061c38010e1c7f0e1c038f1e3b870e01c78f1dc38601e38708),
    0x200000000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x444_4 : PLift (ExclK d444 s444_4) := ⟨runQ_sound d444_right p444_right q444 t444 exk0 26
  0x290d23da8db2246c64b0decfec26108d01c4c3e4023509b41b8f063b00eb137e0d8f3128c3b2f84bd218a05ce (by decide +kernel)⟩
def s444_5 : St := ((0x71e3c870e1c038f1fc3870c03c70ee1c386000038010e1c78001c038f1e38000e01c78f1c008401e38708,
    0x870e1c000003c3870c03c70ee1c386060c38010e1c7f0e1c038f1e3b870e01c78f1dc38401e38708,
    0x71e3c810204038f1e40810003c70e204082060c38010e1c7f0e1c038f1e3b870e01c78f1dc38401e38708),
    0x8000000000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x444_5 : PLift (ExclK d444 s444_5) := ⟨runQ_sound d444_right p444_right q444 t444 exk0 27
  0x53ad8d4e327c9201aa84340f7d09b3fb098924bc713110c092435d06e3ac4e0737e0d442f84bd2263871818a05ce (by decide +kernel)⟩
def s444_6 : St := ((0x70e3c870e1c038f1cc3870c03c70ee1c384000000010e1c780000038f1e38000201c78f1dc30401e38708,
    0x10204870e1c008100c3870c004002e1c384020c38010e1c7f0e1c038f1e3b870e01c78f1dc30401e38708,
    0x70e3c00001c038f1c00000c03c70e000084020c38010e1c7f0e1c038f1e3b870e01c78f1dc30401e38708),
    0x200000000000000000000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x444_6 : PLift (ExclK d444 s444_6) := ⟨runQ_sound d444_right p444_right q444 t444 exk0 31
  0x53c40eb636c88cb19684390c3400540a0f753c90d1c10e4648426d0193fb0f063ac4df82f8469118dc62817745ce0ec83490bf82ef (by decide +kernel)⟩
def s444_7 : St := ((0x30e3c830e1c038f1cc3870c03c70ce1c304020c380102047b0e1c0081023b870c0040811dc30400200108,
    0x30e3c830e1c038f1cc3870c03c70ce1c304020c380000007b0e1c0000003b870c0000011dc30401e38708,
    0x30e3c830e1c038f1cc3870c03c70ce1c304020c380102040b0e1c00810203870c00408105c30401e38708),
    0x100)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x444_7 : PLift (ExclK d444 s444_7) := ⟨runQ_sound d444_right p444_right q444 t444 exk0 27
  0x5464117c439d0333dfc005138c2d7002859213a02dc438d09b2d54aa132ad0fa40a10193e34d583524cf9327cc90 (by decide +kernel)⟩
def s444_8 : St := ((0x1063c81061c01861841860803c608e18204020c380102047b0c1000810432000000410410000000610400,
    0x2083081061c020c10418608030408e1820402043800000479061800010431860800410411c20401c30408,
    0x1063c830800018618c3000003c608e1000002043801020411061800810411860800410411c20401e30408),
    0x402000000000000000000010400)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x444_8 : PLift (ExclK d444 s444_8) := ⟨runQ_sound d444_right p444_right q444 t444 exk0 501
  0x1b523f50f203ad88ae177830e053013c0014f153af0caf36a8c9f96248ae177830e4929196327d2b24385020b8d65840a4d0f36d0d19d466119344805f40de400447891883db0f1233d8c42328118e33d4cab24248af1a4c41d0da53b74d7534d439d03336f4dad2bf0aa22a4888620b03c70c4d189001091222bcdae3550ca52a4888610983134bd11eb46311814374f753c7cbe140812e437e00003f4cdb23dece1432bc3c70c4d1a0435d02837e11f10530141b8c0db822043680c3814c04f12fe422107840b901e36c9b4d4ec8db83538881209c30e0a4c3680345b4822b8881209c5de0c39b4322048270f0918495fc8270c39b3e45fc71b6ce4e17ac6811c6cd10f345e8f5400383420e3412116400044ecd3594bfd0e34224f7b384c8af20a03c30c3d03336e4cab22085df49511f13c849092a88af80da4693053041d407ae2b22b8881209c5de10703680c3814c04f10d46cbef6b0b7809a43cdb2a2a90e0f146010300112f041e90203810d5024488af177c3c30c3c42605351fa4374cb42c04aa7222c8310dc8daa2a90d4f2a748ae177841c0c3814c04f0df5a984d4f220441c0f083680c392e10000d583c48fde0000dad3db1197341445532a830e4d6119643890d242210783c80eb6327ce226c94db80c3924a465908841e102e4078fd43ad8db234500053ad8da9327cbd72064b520014eb636a4c9f2f5ca800014a9229f881c423507d40a0f1f0014dad35508730000fd336c8f7b0028876435d02837e11f10a390e2434902e4078db22a7cfd43c80eb6053013c0028a88421cd5021ccd05000081c3ad8c9f2f5ce22000081c4078eb636c8d1445c0e0836b8d546c80e1736f535d4c0d2f34078dad4ecc0003f4cdb23deda9e0f1c36d4d7534d4c0d2f84b910e7423507d40a11f10a390e2434902e4078db20fb0a8e22b887220605de0da030e9214a8e2420872206069210703c20fb0a8e22b887220605de0da2e262a4c8b3228c87720743c70db409a242087220606920f0811c0a4c8ae21c88180da00d145ad0e422b887220612f00da46930f0c5df36e441d0c3c14c0fb0a8e22b887220605de0da030e04f901e4eccf102a7cfde3dbcf2a21f0daa465cd050a390e2434902e4078db245e428e43890d240b901e327ce220a390e2434902e4078db23450ae91efc0003f4cdb2000081c1f0cf6c46688cd0000d4e327c00a21c47c7408136143ac9db (by decide +kernel)⟩
def s444_9 : St := ((0x30e3c830e1c038f1cc3870c03c70ce1c304020c3801061c7b0e1c01871e3a000001c78e18000001e38608,
    0x20830830e1c020c18c3870c03060ce1c304020c3801061c7b0e1c01871e3b870c01c78e19c30401e38608,
    0x30e3c830800038f1cc3800003c70ce1c000020c3801061c7b0e1c01871e3b870c01c78e19c30401e38608),
    0x2000000000000000000000000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x444_9 : PLift (ExclK d444 s444_9) := ⟨runQ_sound d444_right p444_right q444 t444 (exk1 x444_8.down exk0) 663
  0x1b6642210782a748ae209c81718e05de0da02fe247863817783680bf93584bf918c423507d3de4cf645dd0330fb108841e102e2a388ae206063817783680bf83ec2a388ae2060638177841c0da02fe4ec935847d0f7905300e733d87bf00007bd18a80053c40eb6327cbd70ed00001ef441c1a880001ef4df500007bd4b840001ef50f200007bd174002f00293484bb92df47d10eb18a05ce00151e543acf2418a05ce2a790fa33e413e00007bd0f080f2038802f1920000039c8cd00288711f1c5ec0ec8ea900007bd00bc9db000008d00d0f8a000030d039d06b00151e545f10fa43acf24345c91840a0d580014c4517751f4327c5ce002907d40a0f6f3c9000017b042604f11f43dbcf24327d0894ecc00531145dd173936147d10eb40a0db200290d741f50283c90df83db000547950eb40a0cf904f800547950eb3dbcf240028f6f3c910eb408000017745ce0da136136ca593178c5ce4edd24f439cfd93c40c9f96388ae1a70628178c5ce493d0dd4230f1a37f4ca435411976d84eb736b4ca031188b3228c88618b51a222cc881178d1e6463117c43ac89e4bc12e43c90f6c0c3c41d002907d40a0f6f3c908194af0b52002907d40a0f6f3c90a8000151e543acf6f3c9000a3dbcf240028f6f3c9107a35400052a4881c17745ce4d851f443ad02836c800a435d07d40a0f6f37e0f212d480000f0430e327d36147d10eb40a0db20c4069c4edd3034be10d740a0628bc090dd3550d0924348b3228c877207462d053014138112e437e0f216d710e73af0dbd36b4ca03118a9322cc8a3207462d6d5cca0311887720745e3479918c45f10eb17392f04b90f243db000a435d07d40a0df336c8d142ba47bf00151e543ad028001481c1f0cf6c3c908cd00290823dbcf24002887b208502043ac9db00246390000c9f1738000327c81817387bf356030003c80001ef535c43849200000a9c248108933e413d03900053ad8da90014eb636a48181efcbd7327c3b400005dd0da030e00007bd178d1f1327c5ce41ac00017743680c380001ef46424d64db241a43b23aa4000312887104f0000312813c1efcbd724806aa43c800036b400036b48181efc91b192cf8a02640001ef409218a000031288710000c4a1efcbd70ec830f24806aa4f08005464117c435d06e40a0f6f3ac4df818a05ce202800546190dd3dbcdf3327d02836c8092460506e2f8462817387b000007bd02345ce0000d5832a8871209c8170000d5832a87bf37ccc9f0bf841d1eb88d023045f148000054b9106e3ad8c9f2f5c000327ca8d24806aa2d48ea700e101100005dd0da030e36c800036c8ae7246c64b2a790690504f030014d581f0c3b20bf808d37e087c20347b849680053ad80053ad87bd2d48c9f2f849201aa8f6f3c18eb100e0d9b0028cf921f03b20bf80922f8480d1f0c7b84da00003a9cbd80000ea72f60a9e246c64b40a0db241b9019367814130cc00a41b8f6f3c90f063ac4d17260400a41b8f6f3c90f063ac4d17249c00017743680c4c2fe00e07a100005dd0da030e039cc9f0bf8ea730d8aa124a909800005dd0da030e0248db20ec90693880da32c0092a2228fe43524c90195443910a83df0dd81690568100 (by decide +kernel)⟩
def s444_10 : St := ((0x1041881061c010610418608038400e1820402043800020c390e1800830639860800c18219c20400608208,
    0x1063c81061003861841060003c60841020002043800000c39061800000e39860800008e19c20400e38608,
    0x1063c83061c01861841860803c608e1820400043000020409041000810209860800c38e19000000e38608),
    0x1000000000000001000000000000000000000000000000000000000000000000000000000000000000200)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x444_10 : PLift (ExclK d444 s444_10) := ⟨runQ_sound d444_right p444_right q444 t444 exk0 736
  0x28e0c051c00a383014700282cc15245ab2a011f73410caa168859213a03630b7014796b11f54794e1736f4a93243462d153426d22bd07d2306b2413911f54794e1736f490d20387b416ac54c08106281738a803c840000c342fe09c81ff051c6a2002859213a02b309c820945e400a16484e80acc2720824bd933e400a33f8ca415011fa4640e1c3438ca420885ac0b70ab30f313624be11eb46450923dd4f1f47e4cf6152453b43b10923830813190859d151d07820842bd0028f6a31285472f5c81c16ac53b43b10923830813190859d151d07820705ab0af4f1233d85ce2a006fc15011fa4640e1c3438ca40028ca4969cca521f082216702cc47ad1914248f753c7c54947e4cf60028f6f3c9000017382ff00bc5a341e800a33f8c9f31282b50028cfe327cc4a080454047e91903870d0e329054720840000c342fe09c8f1f47d0f830825b8e204c69c16742bd47ad0923dd4f1f47d11813e0c53a33d8000327c81c168507a18a05ce2a00315439cf253b00e1c32d03cc2acc3cc4d892f84248f753c911e26aa10ec3dd4e1c33fc69c47c83c74d751f5479508d3dfcf1a465c5ab00002fe00bcf753c905492a000053b00c4a2f5c8130ad400a16484e80acc27208112b4002859213a02b309c820445e40053b00c4a2f5c2722a780000c342fe09b4f753c9020441e8aae43b0f1b38703cc47b64994644f1b1ee42cd6e2431ab62d0e2137c3c209a517933e9aa3164c4df0f082c309a4fd54d64dc2384c0390c008aeb618ebc36f4bdc14f84e40f1c26e22f89081a4c82116ac33347ad1813870cff20345492ab90ec3c6ce1c0f31b8443b0e1c1f211664234e171f0c69c0f1e5a20b4d2ff33e8f3621f07c816b03cc0b30fd5370a4943af0bdc22cc8a30f1c2d738885492a3e48f33fc90d1a705a72d48e283af0dbd2f708b3228c5a715343c70b5ca9e143908d385cdbd29fc908204c7b41a703c70ad416231187b40f1c20100144e309b420441e8005138c26d0810f2100144e309b42044ad0005138c26d08111f1327015147a10ec4248e0c20885ac0b3053b43b1092383081316742cd00282cc15245ab2a0031543b0e1c32d03cc0c550ec3870cb40f32e3a468109222e05430f302cd05589230c550e70f1c0e76dfd24b32acdc2384ca7f20289081a4c54047e9190387080d152431543b0e1c32d03ccbeb11a042488b81f2069c16b03cc0b701566de8a0943b05ac0b70156478d16642347c31a5c3c7039c2c44bfc9093708e131524a8f143908d385cdbd204c7b41a704e40f1c0e70ad406332bc7b41a702014778fde24342d72d48e2d36f490d169c54d0b5ca9e00144e309b420441e8005138c26d0810f6c3c8400a16484e80acc2720824bd9002859213a02b309c820945e4d056dd508d3dfcec03848e0c208869c16b02dc14ed0e74234ec0204c59d151c81c16aca800af4d1418e441d4764fde21f063316702dc051d1d449511ea4680af222a51cf18a45cf0bfc02f9674db832a85cf0bfc02f2aa519b47d51e5169c2d7ac7cd0e18cc5ac0b711ca4716f702bb45d4169e5986dc11c046edb6b46d91b146b0dc900112ff47c5197438ccab21cc62a168c89f1740fd9492d3590b4cdc2384c0390c00a8e1efc14203905493c8400531145a141e8a7e20211a73dfcf253c54ec03128a9820887c816b05520b7000a0b3248a36f4caf167453e0b2026e3c845ab2a00be12a9800a4be0f2441e89093dbccf90ed000a165c4e841f4f240ae020400144e309b519045f107d0810f7b246000a2a5c6280014c4517380e733d8828 (by decide +kernel)⟩
def s444_11 : St := ((0x10e3c81061c038e1041860c03c400e1820402043801020c7b0e1800830639870c00c18219c30400608208,
    0x10e3c83061c03871cc3060803c708c1020402043800000c79061800000e39860800008e19c30401e38608,
    0x1063c83061c01871843870c03c608e18304020c300102040b0c1000810209860800c38e19c20401e38608),
    0x200)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x444_11 : PLift (ExclK d444 s444_11) := ⟨runQ_sound d444_right p444_right q444 t444 (exk1 x444_10.down exk0) 850
  0xeb618cc4e80b712104658f7a36e0caa20607be17504e30c102d73c8400547950dd3c905ab37f46281738a8033e400a33f8ca400005ce0bfc02f0028cfe32913b3152400a4348ebc33fc2cd00002fe00bccab3448bd7151c0000c342fe09c81ff20645ce2a0000a16484e80acc27208250f200007bd1eb859d151c2b347d0f6f3c90c9f0014f103ad8c9f2f5c7ae168e49e36f4caf1f0c5a7138c4260f1c2d74d751f547951903dbea6b385cdbd33fc7c315484263109181a998e1736f4cff1ee4543109920b36f459d13904260ae02044d7524f4640f6f32ad18134705ab0014f103ad8c9f2f5c5492a0000a16484e80acc27208112b40014f103b00e0c327cbdc41e93b30028f6f3c910f20014f103b00cf92f703b418e4005173859d151c00a16484e80b30c422f842b837d414d00147ae173859d151c00a16484e809c93b30af420910b000546410dd3dbc00a165c4e80b70c424604dfd1a8800a05180000c342fe09c814133d82093aa400a3dbcebc3a9cbe1233400a3dbcf242f849184c5c00a4c1d0d220851f443e8f6f3c90c9f0014f103ad8c9f2f5c0053114a8420642d318a05ce00007bd175000531145ce0534c9f002930743b10d241e0f24327c62817385a300145ce138c26d08100e747c4000137830409b4204039cf6c2a3c0051eb85ce168442c00290dc4208f6f3c906a2000026d07fc0e723340051eb85a13aa40053114bdc2460e2200290dc4208f6f3c90e1b3830dfd37052e10014c4517391f4327cbdc096c005479517c43e90eb276c00a4244f6f3c90ea718a05ce2208aa10028e0c00004de0c10f21151c005311400014e02690000538138030004f80001ef4633151d2e100007bd18cc54737d40001ef4633151ce221eb800a43710823830dfd00290dc4208e0c37f42d33c908af0014c4517380e733d800531145ce2d4800531145ce2a7800531148be0014c4525c80053b00c4a17385471bf000013780e717b80001378304039d2b400004de0c100e7345000a0b3014145e400a0b301412f640000bf802f10b0005174c35d039cc9c00145d30d740e747c4005174c35d039cf6c00002fe00bc00531152060028e0c00002fe00bc0000bf802f0d685492ba4a8f3708fd938a8d094adcf24345c13e18a05ce2aa5ba200bc3000b5d19b3c94c452a4c8b3228c628173a5bb36e0d0433d05d415343040b5c03404f91f100002fe00bc7b000002fe00bc80a00002fe00bd17900002fe00bcbd9000030d0bf80e73db2b296e7402f0c002d7463117c3af0dbd2f70a9324348b3228c81d1a5c5ce47d0975039cc9c168c00a4208f6f3c906a200293524be12e94208f6f3c902b500293524be12e94208f6f3c9020100002fe00bc0000bf802f000030d0bf826d1efc13e000030d0bf826d07fc0e747c40000c342fe09b4f7947d0204039ccf600002fe00bc00531152010014c4500002fe00bd1fc3ae026a20287b03708fd938a8d094adcf24345c13e6e625b600bc30036f4d0932bc8b3203863d139035d0b2026e05451f110a9b9396c402f0c00dbd20387b413902c809b8151479918c3de442a47d117c039ccf614e889e2a0000a18a054700147ae16745470acc14133d8ea90014f153ab0005138c26d0810c423c909180014c452f5c91b1738828002400013783bd0b7000a16484e80b7014133d89203aa53b300290d73b00df33128bd72480628173800a4348f753c7cdf3246c14133d8eb1220800a16484e80ef427233e47040af42090028cfe327cc4a17384e80b3000a33f8c9f312854720845ce16aca802f842bd053492043c8005138c26d3ca8cf91c102090028cf931285ce13a02dc0014f103ad8c9f20705ce16aca804604be105349204da000a3dbcf240028f6f3c906281738a802f8425b001463716745470d60c9f4d8518c45f10eb3ac4e2a2a982bd00144e309b400009b4ea90ae0204039cf6c3c908cd00292f84208f6f3c9136143e90eb3ac49db40bc0053c40eb6327c91b0028cfe327cc4a000025e039d0982480e0c4ecceb12f8462817384d100151e543750963dbcea70014bdc32711f43c90df8227852b (by decide +kernel)⟩
def s444_12 : St := ((0x10e3c83061c038f1cc3870c03c708e18304020c3801060c7b0e1801830639870c00c18219c30400608208,
    0x10e3c83061c038f1cc3870c03c708e18304020c3800001c7b0e1800001e39870c00008e19c30401e38608,
    0x10e3c83061c038f1cc3870c03c708e18304020c380102040b0e1800810209870c01c78e19c30401e38608),
    0x200)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x444_12 : PLift (ExclK d444 s444_12) := ⟨runQ_sound d444_right p444_right q444 t444 (exk1 x444_11.down exk0) 165
  0x900145ce16851f4327c0053c40eb6327cbd720705ce2a00880246cea741ac00517384e30b5c0e700145ce16ac54c2a0109b496800a437108241b8f2a3830dfd00290dc42090693830df318a054900290dc4208e0c151cdf3208506918a0a80209800a3830df82460db83f90005174c35d039c00a435d08d41f4fd818a05ce168cdf833e400a435cfd83848e0716845474b7cdf333e481c18a05ce2a00880246cf8a00293524be12e94248f6f3c90d170028cf9051c00a33e4c4a18e50e33ac50fa40ccfec2be000532b8c452f707ae00001ff096d3704d850fa43ac4cf1c2c0000c342fe09b40052f705ce16844e02a8491b221425e08100e73c0c005138c2d7002859713a02dc4ecd09b0504c330014cae3114bdc26050284064db2368cd58 (by decide +kernel)⟩
def s444_13 : St := ((0x1063c830610018718c3060003c608c1020002043801020c790e1800810e31870800400e19c20400208408,
    0x1063c81061c03861c41860c03c608e18204020c300000007b0c1000000231860800c30e19000001e38408,
    0x10c3883061c030e10418608038400e1830402043801020c19061800830601860800c10209c30401e38408),
    0x1000000000000000000000000000000000000000000000000000000000000000000000008000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x444_13 : PLift (ExclK d444 s444_13) := ⟨runQ_sound d444_right p444_right q444 t444 exk0 630
  0x41b09b536143ad02836c820900290d241e0df336c854720280051eb85a14d850eb40a0db200290d241e0df336c85472028fe400147ae16745470acd30e0014c451eb85a10de123d1a705e3153436d0c4c2d702753b74d7534d4795028accd24f47d51e536b8d543114aed2a4c7c3178c5a7153426d3811238493d1f54794c4522b85e313902046ec459d0db43130ae026e027525447950e7423507d40a0e13389454c00290d241e0df336c85a32a00005138c26d081130e341400536b4d5431147ae18a8005497524e47950eb356030000007bd1eb859d151c2b3276c00547950eb40a09180014dad35512333c94c45207463d153426d9714aed243481d1f0c54d09b534e4bd124f47d51e543ad08c35405a34b90005138c2d700144e30b5d0eb4230d5048b8f2531147b418f44e408112290db535d4d351f5479508d40a10e314e800536b4d5416ac54c2460a8010b4f25311463d169c36d0b5cabd21dc63d0b5d24f43ad2f0489080e18f426e493d0eb644ce1732bc63d14f84e40db42c809b92ff153000004f12f443ac5a32a0000540a0e070804005138c26d081130e00144e309b42044b8400540a0e072d48e1947e8f2a19083722ae09081a4d21a0dc91fa43750833ca8e0d244880d15248ae487d0243c94d5432bc63d10b4f25311463d0db42d72af487c19083620b71bac243481d18f65c00b4c693492cd5901b48771f0c54d0db426d40bcfd913d490d1f0c69c18f44e30db42d74ad0d0913d490d1f0c69c18f44e30db42d734505a32a3cab824348b3228c69c0db4b522ae090d22cc8a31a7036d2a78ab824208ae1ed069c0db42b52ae090822b87b41a7036d080400a16484e80acc27208110e300144e309b42044c38005138c26d081135936a8318028842d3c94c4518f45a70db43130b5c09d23ecf25311463d14f836d0c4c26e027400004f05a32070a804854f2a32d05430b340a22ae09081a4cab8242069c0db4ae92ae09081a7036d4ad0ab8242069c0db4d1416ae4a30b700a249511fa3f78d0e203454922b8ab824488b81a7037210b4f2a19085ac0dc83180b700a213d491222a07c819085ac0dc83180b700a2bc1c8221f2064216b03720b31ba71f2064216b03620b700a2acb8421b64013e22bc30f4bfc6932ba887718f436d0c4c2d702752b434244f524347c31a7063d169c36d0c4c2d70274d141524a8f2ae090822b87b41a7036d0ad4ab824208ae1ed069c0db42012ae090d22cc8a31a7036d2d48ab824348b3228c69c0db4a9e002859213a02b309c820440810e300144e309b420437d4005138c26d08112e136e442d3c94c4518f45a70db43130b5c09d386431300cd1f5479508d41f503340a0f2531148ae203863d16ac54c2a00e2200144e30b5d02800144e30b5ce042460000137841b09b4d580810378177c00500cc00a165c4e80b710e335603000014dad35507ae18a8005138c26d4374df808109db3dec005138c2d7000013c3f9091b311506b000107d4090fe2246cc4514ac00041f50243f8891b3114828 (by decide +kernel)⟩
def s444_14 : St := ((0x10e3c83061c038f1cc3870c03c708e18304020c3801020c7b0e1800811e31870c00400e19c30400208408,
    0x10e3c83061c038f1cc3870c03c708e18304020c380000007b0e1800000231870c01c30e19c30401e38408,
    0x10e3c83061c038f1cc3870c03c708e18304020c3801060c1b0e1800830601870c00c10209c30401e38408),
    0x8000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x444_14 : PLift (ExclK d444 s444_14) := ⟨runQ_sound d444_right p444_right q444 t444 (exk1 x444_13.down exk0) 336
  0x14c45479518c45f10281eb85a1151c00531151e5463117c40a000004f02d31eb88730028e0c4d6400004f000a3831359151c80a6ed8a9824488a820887c81a706421548362973d3bc4d493083f78e1c34387b91a7059d151c8212a00aa60af50e300290d741f502820207ae16845470de000a435d07d40a08081eb85a1151c62a00007bd1eb859d151c2b34b840001ef47ae16745470accdf549090dd420cdfd204c69c18c859d0d8a5ca1a70372420cfde3438af22a2091222e082220205420b4d3610af4daa00147ae167454700144e30b5ce0437e02b83e280053114005311459d13810eb40a02bd0824918000063716745474d84d580af430000290d741f502837e125a000041b09b536143ad02836c8209233400013790dd37ccdb2276c00004f136136c89203f9000532b87ae168400a16484e80b7091841ac00a434908d41f50283f88df320a000a434908d41f50283f88df314ac009465c00036c89204d8506913440051eb85a100144e30b5c91800144e30b5d19734104cf426000a165c4e80b70005138c2d73c84fec3e3536800150323ad8dc132a8c4a13a02cc00150323ad8dc132a8c4a16745472a00d582f849200af50f2000041b09c800a37f4547165092020982bd0825011002859213a02dc00144e309b51973fb09200824d9b0000db224813614c450f043ad09641a4fde368c882000013c4d85316248000004f109836c9069368cea9001524e47950f043ad0963e34f243a9c657001524e43e90eb426d0284064df82f8425b00152f84b9119a46050fa43ad09b41b8fde2be0f6f3c18cf9327cc36 (by decide +kernel)⟩
def s444_15 : St := ((0x1063c81061c018618418600038608e1820000000801020c71021800830c30810c00c30c10410401e30408,
    0x1c81061800010c41860801c308e1820402043801020c79061800830c31860800c30c11020401e30400,
    0x1043801020401861800810403c60821830402043801020c79061800830c31860800c30c11c20001c30408),
    0x800000000000000000000000000000000010000000000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x444_15 : PLift (ExclK d444 s444_15) := ⟨runQ_sound d444_right p444_right q444 t444 exk0 615
  0xa464000a464000a3c68cab3e0ccf600291903dbd02803cc0054794c45001502836c83d03540f6f327c00531151e540a03d03dbcdad327d34a1a4c00a4640d5433e534d0029190002919000004cf0800cab33d90e3001534d40a0f6f0f0c000327cc4618dc13e0000d4e327c693001534d40a0f6f03cc5ee00003170284f6f327c9201aa843400e119097b53083f78f84242069c10983cc0dc815636fd0923e1090822e069c10983cc0dc8156462064b10d000a4640f6f18f443433d800a4640cf9108015004f0378002919033e49183c8400a1080313054014100e0daa4d64005479442a0f4091b192c0053c54c9f18dc5dd0f180f631080053c54c460dc4cf9327c43c0df01064bd12e4479907e4090fde3e10f1a36b8d0e33e4c9f3128371b94cf163820dae33fc8c222dc7051aac65117c83db0c5c43c0df01064bd12e4479907e4090fd93e10dae3424f214af0d1c0dc519710b00054794c451a4c00a33f8ca400291903dbc693177c00013784cf0f1831303d908900284200c4c150050535900e0d5000145dd0f180f64c3800517743c603d8e22435000532b890d00140f602750280da400a22dc0f7027400502850201aa8434438c0050db00f602752e100288b710803c60dc414136a800a381cd581a583c6310800a4371082383000532bab514c212544248f8419083cc438cc9f242069340a05df0014cae0c5c0a100e09db6fdd07e3f78d5433e44304bd12e443ac918bc3103323088b21aac64c17c8312028535d4d35254439d08d41f4e1736f4dad10c1bf249f872597a0ad11cbc33800112b413441606fdcfde05acf211bf080e1650378080534e4bd107e4090e0836b891c23088b210c000a05410e30dc508c35412e46fb4fde3c94dae3550caf1a5c63d0f1c0f702750f8493d0333c94dbd32bc69718f43c7027400503ec09d40813b3001409c92a0106493d0243dfcdae1c006a61a583d60dc508c3542b4c0419033408cfde3dfcdbd3560cb422e0381438c42c242400a05410d7381cd5800c000a381cd581a583c63db119b978d274454902e36e0d4e49bc00440bd2f841f8daa14ac4e01a5d24f3c94caf243436d0c4c15103dc09dbec53083f78f843ca8dc232d06420f303720c60e234c0d2f34234fde385c31305440f70274e234c210923f784260519152493d0333c94caf03dc09d6fa2e4e40ccfde3c94caf03dc09d387802cbb910333f78f7f03dc09d02e10f8493d0333c9463d0a600040534099465ccab0f0c369384d359107430f36e49081a4d07d4ecc00502703d2ad1d3533f78f843ca8cb4242069c4081be30c4c0f7027535d4d353034be124f435d0281efdbe30c4c0f7027535d4d353034be124f435d02821ccacc439cf2532a8c450f1c09d3888103355090d0c4c15103dc09d4b8400a435d07d40a06a20014dad35503780014dad35506aa05ac005356069c3db000a435cd58276c8ae0014dad355091800004cf080136136c842c177cd0547c48d0 (by decide +kernel)⟩
def s444_16 : St := ((0x10e3c81061c03861c438708038608e1820000000801020c79021800870c30810c00c30e10410401e30408,
    0x1c83061800010c43860801c308e1830402043801020c7b061800870c31860c00c30e11820401e30408,
    0x10e3801020401861800810403c70821830402043801020c7b0e1800870c31870800c30e11c20001e30408),
    0x800000000000000000000000000000000010000000000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x444_16 : PLift (ExclK d444 s444_16) := ⟨runQ_sound d444_right p444_right q444 t444 (exk1 x444_15.down exk0) 610
  0x265dead0926a6f7800447951873f50f6f3c44c9c310859408284d117a13624c210ec4248e1c24208b81a7064210983cc0558000133c2000de09201aa800013784cf0dc40fb41e80004078da91a7031703ecd5000290823834005327cc464799028386c0053c54c9f3118000133c2000014f15327cc460029082383400a4209028002908240a0e044bc11e2246042c47d0db90de1361001490c47950280f0c00531151e540a03d00dd8693002908238300053c54c4500004cf0800005479518c45f0f1510dc005479518c00151e53c48e1345f0cab03ccdb91a4cf6f327d02810a83d0177c000133c20002849db00004cf080009c47990281a446372334000133c200248037604f800a4208e0c0f400301cbc92d4995bd91e9d260001124b3f54f113270c42165020a13450294be508324848c71c146ab19444350f6c3170594000133c2001a4c37103ecdaa4352e4940ccdbd3280c46247090c193063c17c84300f5837c0db009cbb7c65117dc3db05953084248e1c22e1bd41ca925b49587bb15140041380dbd17c81504c382be14ac10bacf503336f443005ad3b31ec06fc25ec6ab24611eb4604f753c6cca50e050e30f189b922b86420dc81564c2119143b10923dd4f1b3870ca5177d02697647b4138042110d13b74d7534d423507d40cce1736f490822b85e31a4c00a108031702840383dec0050c5c0a100e11f100284200dec1504b8400a383069118dc37103ed0209750d543280c4623088b7193063c17c84200df0160041934d3e0c5e70dc4daa10c8928b910ac749440044bfd02f41e4daa0ad052b1ed04e04798c4625d891c243064c18f05f210c03d60df036c058010600004cf08005df0f180f60014c4518e05e3109837b3dedbcf4be519136cc8c710d43db0556b38479918c45f0dae247090c1a985f20f5ae3f36ccca5231c7051aac6414084dae328091c24303d6a9c0ca0247090c0f581600419bcabdd4ca522f46ab19444321c949281ebc6470f45bc51f5124c24a07af0f452471c80ac240843d11cbd07a4788daa32712f040806a21920f6c056c10116504e024606fc17baeda32946ab19445f705948af4d2918810b03783821bc01c145f2108037c0580106384cc4b6eece0836b870517c84300c4810632ac371423000a4208e0c177d01c3dd4f1b36b8908178c3131a4c00a10803170284f7b0014317054135900e0d5000145dd0f180f64c38005311463d109837b47c400517743c603d8e22435014133d8eb800290d741f50283dbc00a435d07d40a0c421ac400547950eb40a000a435d07d40a0f6f465c35a00284203dd4f240dc414100140a1479519045dcf6f327c6aa10d08af43c80050c4809c43ac3c600cc00503d809d40a064b0dec9093880f8a00152e44640f6f1aa843400152e43dd4f24347064845dd0110029181435d028192c37b001431202710eb38940331a892df3c0c00531284300dc400a33e45e310d08af4da089e (by decide +kernel)⟩
def s444_17 : St := ((0x10e3c83061c038f1cc3870c03c708e1830402043801020c79021800870c30810c00c30e10410401e30408,
    0x3c83061c00011cc3870c03c708e18304020c3801020c7b0e1800870c31870c00c30e11c30401e30408,
    0x10e3c810204038f1c40810403c708e18304020c3801020c7b0e1800870c31870c00c30e11c30401e30408),
    0x10000000000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x444_17 : PLift (ExclK d444 s444_17) := ⟨runQ_sound d444_right p444_right q444 t444 (exk1 x444_16.down exk0) 228
  0x1490c47990dd3560317028400a4371082383064b0dec00536b43170284d503c840380014c4547950dd3560005311400547950dd3540378bc4436d0c4c0f702753b74d7534d4c0d2f84b9124f47d51e5466d190439d028192c37b3c846930014d5831283170284038276c00a435d07d40a0ebc233400a1a58317028403845e400a4be108340a0f2443ac91897c8ca03118976247090c193063c05801064d392f443ac3c63e0c00536b4d541a4d2e40028e0c1a583c640a0f83177c00a47a919045f10d740a064b0decf2133d8005179c43443c800518f04260dec1413e280050c5c15000e13680028f6f3c90d171ac400518f04260dec1413c0c005179c434404400a3dbcf243c04db2345cc9f0d680092a0000a33e45e310c000a4d853074bb90d23af0cf9178c00a4d853074bb90d23af0cf900004cf08005df10b0a80426000a381cd581a583c60014d5810981410da509b4968005356069c0e0400549391f547810dd3b00d581a7000549391f547810dd3b00d5800004cf08006930de0a803880fe441b8eb137e0d9e30ecbe1 (by decide +kernel)⟩
def s444_18 : St := ((0x1063c81061c01861841860803c608e1830000040801020c71020000830c30810400c30c11c20401e30408,
    0x1021c81061c00801c418608004108e1820402043801020c79061800830c31870800c30c11820401e30400,
    0x1063800001c01861c00010803c60861830402043801020c79061800830c31860800c30c11c20401c30408),
    0x400000000000000000000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x444_18 : PLift (ExclK d444 s444_18) := ⟨runQ_sound d444_right p444_right q444 t444 exk0 770
  0x290823dbcf2418dc42a0f4037600142043c40eb600290823dbcf2403cc63717b854a0404cf529fc8bd20246a117b459314a442b106c3d10ddc30d47d06370f180f632700050810eb6327c6930014204326d36429fc8ae2024638164c5290f080f249291f03f50c9f465c42a0f405df0029190421c3d047e4005327cc4618dc42a47e508c1528cf5326ca7f22f48091a8459314a442b106c101025c2e32a248c222dc6ab194459d10d43810b3416547c50870f485ee002919031051f9421c3d00dd8693702c68041f90243820dae10c0371059508c080525447e91903ca859d0b340050810005081068038346ab19443db059469429fc8bd191c5930f441011a50da9191c5930f4410100142044a482e3164c3d1056c10149e42e3164c3d1056c1014ad11f12a00daa23089181bf080a0b1069429fc8bd2024647164c5290f442c30af4101462042c421c5f20b58378000102836c85df1ce4a7f24488130af525447e9190421c3d00dd86933dec0000c340fb421cc4a45e48d01a0065110d41654d4d2f94375083383481318dc59d0e042cd2b58f1b2a2492122dc4350f6c1651a00e0d1aac65110d43db0e041651a3cc9b3104a7f22f464717b45930ddc30d0b8ca8924848b71aac65116743db059469436a4647164c3d104042e329fc5930f4415b040468f326cc4129fc6a1191c5930f4528d0b8ca7f164c3d1056c2e329fc5930f4415b1a3cc4b32706fc09a810217b89180de042c20282c46ac864717b459314a43d10ddc30d040409c0b4c68f0404c9b3104a7f22f480917b459314a43d10f043770c3441d177437103ec0000c340f64224f6c180cca51084f753c6ccff29fc912204c59d0b3508710a83d00dd86933ae0038354000a3830db2055400a381cd58312837105540000c340f63db0ca4465c00a381cd5833fc8b70f4000a381cd5822dc3d03da8c9f465c6930028e0c36c854a326ca7f22f48091a845ed164c52910ac41b0f443c104042e32a2492122dc6ab194459d10d43db0b3416535411f933d800508100050810e0d3540f6a3c840003128e220000d5845e40003560c4118e400a33f8c9f31280f30000c4a0f0413e0000dad326c6930de0000191863710983d004f0d5800c00050810f113560cff10a83d0701859d10983cc0dc82bd055930849511fa40a0f6a3291197177c0050810c4a1a44637002869118dc30f001420433d8ad6231c59d0f6c2cd05591eb4644f753c6ccff2a2469118dc00a1a446370c3ceb8002869118dc0306ab42c33f50f7a3ad8a7f22b88091a48638164c5291070368ad582c3326ca7f22b880918e059314a441c0f083684d611f93c7ccf6177d288439d033385cdbd0f1c2c809b9288439d033385cdbd0f1c2c80804f83039469c19083cc0dc82cd4c20f6a192cf211bcca7f24208131a7064216744260f302cd0558b4e3f78f84242069c10983720518b4e3f78f84242069c1098372051a4ad47e91a032d08b80f30372055a4ad22b85de0f083680c3809800b841e17a04260f301561cd24ad40b880910703c20da014c04f1bfc0c3ccab02648ae039530810983cc05588be36e469316502c492b48ae177859314a43c20da030e0b0c2bd026002e3540a313f50caa177830e0b0c09800b88730e48caa22b85de164c5290f083680c3814c04f009800b82d329fdc013f78f8438709081a704260f303720b341562ba400508106483c84d0592b4a7f22b8809177859314a43c20da030e0b0c2bd026002e34524ad29fc8ae20245de164c5290f083680c382c30af409800b91790000eb631043780000c4a233400a33f8ca41a8800a33f8c9f312891803cd2833f78f843c40ec02a246ab18dc54a3294a891aacf1f18dd1f933d842c42253b3 (by decide +kernel)⟩
def s444_19 : St := ((0x10e3c83061c03861c43870803c708e1830402040801020c79020000870c30810400c30e11c20401e30408,
    0x1023c83061c00801c438708004108e1830402043801020c7b0e1800870c31870c00c30e11c20401e30408,
    0x10e3c00001c03861c00010803c708e1830402043801020c7b0e1800870c31870c00c30e11c20401e30408),
    0x400000000000000000000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x444_19 : PLift (ExclK d444 s444_19) := ⟨runQ_sound d444_right p444_right q444 t444 (exk1 x444_18.down exk0) 143
  0x900290d23da8c9f10a83d040a0df336c800508100f24d851f443ac64800293484bb92df47d10eb1a446370de0b520000db2246c42a0f40376000009c4bd12df43ac69118dc5ee3e2800a33e4c4a1a4437103ec00040b4c9f1aa843422bd3680000c4a19083d00dd800031283c103ec6fc43c800036c891b10a83d00dd800002712f443ace20177402e1a892df3c0c00037ccc9f24806aa10d000a33e4c4a1a440fb1920d9b0000c4a19083760000c4a106c13c03ec64840440003f4cd581a7000a381cd581a443c60de125a0028f6a3c80eb636a40003ad8db23108df31ac40003c7ceb636c800a3da8f203ad8da932acdf3344835a2f8489e (by decide +kernel)⟩
def s444_20 : St := ((0x1063c81061c018618418608038608e1820400001801020c70001800830c30010800c30c11c20401e30408,
    0x1020481061800800441860801c608e1820402043801020c79061800830c31860800c30c11c20401e30400,
    0x1063c01021c01861840800803c60820010402043801020c79061800830c31860800c30c11c20001c30408),
    0x10000000000000000000000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x444_20 : PLift (ExclK d444 s444_20) := ⟨runQ_sound d444_right p444_right q444 t444 exk0 778
  0x151e540a069118dc3d000282bd00282bd03c869336a80053c54ebc3114bdc1aa9359000030d24806aa438c0000c3536110b0adb36a4d4f29fc8bd1ebc64717b44df09a41ff00282bd41e13b31a446370de000a381cd581a4463710a803000282bd36a5c2929fc8ae1ebc638137c3c203c809800b908840b8db24ecc5df001507d3de43d04d7000a381cd5818dc3764d70f830808a7f22f47af1a8464717b44df10ac3770c3426907fc15b052c2022a1091c24304e410c037c09b816004193593de43d21bf00054d34da94d70f7910a83d0177dc240c7cf7531183c60df036c0418f830ad5033385cdbd139026e00282bd00282bd0c7cc412f5c3d1056c1010808a7f245c7af0f4415b040431f3104bd70f4415b040493729fc8bd191c3d10405c1f70692a640b83d105acf753b04ca51aac2c44d647b017b84e009a93bc24dca7f22f47af191c5ed137c3d109a41ff040534a0de070518dc2db10b00003c54c452f706937055033385cdbd29fc8b31ed10e73de442a0f405df42240000c340f63de4dad4b849e30c7c3d60df01600418c4618dc3c609b80f6153cda9353ca7f245c8bd1ebc6a1191c5ed137c3d109a41ff0808a7f245c7af137c42b106c3d109a41ff056c1500404adb36b8d542a1091c2430430058010624dca84247090c1a9864c13903d6041831f3104bd70f4415b040420229fc7af137c3d1056c1010808a7f1ebc4df0f4415b040420229fc7af137c3d1056c1010808a8413903d605801060c7e4b2353c7af1a84647137c3d105acc424d291881bf091810b026a17b83780d9c92d380cd4f29fc91722f47af1bec6a1191c4df10ac41b0f4436709a41ff0c3d1f418dc3c603d80000c340fb3ded0200da8dae3550a7f22cc7b4139031309b803841f90243de442a0f405df435014133d8005327cc460270005327cc4602700000c3409c00b902036b53b30014c9f311890c0f40005327cc4624303d04078db24ecc5df0014c9f311820229fc8bd1ebc6a1191c5ed137c3d10ddc30d09a41ff056c2022a1091c24304e40f5837c09b81600418cf64d70d5000282bd33e400a0af4c4240790e30000d580af4d140000c9f4b8400036b4c9b18e4005327cc4618f00f30000c9f0d9c0300000db231045df10b000517743d0327c13e00282bd36a4cf90f40376a9d51f0327ca7f24207b4178c4e409b935d4c0d2f3439d08d4078dad4ecc69300282bd381c637177400518dc5dd107400a0af4d504a846a619303d6027507e4090dae3550637177400518dc5dd10750d40014637177413e6add08841e102e4078a7f22b87af18e05de137c3680c3826907fc36a36a4a7f22b87af18e05de137c3680c3826907fd35c4384d501a4cae549511fa3ca837209ccae549511fa3ca837209cc2b50b6d08c2b9463d178c3c70db426e493d01e1aa90e326f8a7f22b87b418f45e3139036d0c4c26e027423440ccd0932bc8ae178c36d0c4c151027423440ccd0932bc8ae178c36d0c4c1510274ae5493d1f5479463d13903c70db427a137c3c20da030e026002e09e84e40f1c36d0c4c09d2b8093209e84df0f083680c3809800b9c1009e84df0f08368478841d3f54e13053490809e84e40f1c36d0c4c09d25c8d0522b85df1ec026a09e88ae17784df0f083680c3826907fc09800b8cf629fc04f40ccd0932bc8ae178c3c70db431309b81510274a8f33b4caa3100a7f22b87af17784df0f083680c3809800b82d300282bd1a8901e438cdb909e8a7f22b87af17784df0f083680c3826907fc09800b8e2209e8a7f22b87af17784df0f083680c3826907fc09800b92e1000101e353c42c0000dad276c00536b4d54192000536b4d5424600f34a5d033423507d2a1064c18dcadb36b8a8419310e118dd35c35403783ded197 (by decide +kernel)⟩
def s444_21 : St := ((0x10e3c81061c01861c43860803c608e1830400003801020c78001800870c30010800c30e11c20401e30408,
    0x1020481061c00800443860803c608e1830402043801020c7b061800870c31870800c30e11c20401e30408,
    0x10e3c81021c01861c40800803c60820010402043801020c7b061800870c31870800c30e11c20401e30408),
    0x10000000000000000000000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x444_21 : PLift (ExclK d444 s444_21) := ⟨runQ_sound d444_right p444_right q444 t444 (exk1 x444_20.down exk0) 106
  0x240054078eb636c8bd70f403763dbcc9f000009c00b92f447990eb3c906a24b900054bb92df463117743acf2418dc5dd10b0a9e0000c9f248042a0f4037600152e43dd4f241a4464840440003ad8db2246c64b0dec00536b4d5417740f61a88c330000dad178c42a0f4000036b436703d85ee3e280053ad8c452f5c6aa178c00a33e4c46177437110b13680014eb636a400a0af53484bf91f4310930c2f5c6b100282bd4d212fe47d00053ad8da932ad30c344835a37e089e (by decide +kernel)⟩
def s444_22 : St := ((0x1043881061c010610418608038400e1820402041000020c19061000810411860800410401000000e10008,
    0x10438810610010618410600018400c1020002043800020439061800010431860800010c11c20400210408,
    0x1063c01061001861841060003c608c1820002043000000009041000010431860800c10411000000e30408),
    0x1000000000000000000000000000000000000001000000000000000000010000000010001000000000008)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x444_22 : PLift (ExclK d444 s444_22) := ⟨runQ_sound d444_right p444_right q444 t444 exk0 648
  0x1104dc2387082216b0cc03f64f253c54ec0312869c190842605585941104dc2387082216b12dd311836d05440f71650f8300007bd14f4f2133d800a1670bd9002859c4ad000a1670d140014f103ad8c9f2f5d07a0028f6f3c909181104e123808db818e036803c84e636e0d0432686921070368053013c1104e123808db80da00f22860dbd32bc81d0db415103ded9f36e0caa3128ae81ef8692164c36808592d82bb459d0db40f771310384bfd35905349094b4d254168c41d18e51f1085831a1104e1238086380da00f245e4dc2049902e3adcc411ef8368388935910844413848e0236e06380da00f21bf01511104e123808db81a486381070368057000a16711f11104e123808db818e036803c8f2100285973dd4f1f2460cf62c84c9b206080803c8bd92860ae820608081ef8638167436803c92b41104e123808db818e036803c8d140000eb63104bd741e85491104e1c19085520dc80fc1104e1c19085520dc80fc3270441385c63d153436d03dc1261f0c63d169c36d03dc441384cf7b465c7434bc04413870642154837203f2d9a16b05520dc80fc711c9094620c421d2000a327cc4a4bc04e010844413870642154837203f04413870642154837203f0c9c1bf01510bb48221a7064216b055210983720bb48221a7064216b0552109837232ac15c40e05541f0c69c19084e8109837205585541f0c69c19084e810983720558c9c4c38dc270e13584bf91f0465908840b8f7a3c80eb633d660b4248f1b1a705ac15484260558c42388873e2ba08a01104e1736f4ca516b0552109815645e6a7f329469c19085ac10983720558bd9000041b04987bf40e13160c684413870642154837203f11794d64dc238dd09219085520dc80fc3888e3742487c31548e37422054803c960c3811c423ae10384bfc4413708e131d204e01d0c51322b85a203c84e04bc12ce45e44211a4c08b32ac73e2ba08a04b24bd924f0dbd18f45a715344260db40f747c41b218e0f2105452c40bb48181a486381688548137841c0da0bd90570cfa3db01261ef854813780f2463117740ccf833c9107a4afc0f74d7518c45f10e74234f753c9053a70f40f74d753034bcd1e6463117c439d08d3e0cf2424604413848e0236e063815204de0da00f21104e1c20885ac13984413848e0220605a2085891e40e130842486420dc8441384d35905351881524dc2049908840b87be15204de388841d70e10384c20f2a0dc84413708e1339190384c20f8416b00fc06dccab1104dc2384c6934ad51e24ac015c1cf8ae82281c333f6413e1398db81688548137841c3db04e636e05a215204de1070f12465caef3c80eb636e0638168814c04f00f241ea60142350333dfcec03870cb42bc853a4aac5a7153436d4d753034bcd1ea464107824604e636e06381688548137841c0da00f245e405418e05a21378368053013c03c8bd934144413848e0236e063815204de0da00f22ba82ed206069218e05a215204de107036805711974ad04413848e0218e0548137836803c84413848e0218e0548137836803c84413849c2e16884de0da00f2381041d47c4db83450873 (by decide +kernel)⟩
def s444_23 : St := ((0x1043881061c01061041860803840021820400040800020411021800810410820800410401c20400e10008,
    0x1021c81061000821841060001c208c1020000003800020439061800010431860800010411c20400210400,
    0x1061c01021c01860800820803c60861820402043000000009041000010431860800410411000000c30408),
    0x1000000000000000000000000000000000000000000000010000000000010020000010000000000000008)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x444_23 : PLift (ExclK d444 s444_23) := ⟨runQ_sound d444_right p444_right q444 t444 exk0 402
  0xc4e1c1a704260b3415600c4e1238087af137c2c30acc26907fc03138706420dc82cd01dc09000c4e1238082c30acc9463c486390da4908108469305440f333e8f6c0ba10923ca8cb41909c8d1084031385c63d0db40f71bf02c4086ccaf18f436d0b2026e03dc9720fec7b41a7063d13904260db426e0571c8d18f44e4109836d0b2026e05440f74c38f1a9318cf5164c41c09a41ff3db1197370881f40b8f203c40593137c3680b0c2b309a41ff05300f2207d02e18e0593137c3680b0c2b309a41ff05300f23ae0cf538880d636e0caa3128638164c41c0da02c30acc26907fc14c03c92b4207ccf518e05930da02c30acc26907fc14c03c8bd92c5ce123808cf518e041c0da00f245e40313848e021ebc4df0b0c2b309a41ff01dc29d25042f24220638088010d01f0e1238086990c680313848e0245e414d0b113594bfc5943c48a7f2028cfa06f07af164c4df0b0c2b309a41ff3f54369242069310840313848e021ebc4df0b0c2b309a41ff1bf10380fec7af1a48638137c41c0da02c30acc26907fd30e0bf003138706420dc82cd00c4e1c19083720b34761392c000106c31a000041b45e53592c482f242482b5438cf1218e4c4213807b033e83f1190859d0dc82cd3f54a7f266ccff19083722ba503800c4e1c19083720b3530e01dc0900a742fc25041c124284e92c0c16217302f24248b2b46201bc0b10eb8138026a3108f6c3c4903871e530e1ec0a7f2028cfa00c4e1c0b34b082028fd54bd8e042c0cc4b08046390da4908108469305440f337081bc40b8eb71ebc638137c3680b0c2b343690923c6c6420b3407702410da4248f1b0b34e4640e12ff18e436924204211a4c15103cce2200c4e123808db818e03680b0c2b303c8f216b04db818e059310703680b0c2b305300f24ad2da936f463d10982c809b815103dd1f132712f1164c4df0da02c30acc26907fc0f2479918c45dd0333e0cf2441e8141 (by decide +kernel)⟩
def s444_24 : St := ((0x1043881061c010610418608038400e1820402040800020c19061800810411840800410401c20400e10008,
    0x1063c81061001841841060001c208c1020002043800020439061800010431860800010c11c20400210408,
    0x1063c01061c01861801840803c608e1820402043000000009041000010431860800c10411000000e30408),
    0x1000000000000000000000000000000000000000000000000000000000010000000010000000000000008)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x444_24 : PLift (ExclK d444 s444_24) := ⟨runQ_sound d444_right p444_right q444 t444 exk0 412
  0x2be4e1736f48131675c8336e02724d892f847ad0923dd4e1c244880d1efc4413708e1c1a7055210982dc0558af9385cdbd16744e400002723ae080a00004de09a4f6c32ac00033d0c452f5c813080400a164827207fd1790000cf43114bd7204c2b50000cf43128bd7203507a0bc8dc24248e1c32946422be4e1238085930b0c077725c2f242206383940af93848e02164d1790b10c9c0da49081a4caf93848e02164c2c31bf1038722069218e059310703680b0c0f24c38dc24c1502e3104bd70b0c26903c8e2229fc80a0bc908836e0c9b18e044138705ac1104e1c16b093c1104e1238085a216491791524cfa3db04211104e1238085a216486fc15507be1a485a21648548137841c03c930e370812640b8c412f5c7be15204de38888190b4caf93848e0236e081316742ed206069218e05a21648548137841c0da02d3057103533d4c412f5c69210703680b482c209c8b520588c9b3104bd71ebc638164c2c30805c924220db83104bd71ebc4df09a41ff0ad4000137826907fd07a000027207fd2b43c484413708e1c1a7055210982dc0558af93708e1c16740003ad854920282bd0ba0dc24248e1c32d06421a7908836e06381688592053013c0499038155041c053013c03c930e1efc2d30ba108836e0caa18e0af93848e02164c2c33954af93848e02164c2c31a7908d18f45980db42c80544af9384c41d03cc4e037083f140b8638164c3680b0c14c04f00f2388826a29fc80a1104e123808db81a48548137841c0b482c209c81562d4809f32a87af18e05930da02c3053013c03c82011a7908836e07af18e04df0da026907fc14c04f00f20ad4000137826907fcf6c3c84000137826907fd07a000027207fcbd9000027207fd17934148ae000041b09c800a33f880d3c8507807fc00a383080d327069124601bc40b8f203ad8e1238087af137c3680b0c269053013c03cadae40b8f203ad8e1238087be18e05a216485481378272055881941e02b307fcd14 (by decide +kernel)⟩
def s444_25 : St := ((0x1043881061c010610418608038400e1820402041800020c19061800810411860800410401c20400e10008,
    0x1063c81061001861841060001c608c1020002043800020439061800010431860800010c11c20400210408,
    0x1063c01061c01861841860803c608e1820402043000000009041000010431860800c10411000000e30408),
    0x1000000000000000000000000000000000000000000000000000000000010000000010000000000000008)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x444_25 : PLift (ExclK d444 s444_25) := ⟨runQ_sound d444_right p444_right q444 t444 (exk1 x444_22.down (exk1 x444_23.down (exk1 x444_24.down exk0))) 547
  0x90024af9387081316742bd01dc03138704260b341562be4e1c1674af93848e02164d030492eb6509a814d390509219082b52be4e1c16742bd04f803138704260b341560804b6719084260b341564ad1038aa104260b341564c38a7f20283692420693370a60640e1308424864210983720b34156388855e42487b900c4f84387064209cc07700c4e1c109815606f07b00da46930b10a36422041c09a41ff03c82b500c4e1710842c809bada442204df1072b60b96063810703680804594492ca3642344210db41510fc45940bdca3642344212be4eeb2bf812b390508d18f436d40c014d492d197438c2b5384c3f116504e009a80f371bc6fc71a82d329fc80a24200313e10e1c1ee42cd0558af9385c5981a7908d18f426e05443f116500f329fc80a25c9038288859d10982b805440f793044df107026907fc14c04f00f200c44e40db42c809b815103de61f1a4cfd5384ca7f2a4063d13904260db42c809b815103dcae9beec63d139036d0b2026e03dc9724c38dc2157908d1ed12ec06f07b919082cd390508818e0368719459429fc80a053426a38f04e40db42c809b80f725c903838f0638137c41c0da02c30acc0f24c38caa38881d5164c3680b0c2b309a41ff03c8f6c3c84aef3c80eb636e063809a41ff053013c03c907a07a46380da026907fc14c04f00f22f65c6036e059310702c30acd17934144dc422102e18e04df0da026907fc0f24b9eee940b8f2018e04df0da02c30acc26907fc14c03c86fc384a4bc18e041c0da00f2381119734508ae3c74a7f204c0f74d753034bcd24f47e919041e261a167436d0ae135d4c0d2f3479918c45f10e740ccf833c90cf624600313848e0236e06380da02c303c8031385cdbd33fc69c10982cd0558c4241e0bd72d4853a0bc90923c6cca519082f24248f1b329464213ad092190837203f0af413ad08d18f436d03de615438cae9327103813ad08d18f436d03dd30e33e8f6c1a4cdc26af10e73af0c460db40f73888151156508d3af0dbd311836d0570f830ba108d36f4caf18f4f21716cdc243b109238706420dc82e837090923870cb419082254234caf108436d05440f70ba108d32bc63d715875c42347c31d5c225423436d05440f74ae80b80ba108d18f421b03cd1970b10e1332ac819152441d2425038089508d32bc4210db415103dd30e3708acc439ccaa108436d05440f738886933c84d051d34e1736f4cff1a7015645e44eb4234f7536f4cff1a704260518bd998413034bcd0333c94ec03870cb41a703724ad12e2439cf253c54ec03848e0c0dc8156345000a3dbcf2441e800a3dbcf2424600090b4ca8f (by decide +kernel)⟩
def s444_26 : St := ((0x1043881061c010610418608038400e1820402043800020c39061800810c01860800410401c20400e10008,
    0x1063c81061001861841060003c608c1020002043800020439061800010431860800030c11c20400220408,
    0x1063c81061c01861841860803c608e1820402043000000009041000820431860800c10411000000e30408),
    0x1000000000000000000000000000000000000000000000000000000000000000000010000000000000008)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x444_26 : PLift (ExclK d444 s444_26) := ⟨runQ_sound d444_right p444_right q444 t444 exk0 656
  0x288b700288b70014c453db05ab2a0000a22dcf6f20340001be869119080001be86911908cf620211e2152400a22dc2b500288b70804018466d1f54794f7f385cdbd169c54d0b5c0f743f519b47d51e5439d08d3dfce1736f4caf16ac54c2a00f6f3c8400a16484e809c8f6f0ae02042f640183c58ebc385cdbd31185a715342d703dc559439d08d3c58ebc385cdbd31185ab1ec0c9c72d4a8e1ef84e30db42d74c0d2f347d51e54680f6f6b18f113af0cff2ba087c16b055210982dc0518c4220207ae22800001918637167454747d0f6f3c90c9f0ae107a72c036803c90e24220e123808db8208454700288b7adbce123808db81ef863816885921070368053013c1524a8f0ca508d3c94e1736f4caf1a5c63dada8db832a8c402a387be18e05481378368397ccaa310054813782d209b414c72accaa31008181a480184234f7f385c54d0b5c151086ccab03cc369397ccaa310054813782d209b414c4c38dc2400ccaa310014c388841d168c4f03c8059313c0f20164c4f03c8059313c0f2014e44df10702c30532629165036909a80f307a4d0414e436809a414c03c8c4298a4d0432a8c40164c4df0da02c303c813e40e0a903848e0232a8c4014e44df10702c309a414c04f00f24c3900332a8c40107014c04f0e2245708721ef85a21648548137841c0da02d20b1c26d05440f72064a8072990883c80e123808caa31008091ed063d0ad409f3410caa31007b418f436d05440f70804e5f36e0caa3100548137841c0b482c709b41ff05440f72d48000137826d07fcf6c00144e309b420432700001ef47ae16745470accf12465c00531147ae168507a00007bd1eb859d151c2b345e40001ef47ae16745470accbd90014ebb31141b240b8f203ad8db821c87be18e0548137836805300f2006102e3af0e1736f47c318f454d0db40f7310853d0b4cbdcbbb902e3af0e1736f4a841a5c4e40db42c809b815103dc0d6164c5390b0c26907fc14c32acbd716847b00000c452f5c7b40ad4000137826d07fd07a156508d3af0dbd311836d3968eb73848e0236e03680b0c2693968ebc385cdbd2f7036d0b2026e0704e5a3adce123808db80da02c309a5ca102408f14220eb736e04df0c90b1739410330b203ab46211e2384d0e318e43693270f6c29fcc11311826e2ba44211a4c15103cc5a11ec0b557ba8eb73848e02206063816885920da00f20060eb73848e022060638152036803c80183adce123808a8e1a485a215200f20060eb73848e0216885480060eb73848e021688548030831a0060eb73848e02168917915253592a3c36921cc7bf0060e1238087be18e054813783684c38dc2aa2502e21c87be18e05a2164836803c8e2205442ed206069218e05a21648548137836805704217270a8e1ef85a2164836805300f21bf080814f64cb2024638164c539137c36803c87b00b4c7893104bd72a1069718f436d05440f708042394220e123808a7f20247b41a5c63d0db415103dc2b500004de09b41ff41e8f120504cf6000027247d0f6f3c90c9f00610883848e0236e054810703680b48268053013c03c88380da02d209a12fe4630f7933d9177168d0332a78909 (by decide +kernel)⟩
def s444_27 : St := ((0x1043881061c010410418608030400e1820402043800020c39061800870c11860800c20601c20400e10008,
    0x1063c81041001861841040003c608c1020002043800020c39061800070831860800030e11c20400230408,
    0x1063c81061c01861841860803c608e1820402043000000009041000870c31840000c30a11000000e30408),
    0x1000000000001000000000000000000000000000000000000000000000000000000000000000000000008)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x444_27 : PLift (ExclK d444 s444_27) := ⟨runQ_sound d444_right p444_right q444 t444 exk0 599
  0x2b8837090923e10f2a3870d0e32d091222e069c1098146ae0cdc24248f753c6ce1c329491222e069c109800017745a71098f2147e4f830504cf6347076b0060dc238713417325cc44cf00183708e1322f86480f4870510d415c4d651fa4680f843ca8d0e32d0af221f05ac0b71cbf3708e1c3294af222e05ac0b30f753c7d3374cc8d06370adb338893591c1442c329487c20886ab16b02dc4644f2424611f93e0ccf6002859c0b3080a0028cfe32908a00028cfe327cc4a0d6800a33e413e34705632a4c8b3228c5a7158ca9822e05ac0b30e691d7108d178d32d0b4c7bf370932d1ef82d20b1ce2233e8f6c0da532d24208ae1ef863817782d20b3015c40e10df20607be17785a216480f24c384214ca0cf5310487218e02d20b3042c47d0f24158d0333b00a9822e05ac0b30f7b9908dc24248e1c2bc88b821f082216b02cc98f4db832a890822b881817785a2164895036f4caf207463d178c5a70db42d70060dc24680e1c10983720b7263836f481d178c5a70db42d7158c75c42347c3178c2c42a3d038437c8181ef85de16885924c388af05340f33c84d051d34e12310487220605de16885920da03580b482cc03c91792c84c9b20605de03c8bd9aa38db832a8c4a2f5c87220605de1688592107014c04f00f24ad00bd3848db820605de16885923450000327c80a0014f103ad8c9f2f5c6480028cf931289181a4c0003128bd71a707b0152400a33e4c4a1a702b50028cf9312869c080400a16702cc02f4e1236e081817785a2164807c3848db820247bd177859d09a86930af4209002859c0b30005137826d00004de09a4cab1a4c2bd082400a16702ccadf8db83104bd720247af18e05de16744e40db415822b88721ef85de107014c03c82d31a4c2bd0824f120504cf64c78e643708e1c4c65cba2c713143990dc2384c8be19203d21c14435057135932951eb4644f753c6ccff1ee459d0b36b793708e1c32d08b8204c7b916742bd49511fa4640f6ab98930f4d18dc2b974e224d6442c3438cb4204c6ab16742cd49511ea466d1903e10f6f25ec9183c8400a33f8c9f312835a0028cf904f91813472b74370909238708b8204c7b916742bd2c484dc42204df10703680d6026907fc14c03c82b540e0a22164c41c053130e22ba4d03848db8164c4df09a41ff22f91f40504cf67144e1236e05de164c4df0da035809a41ff03c87662c484dc42204df10703680d6026907fc14c03c82b540e0a22164c41c053130e29c8d0433d0593137c3680d602c30acc0f204f8f2122b821b36e0593137c3680d6026907fc0f222f919732adc513848db81778593137c3680d6026907fc0f2345074d3848c4117785930da03580b0c2b309a41ff03c917998b8c9b1778593137c3680d602c30acc0f22f640053c40eb6327cbd719209080028cf931289181a4c53a2a0000a33e4c4a20207ae0000c4a204c4e02f846b1 (by decide +kernel)⟩
def s444_28 : St := ((0x63c81061c01861041860803c400e1820402043800000c39061800010c11860800410401c20400e10008,
    0x1063c81060c01861841060803c608c1020402043800020419061800010411860800030c11c20400230408,
    0x1063c81061c01861841860803c608e1820402043000000009041000830431860800c10410c20400610408),
    0x10000000000010000000000000008)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x444_28 : PLift (ExclK d444 s444_28) := ⟨runQ_sound d444_right p444_right q444 t444 exk0 594
  0x290dc4208e0c37f400a4371082383000a4371082383000014e000014e04e04db88be4da400a4d492f84ba50e322bd1882a3c00a4208df50b1000531152b40014f1534500001378b5200005382a7800013782b5000053808040054794f2100005921524005311491840e000a4d490823c905474c3800a43710823c90547388800016487b0440902e1778539137c41c0b0c2b309a41ff053013c202ab9740b88181ef85de15204de107014c04f05a31ce524f2a1044b0719196137c36801dcb353de8db834104df0b0c269053013c1dd43f1164c0f206f02c440e021b32a8c401070269053013c03c930e37081bc40b8f2032a8c4010702c3053013c03c8e2213811970da48ae177d24b29fc446493c4e409b8ae91ec0dfb20607be15204de1070368053013c03c85a3242267936f4d0932bc5e3108436d03de6743410caa31146380da02d209b40f20ec07be0da02d209b40f213d47be0da02d209b535f3424caf054503f465836805326510da1ce799bcf7f1534151086ccab18e5197177c2d303cc9091075038b6e0caa31147be15204de10703680b4826d053013c03c930e3709ce240b8f203ad8caa31147be10703680b4826d053013c03c8e22168ca8f99a8db832a8c451ed05e3139036d03dc2b5018cd0432a8c451ed042108066653f50f203ad88ae177841c0da02d20b1c26d07fcb5240ad02e3c80eb636e0caa31148ae177854814e041c0da026d05440f72a78005138c26d0810c9c00144e309b42042460000137826d07fcf6c47c400531147ae16846480014c9f31187ae16851790014f15327c7ae1684bd90014ebb31166603adcc4117785390da026907fc14c15a0caa327cc45203826e465c81c2a002a23adcc4120605de15204de0da135a32a8c9f3114aed22cc8a3178c54d09b40f7465c7ae168c00031147b40ad4000137826d07fd17900004de09b41ff2f64000137826d07fc64800144e309b42042460b0d3118a841686ef318e05930da02c309a665b3adc5390da026901dc090737490a44082c809b9cd84788c4214e8a7fbc587b409b8ae918e436922b85df05440f340e1355461ceb7164c5390da02c305300f24c38dc2bd7102e164c5390da02c309a414c03c8e2216844e037ec8181ef836805300f215249082cad18c45f0dbd3280c4603dc2ed206063815204de0da02d209b5cd331188770db4207207494b0ec07be0da26561dc265117783687338eb83270873242481915242d340e2b92461ceb721c87be15204de0da02d209b530e370ab8d40b88721ef83680b4826d388815103cc5a32a3d0353104bd722b85de0da02d20b1c26d2d4af9340b8db822b887217785a2164854814e036809b415103dca9e99311873adcdb829fc8ae20247b4178c15103dc2b540e8c412f5ca8422b87b4178c36d0804000137826d07fc64800144e309b42042460f121084cf6 (by decide +kernel)⟩
def s444_29 : St := ((0x63c81061c01861041860803c400e1820402043801020c39061800870c11860800c30601c20400e10008,
    0x1063c81060c01861841060803c608c1020402043800020c79061800070c31860800030e11c20400230408,
    0x1063c81061c01861841860803c608e1820402043000000009041000870c31860800c30e10c20401e30408),
    0x8)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x444_29 : PLift (ExclK d444 s444_29) := ⟨runQ_sound d444_right p444_right q444 t444 (exk1 x444_28.down exk0) 588
  0x28e0c22e000518f00050db00050db000518f000518f0369177c42c05711f43e0ccf6001463c00004de0028e0c22e000518f05e30f5800518f036934151f10570f210028e0c192d1790028e0c192cbd900004de0014c450028e0c0000538000053813808af05340f31eb854747d0f6f3c90c9f1a4c00a3dbcf24276c00a4be10833dbcf242460000327c638107014c04f00053c40eb6327c0001eb84df10b053a2f5c00a4be10833dbcf24246095018e05a21648548137841c0da014c04f00f2000041b0532e6736e0caa31148bd168859215204de10ac41b0f4436c056c15003d91f104f09182f5c3582540638168859215204de107036805300f273c51873adcdb821c815b05400f62460f790d6000a3830c412f5c91b1a5864b47c414133d88190b4c000137826900004de09a400003d91f13de4cf6000041b053013c47d0c9f000026d3c80eb6327c0001378269478815c246000017743680d600f20ad400017743680d600f20804e731ebc638137c41c0da026907fc14c04f00f239cc7af18e04df107036809a41ff05300f200000f647c41413270000106c14c04f11f4327ef1b4658db832a8c9f1a846471774593137c42b106c26907feb9c461ceb736e0593137c42b106d1f43108bd705709180000c9f0d6853a2a0000a4208f6f20205a1151c00a4208f6f000041b0b4c8081efc0001be85e3138c26d47c4000106c0001be85e347c45a11ec000a4208f6f08040001be85e3138c2d700006fa178c5a12070a803c840001be85e3168517900006fa178c5a12f640001be85e3138c2d700006fa178c5a11ec11f43270000106c000106c000106c000106c26a1efd197000041b47e4000106c000106c26a47d07bf3270000106cd14000041b0ad4000106c000106c000106c0052430005243021b32ac7b003cc0052430ae9177c000106d30e3708000106ce223c41197000041b000041b001490c392c000106dcec001490c06f02c409a8eb83c487b040e0000106d30e3708000106ce22177c0f347d0c9c000041b4ad0000106cd14000041b45e4000106cbd9000041b2d4853a00290dc4208e0c37f4000106c549001490c3c8400013789db0014ec03128bdc151d30e0014ec03128bdc151ce22001490c327000524311f1001490c3db0000106c000106c0052430000106c1b2000041b13e81261ef85de0a4c3681074f123db0c4221cc2d340e0000106d30e000041b388815103ccf7933d8000106d373000041b001490c000041b01281261ef82930da014c1075197177c2d303cd24b21cd038000041b4c38000106ce22327d1f1000041b45e4000106cbd9000041b4ad0000106cd14000041b20285a30028f6f3c902010028f6f3c902b52a3c00a4d492f84b7d1f44208f6f3c90c9f000041b327c000106d1e2168ca9e18e40091a4c3c300147ae16846b1 (by decide +kernel)⟩
def s444_30 : St := ((0x1063c81061c01861841860803c608e1820402043801020c39061800870c11860800c30601c20400e10008,
    0x1063c81061c01861841860803c608e1820402043800020c79061800070c31860800030e11c20400230408,
    0x1063c81061c01861841860803c608e1820402043800000009061800870c31860800c30e11c20401e30408),
    0x8)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x444_30 : PLift (ExclK d444 s444_30) := ⟨runQ_sound d444_right p444_right q444 t444 (exk1 x444_25.down (exk1 x444_26.down (exk1 x444_27.down (exk1 x444_29.down exk0)))) 383
  0x90029082383400a4208f24192cf8333d800a4208f6f3c9064b1a4c0001eb84df00004e84bb91f43de4f1f33d800a3dbcf242460126422107840b87be1778548137836803c800a4208f6f3c91350422107840b88bd1ef86471774548137842b106c15c24603584d2d0883adcdb8168859203c935847d091b991ce0d36e0971245c8bd1a8464717745a21648548137935847e442c327000017743680d600f24ad08190b4c000137826900290823dbcf2400004de09a415c24601ff00005dd0da00f247e400009a11f4246c7bf0d74c9c157908841e102e1ebc5de137c3680d600f2000041b05311f9156508841e0ebc36f4c460db46930504c9c001518645dd0833dbcf24327e4d542210783c80eb636e0caa327c8bd1ebc6a1137c26907fea933834db822f47af191c5dd164c4df0b0c2b309a41ff4bb91f43108bd710b091814e8a8000147ae16846b100250e3002400938c93034be08b81a702dc0ba108d36f4caf18f502b36e0caa22b863815200f20060e1736f463d153436d0b5c0f73ef4d0432a881818e036805300f238b4549370aa7a32a82d209a014c388890910745a33c8491e18f436d4d753034bcd08d3e0cf2497dcc412f5c8ae21c836803c8e3222b86920b4a5fc0d44ae81a482d203ca5f738c86920b48cab22bceb821cc5494c0e4b722b86920b4826803c92f010840183848e0218e05480da02d209a00f21bf0dc2b654eb722b88721a4841c0b4826838882ed206069218e054810703680b4826805711f43e0c08b32a8c9f21c86380da02d209a014c03c8f21168c14133dab5b36e0caa3128bd721c869218e054814e041c0da02d20b3027205592b40060e123808db81a4854814e041c0b482cc09c815634500053c40eb6327cbd741e800a3dbcf24246000a33e4c4a0ad50332a785df0f0c9e34ecd02836c8d58 (by decide +kernel)⟩
def s444_31 : St := ((0x1063c81061c01861841860803c608e1820402043800020431041000810031840800400211000000c30400,
    0x1043881061c010410418608038408e1820402043800020431061800810031860800400211c20400c30400,
    0x1063c81061001861841040003c608e1020002043800020431061800810031860800400211c20400c30400),
    0x40000000000000000000201000000000000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x444_31 : PLift (ExclK d444 s444_31) := ⟨runQ_sound d444_right p444_right q444 t444 exk0 693
  0x1d1a485de168859215204de107030e05300f2026001d1a485de168859215204de107030e05300f20261361421cd502630a932a0c8b31f0c5a7153431302744784658a8e22b87be17785a21648548137830e0074a8e22b87be17785a21648548137830e13fca8e24207be1a485a21648548137841c053001d2a388ae1ef85de168859215204de13fca8e24207be1a485a21648548137814c0074a932a0c8b31f0c5a7153401d2a388ae1ef85a21648548137801d169c54d05446763848db815204de0531cf6010001d15204de053267e4d65197168c873492c69332ac5df107430f03cc099007469217785a215204de107030e05300f20260b52007469217785a21648548107030e05300f20260a9e438c01d2a388ae1ef85de168859215204de0074a8e22b87be17785a2164854813784ff2a389081ef8692168859215204de053001d2a388ae1ef85a21648548137847d3820dae153415101002de3410caa310014c39e07bf465c5a31a4c5df10740f3007469217785a21648548137841c05300f2345001d1a485de1688548137841c05300f22d4801d1a485de1688592152041c05300f22a7831813fca8e24207be1a485a21648548137841c05305ee02890082a3890822b87be1a485de168859215204de107030e040935c43ac01d1a485de168859215204de107030e05300f20261089354001d1a485de168859215204de107030e05300f202612e1007469217785a21648548137841c0c3814c03c809837d401d1a485de168859215204de107030e05300f2026130e007469217785a21648548137841c0c3814c03c8098388800536b4d54327000036b4f6c47c400036c91790000db22f6498c2a4ca8322cc7c3169c54d0c4c09d007469217785a21648548137841c0c3814c03c809846310e1408001d1a485de168859215204de107030e05300f2026001d1a485de168859215204de107030e05300f202613613810df33dec00036b51790000dad2f640003114bd74c3801d1a485de168859215204de107030e05300f202602ac3104bd721c85a21648548137814c0ab0c412f5c872168859215204de053137d3adca8e22b87be168859215204de4de0c9b3104bd724208ae168859211f4e0836b890d22cc54d39e05a31efc0a203cc693177c15d2a3890822b87be1a485de16880f22d48fdb2ba090822b88721a485de15200f22a782ac3104bd721c85a21648548137814c1bf04ff2a389081ef8692168859215204de107014c17b90e135404ff2a389081ef8692168859215204ff2a389081ef86921688592152001d2a388ae1ef85a2164854802606763848e0736e0d4e15200f2026001d168854803c80981de801d15340f702742ac31085a332708731a4c5df0c3c2ac3104bd721c8692177830e03c809813810082a388ae1ef869217785a2164830e040801d1a485de168859215204de0c380f2026130e108401d2a388ae1ef85de168859215204de0c380981bf001d1a485de1688548137841c0c380f20260b5205464da2a3890822b87be1a485de168859215204de107030e057001d1a485de1688592152041c0c3814c03c80982a78dad4d6401d1a485de168859215204de107030e05300f20260e22007469217785a21648548137841c0c3814c03c80984b8401d1a485de168859215204de107030e05300f20260df53c48cf6 (by decide +kernel)⟩
def s444_32 : St := ((0x1063c81061c01861841860803c608e1820402043800020431061800810031860800400210c20400c30400,
    0x63c81061c01861841860803c608e1820402043800020431061800810031860800400211c20400c30400,
    0x1063c81060c01861841860803c608e1820402043800020431061800810031860800400211c20400c30400),
    0x200000000000000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x444_32 : PLift (ExclK d444 s444_32) := ⟨runQ_sound d444_right p444_right q444 t444 exk0 684
  0x151e546310eb0b791f54794f7f3c94d0932bc31305440f7027519745f000547950eb3c4a4e447d51e5466d19045f10dd3c94f153b00e0d3438ca43128be124488b81098156408166b36b8d543280c4624348b30c4c0f7027534e4bd118c45f10eb937cf163af0cfa3280c460c4c15103dc09d4bfd2e43c90f6c00151e543acf6f3c9000a3dbcf2443ad0200c048ae1a485de164c41c0c382c30acc14c03c80984d8430122b86921778593107030e0b0c2b305300f20260e1315b4f163af0dae3550bdc22b880e178c4e4081009d0c048ae1a485de164c41c0c382c30acc14c03c8098384d1f4389400036c8f7b33d8000327d2e10000dad326d1791ec00f41ebc69217784df107030e09a41ff05300f202600f41ebc69217784df107030e09a41ff05300f2026136136a80f422b880e1ed05e3139031309b809d15b4f113adc8ae1778593137c30e0b0c2b36190e0836b8c460b2026e03e4c4b1ee459d0b3427303e47b416742c803e47b416742c86190c4209a89081a4c8ae177c0f34d710eb35400f41ebc69217784df107030e09a41ff05300f202603e22420692164c4df10702c30acc26907fc0f9312c7b917a059d0b342730f8859d13902c809b832e0bf029d10004df09a41ff4e303e20b0d2f0165080a1ec0cfa0f88593137c2c30acc26907fcfd546205df24204211a4c0f322b83e2242069c16744e410982c809b88be0544e7d24208ae1ebc6921778593137c41c0c382c30acc26907fc15c40793b3384c0f41ebc69217784df107030e09a41ff05300f20260e2203d07af1a485de137c41c0c3826907fc14c03c80984b840f41ebc69217784df107030e09a41ff05300f20260df50014dad35511f10000dad3c84c9c0000db24ad000036c8d140014c9f31180f41ebc69217784df107030e09a41ff05300f202603e224208131ee469c16744260b34156310935c4230d5003d07af1a485de137c41c0c3826907fc14c03c80980f88908204c7b91a7059d10982cd0558c42438c000327d2e10000c9f37d40f422b880e1ed05e3139031309b809d0c048ae1778593137c30e0b0c2b309a41ff73ecdae3424caf139026e0545acb38204e40b2026e73ecdae34244e409b81510cf4dae20387b41a5c59d10982c80545cfb09a924b32ac5df03cc30122b85e316744e40c4c2c809b89720288e7d24208ae1ebc6921778593137c41c0c382c30acc26907fc1024d710eb35400f41ebc69217784df107030e09a41ff05300f20260b3a47c0593137c2c30acc301164c4df0c382c30acc26907fc30116744e40c4c2c809b83011ed05e316744210c4c2c8054430120245de164c41c0c382c30acc14c2ce8301164c30e0b0c2b347884e009a8cab03cc0990c04593137c30e0b0c2b309a41ff02606fc18fcdb83538692164c4df10702c30acc26907fc14c03c809817b9382164c41c0c3814c4c3830116744e40c4c2c809b809d25c88ae0f889081a7059d13904260b2026e05440f702748be03d07af1a485de137c41c0c3826907fc14c03c80984ad02611a485de107030e05300f20260d1440793b3384c0f41ebc69217784df107030e09a41ff05300f20260e2203d07af1a485de137c41c0c3826907fc14c03c80984b840f41ebc69217784df107030e09a41ff05300f20260df53ded19714e8a80 (by decide +kernel)⟩
def s444_33 : St := ((0x1063c81061c01861841860803c608e1820402043800020431061800810031860800400211c20400c30400,
    0x1063c81061c01861841860803c608e1820402043800020431061800810031860800400211c20400c30400,
    0x1063c81061c01861841860803c608e1820402043800020431061800810031860800400211c20400c30400),
    0x200000000000000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x444_33 : PLift (ExclK d444 s444_33) := ⟨runQ_sound d444_right p444_right q444 t444 (exk1 x444_31.down (exk1 x444_32.down exk0)) 195
  0x900293484bb92df47d10eb40a0db200293484bf91f40000eb63104e134c30e202f5c80a00007ae137c15d2a388ae1ef87ae1a485de1688597107030e05300f2026056d3c44eb7326c90822b87b41a705e3167442605584e04385087354015d2a388ae1ef87ae1a485de1688597107030e05300f2026056d3c44eb7326c90822b87b41a705e3167442605584e036b5359000053d37d400014f52e100007ae137cf7b000053d3c8400514f44e447c4cf60000f1f3ad8db24ad00001eb84df11e0a8e22b87be1eb85de13a04260c4c15103dc09d4c0d2f347d51e54680f6fb6f51f036e0d4e1a485de14e441c0c3814c03c80982a0107840793b300007ae137d3610574a8e22b87be1eb869217785a213a041c0c3814c03c8098aa610d33c808091ed069c178c53e139031302745944d70f6f465cdaa00007ae137d17932ac0001eb84df00007ae137d3613810df3345000920642d3 (by decide +kernel)⟩
def s444_34 : St := ((0x10438810618010410418608038408c1820000000800020c31020800830c30820000c30c10c00400c30400,
    0x21c810610000208410400004208e1020002043000020c31061800830c31860800c30c11820000c30400,
    0x1063800000401861800820803860021820402043800020c31041000830c31840800c30c11000000c30400),
    0x1000000000000040000000000000000000000000800000000000000000000000000000000000400000000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x444_34 : PLift (ExclK d444 s444_34) := ⟨runQ_sound d444_right p444_right q444 t444 exk0 654
  0x74c89081ee469c19085430f31d2d4c210ec38307b9150c3cc1a6459d150c4260f302cd503864210983721e126bf74a0d043dec5390f083680c380984c2836815c80049ae91e21ab4c9c0da430f312c79d32acdb93f54ec1502519722b84649ad5404001119731091ea3da8f1a343af9d3add18817b8e1c150c4260f303720b340a222f8e87150c4260f302cd028930e03cc14d2db10ec19083720ad53ff19085430b352f081490384c20dc219084260558e042d9c642150c4260f303720b341564ad1d233848e0c150c3cc0b341563450e8702880fc38705430b34156354000a22dc64800005e70c381560f489081a4c80a248043441113fa9ac1d1e4fd49554fc07934facb534f840044bfd02f3ae0e1336e491122f86480f4815c1c1442c1aac3c6310925447e8fde3e10d0e1e610441e4e6ab3708e133108fde3438f7b3b05188204c7b917dc59d150c2bd042c00a22dc5e710ac41b18e40003ad86930de0b6240ccf7f36f4caf243453e2d890333dfcdbd32bc53e1168d0432a87af18e03c205300f2018cd0432a87af10702201154d0932bc4210b200f77464d0410702c31140fd536e52ff16509081a4c45a3410caa1ebc6380f0814c03c86fc0da409908a8d0432a87af1a8478e3410caa1ebc647056c1014124f7f3424caf243480e1ed070014f82c83a441cb24347af0f442c3056c1014f7102f438d19b1e387af191c5390f442c3056c1014620705441cd0420247af14e42c3056c69317c910734108091ebc5390b0c15b177cdb9165037810b06a349511fa4640f84204c7b9150dd144c0d2f314f837c2d626a636f4d0e1ed0b53117ce1736f464c0df26a10ce24fd3e106ab0e042cd4ad1197165102f202815c25ec70510b010223085f224600633410caa1ebc692107045a3424caf1ed063d0db41511168d0932bc7b418f436d054409a341063814e441c0f080981aa009f3424caf14f83c70db41514f5ce1340bc594466edc2164c5390da00984620908027cd0932bc7b4166053e0f1c2c805449722028db903cc45a3870d0e1ee4642150c2cd055a69c3e105430f303723800dc2343859d150c3720b34e003708d0e150c0a23800dc2343854302893d23f542c403cc14d93e0caa19085430f302cd3888ea03870642150c3720b34d5020280633410caa1ebc41c9a5cf7a1ebc6380da006334107af10704503f54cab36e417b32a87af164c5390b0c2b335400633424caf1ed01510274e871154caa40bc0a20c18f7a14e44503f54e2220287343dfc7b40275d0a492c225aa9cd04164c3680b0c2b30530e8c02e006334387b905581303a1eaa734103680b0c14c15dd1f140bc5942029197384d0e31140fd50264cab36e40f3242069322b85df289c90822b88091ebc69218e05de164c53910702c30acc3d28e7c9081ebc692164c41c0f082c30acc14c03c86487414f843870d0e204c59d0af41561a8abb03dfcd0932bc80e1ed053e055809d24606a349511fa4640f84204c7b9150c42c0c3c00a47a9190106c3c6aa8902e36e0d4e32a88ae1ebc63d178c53e10d00993db13cd0c392fe47c10e240b8e123808db835388b320387b41aa84343270f21 (by decide +kernel)⟩
def s444_35 : St := ((0x1043881061c010410418608038408e1820000000800020c31060800830c31820000c30c10c00400c30400,
    0x61c810610000608410400004208e1020002043800020c31061800830c31860800c30c11820400c30400,
    0x1063800000401861801860803c60821820402043800020c31041000830c31840800c30c11000000c30400),
    0x1000000000000040000000000000000000000000800000000000000000000000000000000000400000000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x444_35 : PLift (ExclK d444 s444_35) := ⟨runQ_sound d444_right p444_right q444 t444 (exk1 x444_34.down exk0) 460
  0x253c8164c3680c382c30acc0984bf902e36e0d4e24806aa45e44503f78f253c40ec031289081a704260dd8f6f24806aa10d0819060030e02612fe47c119640b8f203ad8e123808db835389201aa85a34e582c30acc14c03c902e3848e0236e0d4e32a8c4522b87af178c53e0f4052732bc80e1ed05e314f83c70db431305440f702764f332a8c401ebc692164c41c149ccaf20387b418f453e0f1c36d4e588ae177c15103cc2c41aa924b0014c4502749180014f1531183784f0c7af1a8464717b45930f443770c342c30acc15b03daa9d32d07b4193059d0df02c8058010b492c637177442c00145dd0f3037645e64ee17c85dd16743810b351eb1ee46960f1abab439d03336f48b320387b41aa84340c3d1a032700052034005203442a0c3c5a300284200c4c1502064e8247ad1913c6c8131ee454300d8ca01ed064c0f589691ee46ab16742cd042dd0022bc42c4ef803b32946ab194459d0f6c2cd042eba632946ab17dc59d150ee71326c6a117b45390f4403b326c6a117b43d10b0c1014ed11e24d653b900ecc9b1a845ed14e43d100ecc9b1a845ed0f442c34ed11e24d6410210752ff384c14d246003b32948131ee459d150c2cd042d24b00ecca5204c7b916745430b3410b45e497b1e249091514f1b1ee45f721cc5453c6c7b917dc2b500ecca5204c7b916745430b3410b35424e91ebc59310ac41b0b0c2b318e669220247af164c5390f442c30acc15b0554101177cc4b1514f1b1ee45f732ac3784ebcf16385cdbd3280c46247090c20387b40b2009c0f0d3aa40ccf1636f4c46243053e03cd3a5ae86e6c4e8139b312cc9c22f85ee10843c705440f34c0d2f3385cdbd20387b414f82c81a4cb494c0d2f340cce1736f480e1ed053e0588ca031187b418f43c70db409c15c903a1a4841c0f08789243463d14f83c70b201069a20e134d64369312c88d1a4841c0f08cab36e539605440f322b85df2d10ca5204c54305586a29a34f1b38708131ee459d0af41562460e8247ad1913c6c8131ee454310b030f1dfc30e03c92fe461d02e24806aa3dee6884d892f838708b81098376246c64b10d11f10028c9f19085e310d0819001480d1ed0c4124806aa10d05a33ae0cf6 (by decide +kernel)⟩
def s444_36 : St := ((0x61c81060c01860840860801c20820820000000800020c31060800830c31820000c30c10c00400c30400,
    0x61c01060c00060801860800420821820400003800020c30021800830c31860800c30c10820400c30400,
    0x60800000401820801860803c60821820400000800020c31061800830c31860800c30c10c20400c30400),
    0x800800000000800000000000000000000000000000000000400000000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x444_36 : PLift (ExclK d444 s444_36) := ⟨runQ_sound d444_right p444_right q444 t444 exk0 356
  0x2568f753c6c8131ee4543141091720246a118dc59314e43cb05540361ebc3d10f040361ebc3d100d87b90f6c7a700d87af0f44fd505705941bf064822f81621ebc6380f0836805887b418f43c70db43130271d8705887af18e03c221cc2c424205df1a4c0361ed064c0f580361ed064c0f580361ed064c0f5803b1ed059814f837c76090d420282c404080361ebc6470f440361ebc6470f440361ebc6470f447250de0e0836a9d7d21cc91800d87af191c3d100d87af191c3d100ec6fb191c3d10b0c15b0404df551a0e040de020c0b226d808303d10b0c15b15f020c0f442c3056cb8500ec6a10f442c30404b801a84b801a8472000ec5390b0c10110f11e236a92f04d28f6c00ec2c3056c10100ec2c3056c1011c8003b0b0c15b040545e492cdaa4bc134a51651e23f546484080e040de043233d94544d251791bf10d4246059410b144f461d2e100ec8091ebc59314e43770b0c2b3040409718e5d7820247af1a84637164c53910ac41b0b0c2b3056c1550da47983820dae247090c20387b414f82c804183c31e60f1120247af164c5390b0c2b3040409c1a4c5ee00d837c0270dae247090c20387b41a9864c18dc5dd0dc51f1141091720246a1164c5390f1908925685390c5cf753c6c8131ee469118dd0e300ec3770d9c31704040a14be51913c6ce0d1a44637168d44a4bd12e43820dae0b20469204c7b916745430dc82cd1e10469204c7b916745430dc82cd3f548ae0544693177c5ab47e508c03cc00036c85e31098504245c8091a8459314e43c604092b41ca837c027107e4090f1636b8cff25d87001a985dd0f180f6206403b0df0106463117c3c5891c243080e1ed063717743c603d93593b04c4b (by decide +kernel)⟩
def s444_37 : St := ((0x61c81061001860841860001c208e1820000000800020c31060800830c31820000c30c10c00400c30400,
    0x61c01060c00060801860800420821820402043800020c31061800830c31860800c30c11000000c30400,
    0x1043800000401061801860803860821820400000800020c31061800830c31860800c30c10c20400c30400),
    0x1000000000000000000800000000000800000000000000000000000000000000000400000000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x444_37 : PLift (ExclK d444 s444_37) := ⟨runQ_sound d444_right p444_right q444 t444 exk0 675
  0x33805952f949511fa3c68d0e32d092123088b71a446370ce0e0d23088b716744350af4165001409c32ac69118dc3c633d83130028cfe32906992024638164c53910703c20da02c30acc15b05566d3311880e1ed063d14f84210f1c36d0c4c09c33d8693177c0000dc4d14072d2f44b910241ed04300f5810608a8caa1ebc6a110ac41b08a8caa1ebc6a110ac41b9b38caa1ebc42b106c3d115f06b232a842b106c2c30405445492ce0416508c2246037834154404be465110d41656b547b4193059d0b2016025a46a110ac41b0ddc101025d43b23089184788cf6310904e20247af1bec647164c5390ddc15b054104e204c7b91c14651167454310943810594c4237d41cb3410cf932a8c9f1ebc6470ddc15b0540101025c1cb33fc8131ee4651150c3db0e04165042cc420ad65073410caa3128647164c3d10ddc2c30acc101025d2b41e38fd43da8f203c407af191c5930b0c2b3056c15034500003c40c4118e400031283690014c9f311809c0f0c000327c69317b800a33e4c4a1a4463717750e350d92f44b911f5479507e3dbcf253c68cf932bcc9f14f80633438cb41ee469c1098b7b1ed0cf6177cd1c03cc000312841b0dc40fb168c000327c5dd0f180f64224005312869118dc5dd0f180f62064005312869118dc5dd0f180f64d640633410cf432a8c401ebc6921070368026022a3410cf432a8c401ebc6a110ac22a3410cf432a8c401ebc6a110ac0990d9c6fcaee91fa3ca88bd22dc8131ee4543018cd0932bc7b4108409f3410cf432a8c4014e43c20da014c0260ea500111e0407cfd437ccda922dc3680530098310934a20289081a4c0f317c85e775ccfd43410cf432a8c4020247af164c5394124d0433d0caa310090d191c5930f443770b0c2b3072cd0433d0caa31007af191c377056c1cb24347af0f443770b0c15bbd8490d191c5390f443770b0c15b75b8f2014e43d10ddeab114e42c333d9d69341534a36a859410b05f22d74d0433d0caa31008091ebc59314e43d10b0c2b3056c14b177c3c11bf01029b26bb53c94caf03cd2f44b9107e20387b414f83382d74d0932bc7b410c03d60df009c50c65023410caa310064714e442b106c3d17590d0432a8c4014e410115f1ad047d43d60b201061ac8d0410ac41b0b0c1012dd902032ace04165037836a880a0f183714ad015c23085f224606a349511fa3ca88131ee45430a9cdae1ed053e027422a3410cf432a8c401ebc6a108a8d0433d0caa31007af1a8542c1ac8d0433d0caa31006a10b0c09d384c8c2246059410b0648018cd0433d0caa31007af1072aac38347b919084260b341653a80d0433d0caa310063814e441c0da0c8e3410cf432a8c4014e441c2dc5d5f3410cf414e441c059c3063c8053901dd4271b9069914e441c0b0c15b0554e9b47c52f018e43690f0ce041650cab4d28daa202890822b85df1a4c57747e88131ee459d150c2cd0c18f2a204c54375683063ca8813150d2b41074908018cd0932bc7b410849181a4c0a203cc30f0014dad1774371018cd0433d0caa31007af1a48642109837b05350e3001480d1774371168dd5510700f24d251f03c80d0433d0caa310091b192d0893a6d1f547948ae203863d178c53e10d037b4d6400536c85e3109837b2064f7b (by decide +kernel)⟩
def s444_38 : St := ((0x63c81061c01861841860803c600e1820000000800020c31060800830c31820000c30c10c00400c30400,
    0x61c81060c000608418608004208c1820402043800020c31061800830c31860800c30c11820400c30400,
    0x1063800000401861801860803c60821820402043000020c31061800830c31860800c30c10c20400c30400),
    0x800000000000000000000000000000000000400000000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x444_38 : PLift (ExclK d444 s444_38) := ⟨runQ_sound d444_right p444_right q444 t444 exk0 361
  0x1dc80014c4518dc3d00ad53534b9118c46050dd3af0df833e480e1ed0005311400531140053114005311400a38303d0000030d527c0f39bd864822f90d4341534a2028ec14d851f443acf24000030d18e4f6f0014f15311863704082c4000030d1a4c4693c44eb71168469af4d0d3770c34276f924a1eb00044bc11e2438ce1340b90893deceb73108d043f547af1a48638164c41c0b0c2b305300f202605df000030d10b2bce47851873daceb7af2549a5255db95240b9400111e246212f94d4d0e3384d01e36e0da89bc507a3deceb73108d043f552df241c8ad20247af1a84647164c53910ac41b0f443c10b0c2b30de0005177442a20640361ed064c0f580361ebc64714e43d10c340361ebc6470f4430d08303d60b2016008303d60b2016000ec3780408918165042c18dc3c603d9ada0c4c0f7027490c1ed042a0f405df1ab490820385e314f8693312cc9c0014637177442a0f40d140014637177442a0f412b4001480d1ed05dd10a85a3027cd0932bc7b4178c3c70db431305440f7027409f3424caf1ed059814f83c70b2015103dc09d018cd0433d0caa31007af1a4841c027cd0932bc7b40f1c36d0c4c151027409f3410cf432a8c401ebc3c20da030e05300981dd51f547947b40db409f34247b40f1c36d0c4c151027433d492ccab10742c4027cd0932bc7b40f1c36d0c4c1510274972027cd0433d0caa31007af0f083680c3814c0260e2203cc5df2028000106c6a2246c64b00145dd0f40f1208a8d0932bc7b41a9809d3c40637177442c2555db40ce01cb3410caa31001014ad091822f859820387b4193053e10c02c80580f1018dc5f217745a10de1daf10acf163118976247090c1ed070018dc5dd0f180f63271197 (by decide +kernel)⟩
def s444_39 : St := ((0x1043881061c010618418608038608e1820000000800020c31060800830c31820000c30c10c00400c30400,
    0x61c810610000608418600004208e1820002043800020c31061800830c31860800c30c11820400c30400,
    0x1063800000401861801860803c60821820402043800020c31061800830c31860800c30c11000000c30400),
    0x1000000000000000000000000000000000000000800000000000000000000000000000000000400000000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x444_39 : PLift (ExclK d444 s444_39) := ⟨runQ_sound d444_right p444_right q444 t444 (exk1 x444_35.down exk0) 465
  0x106c37118dc0053c54c4618dc000106c00a05552ff18dc3713540e040028cfe03cc00a33f85df9b1102e40787af14e441c0f0836805300980028cfe35403d00dd8693508902e40787af191c5390ddc30d0028cfe5074971164c3d10c3415b4bc00fb36a842c000101e353c1621ebc6380f081621ee46420f301553540646107450420246a1164c5390f1820c16744350f6c2cd0594d5024600000f18e2200d87b419303d600d87b419303d600d87af191c3d108305980f582c80581d5008305930f442c30acc15b3f5410225ec9181c1442c384c0361ee46510f6dd461a84539752c5041a9853e00ec64714e4377056c101025d418165070510b080a246107a35400361ebc6470f440361ee46510f6cd5021cdd411bec6470f442c30acc15b0540101025d30e00d87af191c3d138880004078d4f18e400035603690014dad35503c30000dad1a4c5ee2568f753c6c8131ee45431ab490820385e314f86ad2448813150cd501a4c0f30014d581a445dd0dc40fb47c4ec1312cc9c0000d58106c37103ecd140000d58106c37103ed2b40000d58310400035600053560c460270cf61a80646107400a3da8d4f0f1800a381cd5833fcc4224601cb3f50f6a3c80f101ebc6a1164c42b106c3770b0c2b304040973a58caf327c70010c0106381000a3830db2072c80e1ed064c14f83d60df01600419d3c1c1459d10942bd0554d5033d8c420000c4a4c3800035612b40000c4a38880003560d140000d5831046390000c4a0da4005327cc4602703c30000c9f1a4c5ee0014d5833e40633438cb41ee469c109800536b4d5433d85df34700f31a8d25447e8f2a204c7b9150c0633410cf432a8c401ebc41c018cd0932bc7b41086fa236e0db23410cf4164c5390da030e0b0c2b305300981e88b7b1ed03130275d0f20290e33c848ae177c0f32420693246c64b0dedd3714f93034bcd0e71ed070018dc5dd10b14134bd07b41c004300b200054bcd07d384c00a22dc4260554369743cf253834c4a24488b7204c69c150c0f3743cf2a24208131a70543177cd503ded19700150283dd4f24179c371000037103ecf6f327c6932064000356000040b501e3dd4f1f33d837103ec00a33f8ca40f403761a4c5a30025089 (by decide +kernel)⟩
def s444_40 : St := ((0x1063c81061c01861841860803c608e1820002041000020c31060800830c31820000c30c10c00400c30400,
    0x63c81061c000618418608004600e1820402043800020c31061800830c31860800c30c11820400c30400,
    0x1063800000401861841860803c608c1820402043800020c31061800830c31860800c30c11c20400c30400),
    0x400000000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x444_40 : PLift (ExclK d444 s444_40) := ⟨runQ_sound d444_right p444_right q444 t444 exk0 643
  0x53c54ebc311400a4208e0c00007ae14e40053c54ebc31140053c54ebc311400a4208e0c0029352420800a4d4908238112ff0b10db903cc693168400a4208e0c4ecc5df0028e0c05586a20014f15327cc460de000a4208e0d00007ae14e40053c54c9f31180053c54c9f31180053c54c9f31180001eb8539000080814e400020207b016511e24d28db9246037847d063717745a14d8442c1dfcec14644f1bafdabf10b3670f168d25447c4d0e3ded3624c21092387091222e069c19084260f3015600007ae14e437824806aa438c00a383069118dc37103ed02052babec3118ebc47c4fde3e10d0e9c28ec13c493534be48c71c1465117dc4350f2c381055410b00007ae14e535c1a4c5e70dc40fb36a857747d51e50c4c09d00007ae14e536110b091b192c37b0014c4518dc5dd0f180f63c48a3b40cce1736f4d0932bc15103dc09daf9d3084248f843ca86420f30372055809f42350333410caa31143c70db415103dc09d1ec463d0f1c36d0c4c09d2e653083e10f2a38483cc0dc831815dd1f54795033385c3c70c4c09d28ed033385c15152a524b32acd0503cebe240cce173424caf18f44210db410236e4693177d028192cf1a1aa80053c54c460de0dad9c1508d40cd0233c94f1a385cdbd3438c4a0e0442c438c005311463717743c603d8f6c00290823834db21a583c6327000517743c603d8df500145dd0f180f64b84b763dfccaf2435de62b45de147d443c3f643d604191e23c845f20de08c2193091836b870010c134e4bd12e44090f1a0dc4005311409c1a4ebdd4be50833e10f2a24488b81a706421098155177cb990dc864b3e10f2a03cc00a1080313054108900143170541359419c0f702753034be10283ca8e1c24488b81a706420f3037b4b90f1a10d10e335411970014dad35500050db009c3e0cdae35503130de4dbd0db415103dc09d4d7524f40a06aa0014d531aa8c9c41f53b3177c00a4640c460270f83435ce1736f4dad25a46a617c837c04191e6466d19045f0c46001463c027036903d800531280a1438cd5000290783da8db200292ee47ad19045dcdb232705df10b003b3280c460df036c04180001eb853936c85df1a583c603d8005311463d109837b3dedddc420cf1b24848c72590dae3550ca031183d62590dae3550ca031183d6775d0833c6c65117dc3db059410b00ed0833294165042c03b420cca5059410b774803b420cca5059410b00ed07e32801600419dcd2590dae32802b53540e040f48f6c2460c4b5290d5419305f20418cab19048be4d2842c0de10eb0f18f830014f1531146939c010d841f8e0836b8d54329469c177d0200014c4518f44260ded1f100145dd0f180f64c3800517743c603d8e22001431202706aa10d10783de400a22dc64210801503de477f4c2119142488b81a8907d17ba6fb3280c460f1c09c439d033385cdbd1aa843441f4f830da495f3dd4381042d1eb464507d2462bd80f1c15136f46aa10d03130ae135d4c0d2f3439cf8303cc00a108031336a9adf0df01064798f753c58e0d329497b24848b71a583c63e0c5e740813b33ae0cf6 (by decide +kernel)⟩
def s444_41 : St := ((0x1063c81061c01861841860803c608e1820402041800020c31060800830c31820000c30c10c00400c30400,
    0x63c81061c000618418608004608e1820402043800020c31061800830c31860800c30c11c20400c30400,
    0x1063c00000401861841860803c608e1820402043800020c31061800830c31860800c30c11c20400c30400),
    0x400000000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x444_41 : PLift (ExclK d444 s444_41) := ⟨runQ_sound d444_right p444_right q444 t444 (exk1 x444_39.down (exk1 x444_37.down (exk1 x444_36.down (exk1 x444_38.down (exk1 x444_40.down exk0))))) 341
  0x9002400a33f800017b03cb18dc0000c35daa38347b919444350f6c2cd1e9cec13c6cf75231c3db33d85941bf015cbc80db34be50dd3f78e0d34388bd22dc8131ee459d10982cd377507e4090e0836b8caf20387b414f82c83db03d01a4c00a106c37103ecd14002841b0dc40fb4ad00053c54ebc31146aa10d1359522c7af191c5393abce0337cc8bd1a845ed0f443c1af106a1191c5390b0c10115f147c47851873daceb71ac9da59bb12ef5218b9400111e246212e13deceb73108d043f546fb17b453910ac41b0f442c304066e7461ebbf4928fd43af11f125c45ed0f442c35204971191c3d1153efb6407c3d10b0c15b04040043da91f120288c217c910c40a46510f6c2cd042d47c17b43d10b0c1013aa910c0f442c3056c10110f095f0405da04350cf647886484bc0cb451f05ed0f442c30404eaa44303d10b0c15b518d1e219212f03108f6c51dcd054620ec1153edc7407c3d10b0c1012e3cfd5202918c23085f23c8442c1bf134a94313491bec64714e442b106c2c34bfdd9b4bbd01f191c5ed14e517951c901f056c1550404d149b892ef407cd0410ac41b0f442c3056c15504052b4000041b0f0ce04246059436a800a33f80f30028cfe4d6469118dc3780028cfe76587af164c3c20b0c2b39b740f9024045a764468566a42bb146000441e90203f78f7b4374e0436a8c4218e43c3053518134388131ee459d150c4260dc82cd11a4ec13c6cf751ee437233d80a203cc8ae1a4c5df00005920dc40fb20640053114637177442a0f41089002869118dc376438c00017b05dd1098376168c0093270009465cd5000253b32a00be1 (by decide +kernel)⟩
def s444_42 : St := ((0x1063c010610018618410400018600e1020000000800020c30021800830c30020800c30c10420000c30400,
    0x4010618008208418608018208c1820402041800020c31041000830c31840800c30c11000000c30400,
    0x1043801020801041000820001840820800402041000020c31061800830c31860800c30c11c20000c30400),
    0x1000000001000000000000000000000800000000000000000000000000000000400000000000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x444_42 : PLift (ExclK d444 s444_42) := ⟨runQ_sound d444_right p444_right q444 t444 exk0 647
  0x1c647d51e51ed04e40db5e27203863d14f836d788853e139036d0c4c26e1ec463d0f1c3130d1cbd57874db842244df0f0836809a414c0d3030e0531530001273c4bc050936a83c31074e082f40e13341502f4360bb74ecc908011427f54ac0044ecce044bcd07d408cdbdbcbd0d34d286fc32bc4e40f1c36d0c4c26e05449724a704e40f1c36d47880f30264ecd34244e40f1c31305440f70274c42786026e03dc09d4c383bf32bc4e40db431305440f70274cf6001490c1a8800018f041c02743d21ec08ae177c000434842c001490c03d809d1920ba3549935d40cd023aad90d34d2830f23085e214f84e410c03d6058009d2461e132ea1521255496e3b20c075470bcb30303ba54480044350e0432ad2f341f5033408cdbdaad90d84d2924b47c4f2125c891822f810219305f217886a20f48fd920387b41c0053e139043009b81600de0ec34234e1732bc90d20387b41390ec34234e1732bc80e1ed04e42f18db832a8c40202463814e43c209a4bc636e0caa310080918e05390f082692928db832a8c40202453909a414c03c8a9536e0d0433d03c209a414c2f04a9536e0caa09a414c03c950d40bcfd53c844e024206931074369026505336e0caa31008b81a845ed14e44df0f4415b03c6f2a47e90923870dc222e08131ee454309ce73736e0809191c3d12914db820247af14e42690404a4536e08090f4415b0405e092ef080953a924b3c853bc4d647051a885f22914db820247af14e426904045df1380d050de036710b0ebe385cdbd1ed053e9cc8dbd343880e0df00a15422f2547e8dc234386ab150c4e92d615031eecebe385cdbd09b930e47c53bcbd9864c139037c09b934a05701023f547b025ec70510b08c217c89189cb4e1c37088b81ee4642150c37204c0e1c370881317a027f36e04df0f08269053027f36e04df0f08269053041d538102f1ec08ae2db1092204c6420dc88be341672842207af14e44df0f083682928dbd32bc80e14f84210db426e054409d2a54db832a8c40137c41c0f082690530098112de0436f4caf0f1c26e02754fe10703c205312f077fd2ff492d1f11ec00f3b050db83410cf41ebc539137c41c16414f936e0caa14e44df538102f4eccf2109fcdb83410cf4137c36809a414c538102f1640bb702894f409fcdb832a84df0da02693ae402c004cbc636f4caf2038775112c27f36e0caa09a5dfa0d3027f3848db809a471b06dc27f36e026953a9359384ccab341441d0534fd5492c4e01ec06390f0c36947c40994c394e040bd3b33c840f322b85df2420693289c90822b88091ebc69218e05de14e44df10702690f4840024208091a484df10703c209a414c03c8648b744dc234388b81ee454305586a2b03cf253424caf20387b414f84e4055809d2460bad2ea27234f994e577d48c204c0e12177d3b340bc97b24606a202651fa3f78dc234388131ee454309cc42c0c3c0054d352f4177437177c0e123410cf420247b91a48642150c4260f3037b053502053812fe40b901e24208ae20247af1a7063d178c53e13904340decdaa438e71e107030e03c80983c80d0433d091b192d2e1 (by decide +kernel)⟩
def s444_43 : St := ((0x1063c010610018618408600018608e1820000000800020c30061800830c30060800c30c10420000c30400,
    0x4010618018608418608018208e1820402041800020c31021800830c31860800c30c11000000c30400,
    0x1043801060801021801820001860820800402041800020c31061800830c31860800c30c11c20000c30400),
    0x1000000000000000000000000000000800000000000000000000000000000000400000000000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x444_43 : PLift (ExclK d444 s444_43) := ⟨runQ_sound d444_right p444_right q444 t444 exk0 493
  0x17b03c618dc00a4208e0d18dc0000c3400502711f118dc3c633d8c420014c9f311890c03cc005354c6930754f203c405390da026903c8005354ccf610a83d0177d53f3c80f101ebc647137c3d10f04005354cbcb22f44df0f4410147883c603d8c9c0de27460f443c10dc525447e8f1a24848b7204c7b91a4463702908131aac3db001409c32ac69118dc3c633d83130028cfe32903fb1ebc63814e44df10703c20da0269056c1550fec7b418f453e13903c70db431309b810633d8693177c068203864c10c03d60df016004180a420246a10f443f613903d60df026e04183f6137c3d10ddc26904040970fd84df0f4437709a4101025c22f01a06a114e43d109a415b0264d5047c442c2460d0501a081319444350f6c381059410b02908091a843d154e88c22460f6c3108068202464710ac41b0f44377056c150040409734500003c40c4118e400031283690014c9f311809c0f0c000327c69317b846e41f8fd9342453e14248ae1ee469c150c50922cc7b414f8cf6177cd1c03cc005312869118dc5dd0f180f64d64e0836a8000327c5dd0f180f64c380003560c410000d580014d58311809c33d86a0191841d0028f6a353c3c60028e073560cff3108918b06502e4078f203c408091bec6a1137c42b106c37709a4101025ce9632bcc9f1c004300418e040028e0c36c9e36385c7000df01600271e311ee4705194454310943db0e04273055410b3540cf63108000312930e0000d5834500003560c4118e400031283690014c9f311809c0f0c000327c69317b80053560cf908e4db836b4d5832d08131a703180014dad3550cf6177cd1c03cc00a33f8ca40028cfe32901d03ca8e1c32d07b917a05430dca74136f4ca03118971243053e139031309b8cf60f0c8af3470bda4c0d2f33f64f253c68e173424caf327cc4a1ee463717c85dd117ce1736f480e193063c33d83780ca4fd9385ccaf327c7b414f84e41084130385cdbd20383133b5c36809a414c1d98ed70db426e05440f70274ed21ec0f21438cfd524208ae177c6930028cfe329153547ac81317c85e709cce912fe080e19303d6058010678b0dc232d08131aacd05438c7051a4463717c85dd3c84378347042c42253b30014c9f311809c43ac6960f180000f180f640a0db2177c8190000c9f00152ee47990e135412df18dc3c603d800036b4c9f10a83d0177c549 (by decide +kernel)⟩
def s444_44 : St := ((0x63c01060801861801860801860821820400000800020c30061800830c30060800c30c10420000c30400,
    0x4010608018608418608018208e1820400000800020c31061800830c31860800c30c10c20000c30400,
    0x61c01060801860801820001820820800402041800020c31061800830c31860800c30c10c20000c30400),
    0x20000000000800000000000000000000000000000000400000000000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x444_44 : PLift (ExclK d444 s444_44) := ⟨runQ_sound d444_right p444_right q444 t444 exk0 531
  0x5354de95311880e1a9837c09b810656c90d841f902425d8d500f4a7694630dbd3280c4625c490c139031309badd63dd4f1b3b04e173830ca51ee45430dc827340803d0177c0000db0313027130e0000f6a246c64b47c55ad20246a114e5e901ebc647137c3d10c36c283adc64717b44df0f443770c36c231a8464714e4269056cc027a2c5390f44269056d0624d2676436e0d4e4d6518722f46fb191c3d1b0788bd191c3d100109732fcd5a81ca95a35679062461c269040559940bceb822f87b01a886480f49353385c97b1c150e30de05ee7a191871bec5ed0f443770c352e1bce518736e064717b43770c34269056c101027130e3db0c4213800000c343690014d5303ccf122460c9c177442c0014d539d7c077004c90a09fde8107043471654f0e29b505d00113594bfd1e2422502f3db0f124360e0431086390da415103dc0994630dbd1ed053e13903c70c4c26e3b850d841f90240f1cd5024208ae177c3d01a4c00013783c603d88190014c4518dc5dd10a83d03dec005177442a152400518dc5dd10a8f2156510833dd4ca5150c15502908091a843d10f040a420246a10f440a4204c6ab0f6c6b71ec09181bf06481f0080918e03681f0080e18f436d0c4c09c14247b022b85df1a4c0a420386a60f580a420386a60f58ac7029080e1a983d640bc97204080a420246a10f4406820246470f4415b040406820246470f4415b040558f31084e00de0068203864c0f5837c058010624b46fb191c432310902030080681a846470f44269056c3f60f4426904043f60f4426904040681a846470f44269056d58a2b086a1191d57b47892f0408006809a415b04043f609a410156151e24bfd5804bc102f3db134a0de022f01a06ab19443db09cc16501a06a619303d609b816055ed1e24bc00993540c42138091879f02732f6442c1f008090f44377040409718e406820247af14e44df10ac41b09a415b05543691d84ca0311891c243080e1ed04e409b809c0f0de773adcd4f326c8091ebc4df09a469317ba75a0df01064630976247090c23088b71ed070018dc5dd0f1935902908091a843d10f043713dec22f0ddc30d353c9171c006371774f211ed81010270f6b3adcd4f22f470017745493b7107e409080e1ed053e79c919132948130d1c7c520387b414f84e40f1c26e40bc9081a4c0a2177d35c3e0c0f30000c452f5c5e30f3031302908091a843d10f04371057130e08bc37c0284d54247091122dc69118dc37103ed1f108bc37c0270d54311891c24448b71a446370dc40fb20650d83820daa (by decide +kernel)⟩
def s444_45 : St := ((0x1063c01060801861801860801860821820400000800020c30061800830c30060800c30c10420000c30400,
    0x4010618018608418608018208e1820400000800020c31061800830c31860800c30c10c20000c30400,
    0x61c01060801860801820001820820800402041800020c31061800830c31860800c30c11c20000c30400),
    0x20000000000800000000000000000000000000000000400000000000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x444_45 : PLift (ExclK d444 s444_45) := ⟨runQ_sound d444_right p444_right q444 t444 (exk1 x444_44.down exk0) 558
  0x240004078d4f0fec7af18e05de14e44df0f083680c38269040409c52cd0243c6cebc3834be122e07b9190854309cc1600554d501a806461075e6d4bf902e40786fb191c5dd10ac41b0f1af34420cec138348c71ee46ab19445430f6c2730594d502462755463080e1c0064c14f837c027045f36f480e193037c027045f36e0809191c37779a0db8137c37709a415b2fa52ff25ec91810b0e13798d1911ee470519444250f6c381055410b0290e0836b880e1a983d625b8e032024647137c37709a415b08bceaf22f46a10f44099382251b0ddc15b384c91810b107a354275020247af191c539137c377056c1501ed8e0d204c7b9194454310d43db0e04165042cd502f65e683848e0736e0dad1bec647137c3d10ddc269056c15004040974c380004078d4f18e400035603690014dad35503c30000dad1a4c5ee55d93034bcd1eb41f4f753c6ce173560ca5204c7b9150c130385cdbd36b480e178c31308e4813354069303cc00036b45dd0f1800a329064b0264f210000dad17743c603d85490000d58106c37103ecf7b0014d581a445dd0dc40fb47c40053560691177437103ec8192ff51eb464481317dc543797a5161c1442505711913b04dc2204c5f7150c2734445191370881317dc54313a42734445191370881317dc54313a427355c5058385cdbd20384e40f59e4a385cdbd09b816010ca5164630dbd17c826e0419e6836e0269056de592fb83d109a415b7950bf3559de6809a415b2c71e6809a415b793d0e322f918836e46480f491e23c493595589e6836e0269056d55d4d641024c38e13138091810b0be94bfcbe44bc09721c150583848e0236e0809137c3d1556097b246041d6b91191204c5f709cc10b492cc427914ec11aac5f7150c4e93541553202453910ac41b04046397900e123808db83538539056c15504045df32707b00de07613280c46247090c20387b4139026e02703c378ecf16385cc46243080e1ed04e403cc50e40cce1736f480e1ed053e1a4c50e40cce1736f480e1ed053e04c0e1736f480e395674b09fc0043810f6b310490c1bf00f34630dbd20384e40f1c26e3b490e355384e92f64130385cdbd20392f01780e1720384e409b8d5004c0e1736f480e4c38a2724208091a4863814e44df10702690f487b022b85df2d10ca5204c54305586a25524f753870ca5150c1562460bdf5510bbc4d892f81c000f30264f1b3b04dc23294813150c27310b030f0028ca4106c3c6143902e3848e0236e0d4e20247af178c53e13904340264f2108d0313439d033354c8b31aa843447c400a1ee041b0f180f6152413020245de0c38e123808db835389201aa8f7b0028c9f19085e310d081942253b3 (by decide +kernel)⟩
def s444_46 : St := ((0x1063c010618018618418608018608e1820400000800020c30061800830c30060800c30c10420000c30400,
    0x4010618018608418608018208e1820402041800020c31061800830c31860800c30c11c20000c30400,
    0x1063c01060801861801820001860820800402041800020c31061800830c31860800c30c11c20000c30400),
    0x800000000000000000000000000000000400000000000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x444_46 : PLift (ExclK d444 s444_46) := ⟨runQ_sound d444_right p444_right q444 t444 (exk1 x444_42.down (exk1 x444_43.down (exk1 x444_45.down exk0))) 663
  0x1eae4d252ef434d01f545d5c13030c0756f00044bc11e64630f2132acf7a9db8f124224e0436e102f241c8ad20246a117b4539137c42b106c3d10ddc2690404097000009703cc367000036702603c318dc7c5434d07929287c5b0b4eb77aa44c37a907ac00112f047891877a7d1f13c84cab3f50f7b42250d33810db840bc8091a485de137c41c0da014c03c809800005dd0da0918000041b05306a20c3c00013784260dd881902908131aac6510f6c0a420246a1137c3d10f046b71ee4651150c6b71ee4651150c06810b015c24603783b710294be508322dc8131ee45430f403761a4c50922b87b91a70543177ce0836a800a1a446370f403764c3800a20487b81a443761525e9a4d8930843b109238308131ee454305581303848e0236e0d4e20245de0c382393870dc2204c4260f3037205580a208e4e123808db8353880910703c20da014c02602393870dc2204c4260f3037205580a216692ff0c3c7b008e4e1c370881319083cc02888be03cc693248000017b05dd10983d041e8821117ce1c3708813194415641e069118dc37878395171eed2fe40b83d1381097b24604e937088131ee46ab0e04273042d07818dc54710b0be410ac41b0f443c1056c1554be497b24448b71a446370dc40fb36a93b30024cf6002400908d0313439d03322b85e310a9028246c64b0dec819b73030e026135847c10e24348fd43c80d0433d0caa310091b192c549536ce0d22dc80e18f45e7139026e0274a40040409747c10243424caf243480e1ed05f2179c53e0d9c0fb1bf134d4034809191c4df0ddc36709a54cc0da00f24bf90884078f2032a8c4020246aa17c85e70264e1300003670260549534497b1a4410b1adcdae1ed064c14f934d423037138109189c6442609ccfde3ca8d0e24488131ee464b4edd01220245de137c36809a501220245de137c36809a54cc02880f34d64920384c46e420cfde3834d0e150c42c0c3c00a10803170284819b028caa31008091ebc69218e04df0f0836809a409825b8caa31008091a8464714e44df10ac3d10ddc269056c14b0ad8da91a84647137c42b0f44269056c14b02643671bf046e420cfde3834d0e22dc5430d1ccaa310053909a409877ac34732a8c4014e426902612ff47c49081a4c0f3179e5113c80caa310090d14e42691ed8e084034809191c4df0ddc269384c6fc040a71441f90243820dae1ed053e08bd4c741f880e1c00ba305700993820b9e1ed053e139026e384c42c23085f2246046e420cfde3834d0e150c1550a9cdae1ed053e02754c236a4caa31008091bec53909a415b08bd4bd01a0db31ee454301a0da91a844df0f4426952e006836a46a1137c3d109a52ff47c4d0505700993820b9e384c8c2246042c1922c0536a4caa31008091ebc638137c3c20da058b382017b1ebc63814e44df0da0269384c8ae177c693161816cb00017bafece0836a86fc25c45df0da525447a8f2a34388131ee454309cc34724240a203cc30f11cc30e09a40984d251f03f50f203410cf432a8c40246c64b42243470274f2532bc90d22b880e1ed063d178c53e13904340ded3590014db2178c4260dec81900288121ee0da9246c64b0dec5494350d503ded197 (by decide +kernel)⟩
def s444_47 : St := ((0x1063c010618018618418608018608e1820400041800020c30061800830c30060800c30c10420000c30400,
    0x4010618018618418608018608e1820402041800020c31061800830c31860800c30c11c20000c30400,
    0x1063c01060801861841820001860860800402041800020c31061800830c31860800c30c11c20000c30400),
    0x400000000000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x444_47 : PLift (ExclK d444 s444_47) := ⟨runQ_sound d444_right p444_right q444 t444 (exk1 x444_46.down exk0) 638
  0x14f15327cc4600292f8383400a4208e0d0014f15327cc4600151e53dbcf1600007ae137c00a4208e0d0029082002908238112f02460c424d2837836e442c3c9000a38308b70da40053c54ebc3114bdc1a4c00a4208e0c0014f153af0c452f700001eb84df00151e54630f1500151e5463043700151e546300054794f12384ceb832ac0f3436134a1a4cf6f327c42a0f40db2177c00a4be03cc0dd89201aa90e32ec93bc4370e0c109815600007ae137cdad0de09201aa84344d6678c43750831c1465110d43db0e04155042c0001eb84df1a4c37103ed0202f68e179e1ce044235033408cdbd9e090d84d291f54794fd93dfcf253424caf22cc09d00007ae137d36110b091b192c37b0014c4518dc5dd0f180f63c4a77d40ccfd9385ccaf0f1c36d05440f70276c554c20fde3e10f2a3870d0e19083cc0dc81569de10333f64e1732bc4210c4ec504c20fde3ca83720c601561ec463d0f1c36d0c4d5e93f78e1c37083cc0dc95e43f64e1732bc3c70db431305455b74ecd2ff03ccd050264693177d028192cf1a1aa80053c54c460de1edb40cd0233f64f253c68c4a0e0442c438c005311463717743c603d8f6c00145dd0f180f64b8400a4208e0d36c86960f18c9cb12d2f93834d0e24488b810983cc055525447e908c192c37b00288b7179d08711b907e4090fd93dfce0836b8d0932bc90d192042c002841b0c5cf12b118e0836b88c21c0064c0dc534e4090fd93c68918b1043720288f2a343864b109837b49511fa437508c03cc00a108031732700050c5c1504d6506703dc09d4c0d2f840a0f2a387091222e069c19083cc0ded2e43c68434438cd50465c00a3dd0ca40028f743290005243009d00007ae137c42c192d0d436e40053aecc457b58ebc439d08d40ccf753870dc224488b819083cc0dc8156149d24f32bc3c70db431305440f7027519741f53b32f7000a3dd0ca4408000536b4d5419200003c7ceb636c864b4d850eb10b0693001409c479918c43ac91800290d73af0e072f704200541ed14374ebc2f7070017c85e7108000a1080150438d08c3540378b0f0c4b4be51913294921231c70519444250555ecc479918c3550ca03118976247090c1a985f27b1cdae1c0064c18f0ee6312cca51c146513b98c461c0064cb0dcec1329470517dc3db577d5da311870017c83d605801061f295da311870017c83d6058010657551e24d28e0836a92f0246118819048be408042c0de10d843ad08c57415cb7b09ebd38350dd4d652ff40cd0894630ca0311891c243064c18f05f210c03d60df036c058010636e43c600007ae137c3c603d902836c85df7ae0ebc2f850d84090f7536b8d54178c69357183c70c4c15103dd3034bcd18c439d08d40cce17354c6aa10d107d9dccec11c145f710d438105553624c211eb464509241f46960f1800a109415541e1eb34799033385cd533280c4624348b30db43c336c830fb0c8f753708ca525ec9211aac5f7464507d1a583c622f8102948070017c837c05801064bd11e64630f753834ca522dc696179c37140813b33c48cf60024a80 (by decide +kernel)⟩
def s444_48 : St := ((0x1021801061800820841860801820841820000041800020c11041000830411840800c10411000000410400,
    0x1041801021801041000820801840821820000041000000c31061800010c31860800410c11820000410400,
    0x1061801061001861841040001860061020000000800000411021800010410820800c30c11820000c30400),
    0x20000000000000800000000000000000000040000000010000000000011000000010400)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x444_48 : PLift (ExclK d444 s444_48) := ⟨runQ_sound d444_right p444_right q444 t444 exk0 332
  0x2a6c5f0a881710ac4d090544f6c3c48eb836a935346450dd21f07c816705520dc86cb4374f2a32d07c8465e7aa43747c89e94f2a32d119722b80a91ef8548137859f1b403c20da02521b40ae80f08368293c42105446d00f08368b169634004c24d1b40372405d35310991883810639168c3c33f55f3a3ae0d0521cc7bf43508af4081f0d103c3c20da040f0f08368009c7bf435059f26585522658552465c99109480724d4d1913f78af2109837201c8372465c01d00b001309350174d4d1913f7887c10980c7044804a492918721f05b84d287ca4bbc87c16e134a4788f7b3c84cab05d9197310c1990d6cfd90544c9c3108eb838106390f0c369168c2b134241513db07bf15250d422bd0202424daa2a3c0132a387be15204de0f0836824606931b04e031ef842c01c85520dc80401b2d0dd3ca8cb41f21f350b78013102824d30f85b3036c00425c86fc4ef1f2b4d292f038108af18e43c30534f2a3438cb41f20372001011c18e4c200f0d0d41f8d2ff5880e130510fde3e10d0e21f037231080b32bc887c0dc84e02a3d197168c072154837201003b01f2037216b8013144c24d009c3b00dc80c730f83b00dc8c394d292f03c84cab4080e041efc8ae18e43c34351197168ca8e04fce1c1f200405880f2a3870cb40dc801d00b001326580a91f21620384d0d418e43c30da4549465c5a3261cdaa22b86c601c85520dc8356465c0400011197168df173108efa0664d0e15484260dc8c424eccdaa2a3c7e34bfc9091a4eddb4374fd921f07c81a7059c15484260dc8c9c077cf2a21f059c3db11f1 (by decide +kernel)⟩
def s444_49 : St := ((0x1021801061800820841860801820861820000041800020c11041000830411840800c10411000000410400,
    0x1041801021801041000820801840821820000041800000c31061800010c31860800410c11820000410400,
    0x1061801061001861841040001860861020000000800000411021800010410820800c30c11820000c30400),
    0x20000000000000800000000000000000000040000000010000000000011000000010400)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x444_49 : PLift (ExclK d444 s444_49) := ⟨runQ_sound d444_right p444_right q444 t444 (exk1 x444_48.down exk0) 320
  0x2463a434c5481378368053000a464019918e90d30da014c58587de002919018e90d422bc1511b04e0321c87be10b09722ba4c9c1524c4294950dd3ca887c1f2059c0dc91f11c0013a0f08368084497124308ae18e03c20da1080004c00a46401df3db06390f0c873310907b3ca887c1f2059c15491f141ec8771f0c54d293cc34260854d0f1df1258448ae167c211081c3c7007402c004e796121d07b21dc36f32adf0832710d41efc6390f0c369152490922bca8f38105a33db0daa4081f039e6d34e1f0c54d04d4cab4bfd24b7bf90761ef85481378f122ba0a8e2460693054441d3bd50dd21f07c80dc823eaaed0dd2bc8a9816b0ef543747c80dc8ef543747c80dc9eef1af0ef01b0401341c40db30a8c5c00113b34bc097222bc6390f0c14d46447c80dc87d47be407241c4c250a887f71b047be671cf0e1b047be23b12f047891884d290203c4890922bc5a30da443018e814d1a890d43d7891809212ff3810c423270a8f15248733db070002cc5ac0dc8108081c697169c3c725f46bc02cc5ac0dc89914350e043270ae922bc909121ef7a3294a980dc81089e6c7c81a703727bd1eef1af1602493d18c1a701851b047c347892f057f43c33810c422ba4c9c22bc9099e5823e02a419e2a4ca8325d85a70f1c21106785a70f1c90922bc4824080027167ca8e08456110010a8f24248af4080693022ccab1ba46c1380c36832ac6a236a88731efcf6c4350549054441d306c5940a8935321f07c81670552109837247c46121548f7b3ae0cf6 (by decide +kernel)⟩
def s444_50 : St := ((0x1021801061800820841860801820861820000000800020c11061800830411860800c10410820000410400,
    0x61801021801860800820801820821820000041800000c31061800010c31860800410c11820000410400,
    0x1061801060801861801860801860821820000000800000411021800010410820800c30c11820000c30400),
    0x20000000000000800000000000800000000000000000010000000000010000000010400)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x444_50 : PLift (ExclK d444 s444_50) := ⟨runQ_sound d444_right p444_right q444 t444 exk0 442
  0x288121ee000a20487b87ec8fd93c94c4505443c4095eef83f78cfe32d07c810983720da8d0e32d04261ec10202028daa3c691972420693031d0243af0caf3db2c6e0f24f09162cc6b0b2059410741510f0c3694d392f446310243af0e0836b8c9c22b800a3dbcf2424600fe0b3481316743723c10f1b204ceff1ed03c709ba7c39ef8c70095c36a1ed016742282cd09cdfad0ad83c9004c5cc42282c831e86e442282c859851884bc11e24d28eb818e43c30da426a4350e04165102033d8c422028daa10841511a4cf6cb1a4f8432d08130dc8273b190f84342437209cc2987e78d0e32d037209cc3b5095c36a1ee4b71031cbc10da87b9059d08a0b3427304ac269106524b59712f047c4e041650fd53c84cab4d2902036a880a053441d242069304ad2f420387b409b8f6c465c8ae1230e0d1675f9909b924f4090f1a465c9181382e7b43747b916743720b35f8a4374f2a32d07b90b342570d950dd1ee42cd319812b0d950dd1ee42cd031df947d9c5c236cce0424250dd0dc82cd05edf8f0f240137d9c10316cc0db00109721bf13bc0d950d44bc0e0418e43c30534d0e0dc82cd175934a36a87b03c84cab492c26a47c5020202919729507b9240017b095c3c90d301510f0c3720a61f85343837209ccc4d16f4c4b0dc82730ac49320f74c4118e0269124410316f4c410dc82691b683c91910013059c5bd31042692dc5197381063916503c30da534a4bc11f1492cd2e3ae0fd53decd05031ccab0b110d4053441d4080daa1ec080a05ec8721ee42c33184117385ce0c32bc2c805ec7b04d291970f10daa24027b905ec25700103bf0544cf64080daa32ac7b02028f2124206937dd8f6c7dc42fc05ec211001090910840db03e4013059cc2a31700044ecd2f038106390f0d19116742cd593534a25c86fc09212ff59206a236a87b00544c5736a4c52138042c6bb93531ee459d10983720b351f10d8101f09a4f2133e8f6c32708ae1230e0d16767b4311836d09b817b1230e08203836d0b21f6c3108daa1ec0f6c7d9cf2a32d059d0dc82cd1230e043dbc48c3820dae33fc59d3c49197246053a (by decide +kernel)⟩
def s444_51 : St := ((0x1021801061800820841860801820861820000041800020c11061800830411860800c10410820000410400,
    0x61801021801861800820801860821820000041800000c31061800010c31860800410c11820000410400,
    0x1061801060801861841860801860861820000000800000411021800010410820800c30c11820000c30400),
    0x20000000000000800000000000000000000000000000010000000000010000000010400)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x444_51 : PLift (ExclK d444 s444_51) := ⟨runQ_sound d444_right p444_right q444 t444 (exk1 x444_50.down exk0) 345
  0x27eb32941514d4d1913dd4cffbe9d2f9055ade52680013042040f1b91fd57f4112a59985c216f40043c6cc9c1ec053a0b367e60ac42d400111f13decd051ee05a3492cfd521ccaf2126ca8e0b3480a312c5b832ac27309707bf4bc102022bc6390f0c14d36cce044d4d0dd24484260dca7e13c6cca516904052964f1b20056892ba0c84001168431fce080f1c49b382081d1b7c49b382081d1b689a0176c013061449b382081d09710d4478863916503c30da52f0462134a0b1167f0f3881d0dc86df1b9081d0f1c6da268001306143ce207425c43511e218e43c30da52f0462134a168c87315247bf170853a2ba4a8f3c48c9c4080daa3db04210544cf69f70e0836b918c3dd4f1b33fc4260dc93b31a4e7d74090f7533fc37205589186bcd2f94644f753c6ccff0dc842cb1cc5d636cce044d4d0dd3ca8cb40dcaf7f268001308448ae18e43c305350dd3f78f2a3438cb42ba0a8e10983729f48f843ca8d0932d1f7b47e8d0e0dca7cd3e10f2a7f043727ef02982680013040d6664374fde36cc2cd59e853a4bc06390f0c14d2ba08ae9f202982680013040d68436cc81316742cd1fb566643742cd206454959d426a4bc06390f0c14d22b8d744374f2a0b347ed02a4c75323967f21c82c359982c3053025c40810d417449a0004c108171c2b1125840f59fc8770b2025c43510203f54f7b3c848af18e43c305352f059c05944d2924b36a88191525fb709a8ae91efca8f06005a304d52ff1ff0e1306dca4f4090151384d3b30da51f13414cab10749091a4cc7000291ea3c68cf605443c718f4dae3114f6cbcf8c4b3c6d1eb33fc69c109837232711970024a80 (by decide +kernel)⟩
def s444_52 : St := ((0x1061801061001840841860001820841020000041800020c11061800830411860800410411820000410400,
    0x1061801061801861801840801860821820000041000000431041800010c31860800410c11000000410400,
    0x1041801061801061041860801860061820000000800000411061800010411840800c30411820000c30400),
    0x1000000000000000000840000000000000000000000000000010000000000010000000010400)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x444_52 : PLift (ExclK d444 s444_52) := ⟨runQ_sound d444_right p444_right q444 t444 exk0 475
  0x1354bf8caa3102c8221c90dd3f78f2a32d04260dc8daa7c845ac0f302dca010f2a16b03cc055807220885520dc82dc05d83680b4826806000271fa0368174434c7fe07e80da16bb3c84f7b107414d4bc10200b4d1f1168c9081a4d0d404fce131efc00a4348db213a06a204d530832d1fcb38343cc0014a8342250d4ba290dd3ca84e90f30372055ac7d3f78f2a0dc827305582bb5ad8fd421c83605ad8fd421c82664d28cab3c8502043509081a4c5e0384c7b000290dc38306a20b1165247c10884078f2032a8c40053058b9fe91f03f50f2032a8c40000101e36a53b31650e0404ac68514e43680b0c10d7fcc5430f301560ed468514e43680b0c14c36a89081a4d3594bfc58b3810167b1e03c70db42c80545fee59490883c806385948f2036a934a32ac908ba14f2531143c70db42c805449722e2902038105945ac400a4348db21efc6a2492c26a29fc80a22b96523c94caf9fd51fa43748b81098372055836017593534374db322e01561460db30f30372045c5180f1c36d099890822b96ac7fa48b80f301565a9c2de004d6a2040c180169cc7f15252f043506390f0c14c126c2c4020426a492d1f13f54ae93810daa4d2869332acf2140816524234f2532bcf134d392f424348b30db502004d530832d02619fc08b805581354bfccab1a4d3b3384c00a435d0281a8813f38707c8000041b0d5813f38707c8ba00f2a0f3015638105a347c50d4001490c04d4cab42505ac0f3015601787bf4ecd69d47892ff5a60000106d1e21651fe43ca85ac0dc815601c8822154837205d80b320883721f6415d22e0013275c24d0150f840dc81563e68103a010f201bec5d64d2834c24245e510752f00534cab38108af18e43c31efc54947c45a34350daa00290d740a053a001069336e934e4bd0fd93c94c45243463d0db413f1ef8e1320282d32a3daf83f64f253114a8413901511780e1c1ee42cd4ecc5ab00290d740a080d152440a32bc7c3138c26d054440a32d07c805590202a3c91800290dc38301763f5087216885920f0814c05d87c816b04260dc93b315082d3000101e36a480a3c480e00b482c709b502432bc8771eb80054bcc7ae0380caa311487220607be1688592152053813783c70b482c709b400009b52f01aa88081eb90e34eccf6c (by decide +kernel)⟩
def s444_53 : St := ((0x1061801061801840841860801820821820000041800020c11061800830411860800410411820000410400,
    0x1061801061801861801840801860821820000001800000431061800010c31860800410c11820000410400,
    0x1061801061801860841860801860861820000000800000411061800010411840800c30411820000c30400),
    0x800000000000000000000000000000010000000000010000000010400)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x444_53 : PLift (ExclK d444 s444_53) := ⟨runQ_sound d444_right p444_right q444 t444 exk0 644
  0x38511f5479519b3c94f1532bc3c794bd3034bcd02838704260f303724ecc00a4370e0ca0ec4264d392f440902484c0d2f340a13b332711880028ca41a8800a327cc4a246013f385c7c3138e8364bd124f437487c16703cc408036f16b03cc01c881d153436d0dbc3cc010036f0f1d6e84bc119747c45a343501354bfccab00290d740a0c4a1a88005408cdad312891804fce1c1f205e54d4c7c815484260f303720000cf442250d480810dd3b047c816b01713b0487c1670ca2012924f21dc5a71f6404a493c877169c5e543507bf1524daa4d284211a4c2484bfcc9c00290dc38306a200290d740a0ca524611880000fd33af0dad0000cf40000fd336b51f132ac80a001502336b4005408cdad329518814e80003f4cdb231280003f4cdb246207b00b4c005408cdad13a000a4370e0c806c00a4348db202a415821dc3c70db42d736a854933d87bf32ac6aa059e831242080e1ed069c1390e0416500003f4cdb209c816700282cc381059400290dc383015821f08121f203cc0dc82dc09212ff1524167124524f24207b41a704e43810594327000a16702cc1a8918822b800a165c4e8002859713a0f1224620164bd124f1390167387059d0f313b3a0b10884078269170a011a09c4e90f30372803063809a50d43dec7b036a8fd926940d616743c70b2026e04fc2c309a4e131efccf60000eb636c8f1232ac00a435d02831286a20000cf40000fd336c93b30000cf417086ee5b8ceb7310463833d87b036a82484bfcc9c00290dc38306a246208ae00290d740a0005408cec036c8cab246053a2a001df0da02d20b1c26d40908771eb80054bcc7ae0c9013f1ef82d20b1c26d000026d4080e131eb90e34ecc005408cdad001502336b42d3801c0004078da9173080e09ba8221ebd0e320702c413808ae001501e36b47b416ac9182a0013f385c7c31ecc2d706141df21dc2d7001502336b53b347892f01524c42b244e0d43743cc0dc81da09213084644ca5438ce13101681d202c0052a0d3b34bc11913870ca50dc80052a0d0d409acdaa40804211a4c00a435d028246000a435d02847c4c9db23011c20185db1fdc4a01391020165053a0f0c3693c44c9b18e02c309212fe461cc9b0470c98801c4a03848e0214e441b0dc82c304349af1c0014e3848e021ebc2c310753594bfc4e029fe52a38702cd2a3c0d110156de3848e02326c2c34080369108469331083c322b86394ecc26b36a80004078da947c40054078dad168c26a202823ea0610dd2a4ca8325d87b816b03cc0dc81da17a8a9822e05ac0f310e3384c40502cc82216b0372094820720745a70f1c7bf43510201084693001502336b47b824600054078dad1eb91f12978e171f0c18529787c3001502336b53b347892f0297934e25d88b320747c32978e171f0d3b3a04c18529787c8004c3cc04701b20664a5e1f203725b64e043270c420f0c63943511e220652f01014a5e1f0ca5e1f0c5a74ecc26b36a90201084693a03935946200052a0cda90014a834bfc7b015248730b4c6e900290d236c881300290d236c880815082d332ac6a23ae0cfa3db0151 (by decide +kernel)⟩
def s444_54 : St := ((0x1041801061801061041860801840061820000000800020411021800830410820800c10411820000410400,
    0x1021801061000820841060001820841020000041800000c31061800010c31860800410411820000410400,
    0x1061801021801861800820801860821820000041000000411041000010411860800430c11000000c30400),
    0x1000000000000000000000000000000000000000800000000000000000010020000000000000000010000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x444_54 : PLift (ExclK d444 s444_54) := ⟨runQ_sound d444_right p444_right q444 t444 exk0 596
  0x5393081ee42cd26a87b916743cc107930816743ccbf151873adcc411bec1e934391f137083cc0dc831809cc0a205392ff1ec02c4053514d461cf113adcdb81ebc6fb164c4df106c0983c9ce1736f49712430313209014925c490c166014925c490c16609b932ec14e3dacf1136e07af026041d13a42c44620e134bfc80a4d645ef4644dc213a43720c602cd028814925c490c13903cc0dc83130b200a2043414925c490c1660270052497181e859813909093db0eb84d6480a4bfc5f91c0207540b8f6b31047af0b0c09810745f91c00f2725c604d2068f701ed027007685f442647af26e410d05387af0ccc5db20cc3c73d01089165036947886e91a893590b112ff46210e33db080a3c489091074eb820b924b384c26a81c07bf054606b40b8eb736e026931484e010b08293adc3720c602690260f7b8198f6b3848e0236e0c9b164c41b09a40983c86ad44c20dc20dc831805580a247c4cf6ba5285e1ebc4e0461d02e3adce123808db83104638240080e0c4c09d112ca54139036d0c4c09d0000eb63106859090c0003ad8c41818605c18e0f213ded2ff13a42c44d6480a492c7b047c4cb142490380c609000c600a204340e50b36057108415103942cd098519709c00e540cc3c70c4c2c80544f6c3ae0d05384d3594bfc80a090ce123808db831042c30530098112ca540c600a232b285434383720558261384d197202924b47c459aab3d0883f50f7a3c80eb6380cd040f7480918e014c0f7480918e014c465cd045c043dd341080918e014c465ce0431083dd3410c4120246380530491ab2863813a56fc31091f1492c261465c1e44620e130704f129a0c5cc813410d07a4c410f1c5f40f74c4118e284f4789188438d3593c48eb82028d0910841513db06ee3f6415132716f721cc2c44bfc7b009a800433daca04c210923f64e1c342442c242069305392fe1ebc6fb137c41b0b0c9af4bf86fb164c41b26bd2fe1bec593106c0f91ee459d0b340d605393081ee42cd0bdc0db26d0ca7810ec9b00112f047891883f50f7a3c84db80b0c09805252ff25c870542647af10744e02028d050f0c9a5107859d0f302cd1efccf6438c26a053603947c0db83410cf420246fb164c41b0262c9634387b916742cd0740e1309a89aa1ee459d0f305ef370837202885ef3708372028814e4bfc7b00b101d0384c9a51078f843ca859d0f303720b347bf33d814da128db81bec3cc0dc82c305300983c481d03848e021ebc6fb164c4df106c2c30530f6c465c0b8422102e3f50f6f3848e023410cf918e02c309a40980000e023c8935836e06380260f224d6108840b8db818e02c30260e044bfc0b8384c14d06dc004270d02e3f50db83410cf418e02c305300983c4adea438902e18e02c309a40983db0e13465c69332ac5a43dacdb833d4c9b31042690530098a114098492902e3de8f20327d19741e88ae (by decide +kernel)⟩
def s444_55 : St := ((0x1041801061801061041860801840061820000000800020411061800830411840800c10411820000410400,
    0x1061801061001840841060001820841020000041800000c31061800010c31860800410411820000410400,
    0x1061801061801861801840801860821820000041000000411041000010411860800430c11000000c30400),
    0x1000000000000000000000000000000000000000800000000000000000010000000000000000000010000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x444_55 : PLift (ExclK d444 s444_55) := ⟨runQ_sound d444_right p444_right q444 t444 exk0 649
  0x106c0001be84e409a8000106c00a47a9190000041b3db0819001490c0028f743ae026a4d6400033d000033d04e409a800033d263321c87be15204de1be08721ef85481378fd520643740b113591084693bd0d0383e1081316744260dc8318028800033d01581f203cc0dc83180b700a221cc549a2050383e10dc232d03cc0cf51161ee43cc0dc8318028a87c166036d0b201b7423c7b49e4407c03f83680b0ce1e00b02f70240cca1aa000e1e8822003f82c310651f14bfd0e3422502f3c8463913803c30da53590c3c0991650fd936e056833d8e1332ac908108469309a880a5c907bf465d24b03f82cd204c59d0dc831802880003f4cebc05607c80f303720c602dc028887315242fcba7902e36e0c410f0830e02609be13a43720c600a212949081a4c26a1ec0cfa3db0c9c0028f6a312859d002859c823800a3da8c4a21cc7bf0b4c6a23c10f75204c3180288000106c1581f203cc0dc83180b700a221cc549a1dd1e636f4971243080e1ed059d0288158311890c21dc642169c2d71efe08936f49712430877207480d1f0c5a715343130b5c6ee000041b0b00e1725c490c20384e409a8cf61ec02fcb2bd0380f3031802888240524971243059d0b00e134bfc80a1ec0cfa22ac2cd16743cc0dc86f81efcfd54d65188327015821dc7c3138c2d707043bf423c80e0cb9038387037202885a33270cfa3db07b05c7d08f20387b4b2a8ebc1f0c4e30f1c26d07043bf0c9108f20380c2423cebc20385490b4ce133270cfa3db07b00dd02c44d64cc521cd0e3462090810846933c48151446d09240e0e1c37083cc0dc831802880fe204c3720c602cd0288220137c3680c382c309a40985c6802c5c54e1c37082cd028810d03f830e0b0c0980bdc0fe0c602cd0288090270c3740b0d1f118e442105440fe0c602cd02880b832ac2703ae0fd5384c4e009a935920283c30da52ff242069316504aa446c5fe82106f83f50f7b1efc594152508840b8e123808db80f083680c3814c026015821f07c816703cc0dc8318028a1a6422102e21c85a216483680c3809820427ff152030e026015821cd2ff1efc9081a4c8190b4c000106c2721a8ae9940e0fde3ca8e1c16b03cc0dc83180b701563300fde3ca83cc0dc82dc05580fe32d08130f303720c6015602882c4165201b3848e0232a8c401bec3c205306f83f50f200da014c1076cb43870dc215483cc0dc83180288158806ccb416b03720c6015602886a20b4c8731efc04f32d03cc055812b44587b90f303720c600a203f83720c602cd02880f90b349aa0bdc0fe0dc8318028814e4bfc4e00b103c31ec0594492c80a09a8000106c2723c480041a4ecb421c88181ef85a2164854813783c20da030e026012b4220db832a8c4520387b40c4c26a3db1197341687240b8f6b36e0cf5204ccc54388eb736e0c4121c87be15204de0da00980b4d1f9002859209c8f6a3c8607f4388f203ad8db8168859215204de026286d40b8f7a3ad8db820247bd167426a341442c00004de09a400e3c80db832a8c4018f44e40c4c09d05608721ef83c20da030e02602d33c4119700144e309b4c9c41e88ae (by decide +kernel)⟩
def s444_56 : St := ((0x1041801061801061041860801840041820000041000000c11061000010411860800c10411000000410400,
    0x1041801061001061841060001840041020000041000000c11061800010411860800410c11820000410400,
    0x1061801061001861841060001860041820000041000000411041000010411860800c10c11000000410400),
    0x1000000000000000000000000000000000000000000000000000000010010000000000001000000010000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x444_56 : PLift (ExclK d444 s444_56) := ⟨runQ_sound d444_right p444_right q444 t444 exk0 474
  0x144ca8e22b85a216483c20d452ff204007220885520dc8318028807220885520dc8318028835b3b04af222e05520cb835b3af0aed22cc54d5d588720da00c209d575621c836807b975621c830e026075c182175621c809833a0f1236e430f40bc3c3438d08915253598350594492d1883270fd91084151066481815203c20c3814c02609d220603680530e05164c3680c380980791188492d359066481815203c20c3814c02609d220603680530e05164c3680c380980791188492d3593ded75b478975605c4fd93af03c7054419920605480f0830e053009827488180da014c07911884d64f7b4788873341575147c41e446310e7423503336f4d0910841513db0c4202e0cab384cf3640b887215200b832a9756493c8770dc81e446220cf3decc4238490e336e0059493cdbd21dc54d0dc80a20cb8e135d30004384d188832902e36e05480c380983c84c9c3f640591520368026005940b887215203680c3809808f8cde222102e15200c2252c88840ba534026174746211e220645494d643c332a805440cc54d0f1cc4221cceb83db042105440043f54db80164db815203680c380980150dbd15343c70c4e0c532acf6c10841510164db815203c20da00980164db815203c20da009801003c2053009801003c205300981c6c0400530098a2b908932ad24b4d651f10c4ca2c0f0814c28b03c20530a2c0da030e053009833650894789359427924b4620f2101508720f0814c01508770f1c15101503c205300540f0814c42791884d6524b3c486123dee0c032aceb83f54e04001005440cc87710843c70c4c1513db00b832ac1e44620e1334145a34bfc7bf01b502e1ef854813783c20c3907ab2f8a8e22b87be15204de0f083680c380982028cb142490382a609120dc831814ea8a93848e0236e0a8e1ef85a2164854814e04de109814c02609180574a8e22b87be1688592150842c0164dc215483720288261384c1b72734ae822b854813783c203a924b0380004492c873384ccab82ecf203c4054813783c20da107a0e48dbd3424caf327c3c70dc8151028853a41d8a8e20607be152053813784260c4c14c0260918a290fd43da8f203c40db832bcc9f10843c70c4c14c026080a0470d0432bcc9f18e05a216484e30c4c09810b00043ded197 (by decide +kernel)⟩
def s444_57 : St := ((0x1041801061801061001860801840021820000041000020c11061000830411860800c10411000000410400,
    0x1041801061001061841060001840041020000000800000c31061800010c31860800410c11820000410400,
    0x1061801061001860841060001820841820000041000000411041000010411860800c30c11000000c30400),
    0x1000000000000000000000000000020000000000000000000000000000010000000000001000000010000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x444_57 : PLift (ExclK d444 s444_57) := ⟨runQ_sound d444_right p444_right q444 t444 exk0 562
  0x22ccb421f059c0f303720c600a2022ccb421f059c0f303720c600a23cc51eb37085520f303720c600a23270f6c0380dbd25d88b321dc54d0db431302740e036f48b321dc54d0db4313027490903a898c32d0a9822e07c816b03720c600a206c863921cd24b465c05e4c207c802cc82216b03720c600a201c88220dc831802884fa47acdc20f303720c600a2420087c0c600a213e83c34bfc5a31524f6c310acb9439cf2536f4c4521dc54d0db43130276ade40ccf753708a9816b05520dc8eb824600041a4c8a63adcdb831043c20da030e022ccaa327cc4521dc63d0db519741e864e40ccf753708a9822e03720c600a2b7d0dbd32bcaed24343c70db4313465c6aa41f453a03a830e4929196422102e1ef9300385cdbd18f436d0274c4220281510000eb6310454241e06fd4388f203ad8db820605a215204de0da030e1bf50e23dd4dc220885ac0c60c4241e087310b0a9a461ceb736e087220603680260a9a461ceb736e0ae822b88180260a9a461ceb736e08180da00980b2935921cc3c35d080594630dbd21dc5a715343720c4c0a217e4e134bc07bf1f7897b2460151a27d0ec3dd4e0c370882216b03181bf50e236e087220605a216483680c386fd4388db821c881816885920da030e82d9191370887c16b03720c605f9384ceb8327054910b07005cf4e1736f4ca03118aed25d881d153431304e83c20da030e02600453af0c4625d881d153404536f497615343130b01188384cc9c22bc0130f3031802880132a387be16883c20da030e02600c2004ca8e1ef85a20f083680c3809807cd2ff152535901148af25ec0130f0830e02600c2004c3c20c38098004c3c20c380980ccc0130f0830e0260f2c20e00130f0830e026173818342c505c419e0f085224224f6c3ae08af20650e32a3c5a3462036947892ff15253592424e1306c804522b83680c38098030804522b83680c3809807cd2ff152535901148ae0da030e02600c201148ae0da030e02601f34bfc5494d64e0425ec19e20745a715343c7242404522b83680c3809807cd2ff030804522b83680c3809882891e207cd2ff152535925ec19e20745a715343c70308cd4067881d169c3c70a4c3683cb0ccf0a4c36807b860d0b141710a4c368182037902602c03270db940bcf6c3ae08af0f0d0e342245a346220a247892ff2ba45494d64909384cc4218e55f81a8804a492c08ba25502e36e07be16885480c380981a88cab038289036e05480da0098492d19721cc0041a4c7434bc074843903c72bb4a9322cc87720746a04bc04e0054441d5cb90332a4c8b3169c54d0c4d07a8274151439cebc385c54d10a880a19393034bcd18c439d0333af0e1736f4a9322cc31314e8f12 (by decide +kernel)⟩
def s444_58 : St := ((0x1041801061801041041040001840041000000041000000411061800010411860800410410820000410400,
    0x61801061001861841040001860041020000041000000411041000010411040800410411020000410400,
    0x1041001060801841041860801840041820000041000000411041000010411840800410411000000410400),
    0x1000000000000000000040000000000000000000000000000000000010010000000000000000000010000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x444_58 : PLift (ExclK d444 s444_58) := ⟨runQ_sound d444_right p444_right q444 t444 exk0 469
  0x1b74680cb4349130840e0d0e32d03cc0dc8318055918842a0d0e0f3031805580a242a0d0e0f3031805580a2063cfde2bc88b80c6015602897ab3438cb413a43cc0dc831805580a284b97ab3410caa0f083680c3814c0260d0b5eacd0432a83680c3814c02617ab32a88720da030e0260081465d24b0f0d3595eaccaa21c83680c38098342d7ab32a88720da030e0260856465c3c34d651e21380819168c0e5063cfd436e0d0432a863805300983d6418f3f503c20da030e0530098188418f3f5036805300ef492c6394d657a64788f7b21ccae824207b00b1067b40b8fd43de8db83410caa2a38908202826a0c407bf4bfc1e44620e1329a0d0e0f3031805580a229a0d0e0f3031805580a229a0d0e32d04e90f303720c6015602880e516cce0334106380530f593558e0332a83680c3809821313593dec8733a30caa438cae824208ae1ec02c4278481909a83101efd2ff14b12f440cccb40f303720c628e03f50db821c83cc0dc831809a414c02602430b107b020209e60274c4827983680b0c09827983680b0c09884a535909a8f7b1f0c9e632a86380b0c098138080a24208ae001212437088b80f30851b7e45390da00982130a630f083680c3809803bd24b438d35921cc2c4278481909a87c3950ccaf22cc3c70db49e1206030e09a4a630f0830e09a4a630f0830e09a4261847c0810c3826937250e336e4cab465d24b4d645a32798caa24208ae18e00980e0c3680c3826902603830da030e09a409803bd24b4d648731d488190b104e02ba503314b103332bc3c70db4313a36cdb832a863809a409884687bf20288ae14b0fd936f4caf0f1c36d0c4c151027452c36f47c310843c70c4d6ca20607be10703c2a35924b168c14c1d48818164c3c21d488180f083680986ae30f097a1438ccab465d24ba3448730b1054914b08ae21c84e90f303720c60098845490818e038321cc2c4278481984407bf09a8ae94bc0a8f001059a1ec067b40b8fd43de8db83410caa2a3890820280e5063cfd418e0269053018f3f5063816742690530446492d359063cfd40c38269053009803bd24b188418f0c382690530098a3311973f780ef492c6394d64873ba8cdbd32bc36d0c4c5492ba090822b87b00b103101efd2ff384d1f1 (by decide +kernel)⟩
def s444_59 : St := ((0x1041801061801061041860801840061820000041000020c11061800830411860800c10410820000410400,
    0x61801061001861841060001860041020000041800000c31061800010c31860800410c11820000410400,
    0x1061801060801861841860801860841820000041000000411041000010411860800c30c11000000c30400),
    0x1000000000000000000000000000000000000000000000000000000000010000000000000000000010000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x444_59 : PLift (ExclK d444 s444_59) := ⟨runQ_sound d444_right p444_right q444 t444 (exk1 x444_58.down exk0) 615
  0x2ce64c2109240e0e1c37083720c600a2b385308424903837083720c600a2b37109240e0dc20dc8318028acd740e0d0e0f30318055af4d3f7887c13a43cc0dc831809cc1560288004206570b3f783cc05585940396aed4220fd436e0d0418e014c0260d333410c410f08269053062134ccd04310430e09a414c02600ef492c6394d640b81910fd40f083680c3814c02606215efcfd40da014c03bd24b18e5359465ccab21ccd2e3ae0ae824207b00b10f7b0cb8c9ca3bc3cc0c6015602891e2079214242344e40f1c26e001080834a4a8f492cfd90544c9c4622cd22a4c8b820883cc0dc831802885490c407bf4bfce131a4cd244c210383870cb40dc83180740e1c32d01d03870cb484f4273150c2cd5a4d7ba43b2138a3a9f30347c00425c86fc16502c438107c81524af22a608193708cb40f303720c60156a394fde37083720c60156063cfde0c6027305580a205382c41ec0ae822b8d1a2108705011436d0c4c15102740450db4313053009804ac04536e0caa18e014c026047801143680c3814c02606264d646391efd24b09a880a22b804522cc36d0c4c1510276ae8164c3c20c3814c02608470c3814c02608470c3814c0261afd438d24b4d6413a0f083680c3814c02617b54d64873152438321c885104e83c20da030e0530098189935921cc7bf215881909a8ae910742c425ec8421c14d150db43130274860216c1800c397b0060030e060030e84cd0e3492cdb94d6414c026085620601800c3814c0260081492d35909a8d101380d050da480d168cd1f0b1041d2424a8f384d2ff47c519700246933d50d0932bc3c70db41513db085b47d51e53dbce12381c4260f1c36d0544c9c3c84f4f3e10f2a3438cb40c6015602886a2b334f7f3c94f153b00d0e32d03720c60156028891812d10ec3e10f1a3870d0e329042ca2691eb38703cc0c600a2149d25447a8cb40f303720c600a2001490c3db0f1a465c9dc493d1f5479508d3dfcf253c54dbd32bc3c70c4c82e493ce1720b924f385ef4844828c70de57290b3426e25f4aed20651e2465cf6c3c84dbd22cc36d0c4c09d160524b4d64cab438c9dc4248dc20c6210b32bc1da2964f1b0c600a22964f1b0c600a2206a624422102e3c44db82a3890822b880a09a83101efd2ff438ce133db0eb810846930028f6f3b00c4a1a880053b00c4a24601510028f743c6842c84183c74c0d2f3439d033385c6aa0c4e8c20b017970f1c69310750e74234e1736f431384068bd428c0455e4800438106fc16502c4311897619080a2211c4211a4c80d15250333af0a9322cc3130b000040dd029d94f84e40f1c269347d2ff5e3610140ccebc0c4c26e347d2ff31087bf2a3890822b880a14e82c4211c5491084693384c99b2ba08ae1ec0581492cd06370837202886a24d64f4a3dd4ebc31189183cc4f750f3036d3c841510b00f753b04e1c312c7000c600a210b11883270cf600292f8383000e18f409d3c94f1536f4caf0c4d1973dbd07a (by decide +kernel)⟩
def s444_60 : St := ((0x1041801061801061041860801840061820000041000020c11061800830411860800c10411820000410400,
    0x1061801061001861841060001860041020000041800000c31061800010c31860800410c11820000410400,
    0x1061801061801861841860801860841820000041000000411041000010411860800c30c11000000c30400),
    0x1000000000000000000000000000000000000000000000000000000000010000000000000000000010000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x444_60 : PLift (ExclK d444 s444_60) := ⟨runQ_sound d444_right p444_right q444 t444 (exk1 x444_57.down (exk1 x444_56.down (exk1 x444_59.down exk0))) 557
  0x901787c815483720c600a24d8930841e00b320885ac0dc8318028805e4c207c812bc05e4c207c8829d1913c6e8b883f20f74d89788036cca783c8004478918825c86fc4bc0f2132acfde3438f7b20887c80dc831805580a283b4700340421604e83680c3809807cc97b148804a36f4877169c09d187004a21c85a20128872168835b3ae102f3c4918818e49093271359492c41d3f6415107cc97b036c151036c368053177e18700db0da014c1488f450b2836805306080b2814c026079d3ae0db940bd1e218e535932bcf12384d1885dd124b3f549091c141f325edc7408587073adcdb816880981c1cdb821c85a20260f404788f6c4d646390544d010128ebc21dc1510d6ceb71688368053037e1488ae00d6ceb7168836833f11f1384c63905353593dec61c0128872168837e148804a21c85a20128872168835b3ae102f18e414d4d64f12462124b3f54cf73108afe3c849091074d054bfc8af438d08915243c301c8af22a608221f205520dc83180288594000041b000041b01792ff1efc0ea492c0e0b320db832a8c401bec54813783c20da014c026013a0f083680c3814c026041d0b2854813783680c3814c02602ca15204de0da030e05300980b28818168814c0b285480da030e053009801792ff25ec2ca15203680c3814c026005e4bfc9092108e131efcf210f0c70504e83c20da030e053009804e83c20da030e05300980574a8e22b85a204e88ae0da030e053009801792ff25ec13a0da030e053009801792ff242576a38103c33c847bf10753591028d0932bca931f0c4e30c4c15102749183cecdb834106fb16885481378368026042c83a0f2a3708cb420885ac0dc8318a2ccfde3708d0e16b0318838cf2a37080a207cc97b0178d041ef85a23cecd0418e05a20da2539341063810ac1ee42251f14d6576501788181ef85a210accf24d64fd51a8a0de053470504706380c380980df811c18e030e026011c18e030e02601ee42251f1053535901787be0530cf24d646a210749094bfccab15249d73708cb42a607c816b05520dc80a207cd2ff20f48af25ec0042424ced13803c3438d24b21ccd4c4c2103816b03720c60f12017930837087c816b05520dc80a2327119712a8f843ca8e1c3708372028853a00246930024cf6ab64c4b40e0f1b3870ca50dc8318001453d13900c217f908d40cc5a70c4c5494d644211a4cf83826042602893624be11fa468109240e0f6a3c84151a22d09240e0e1c37083720c600a2a21903838703cc0dc8318055a8860c3902e3de8e123808caa18e05920530098824d1f11a4cf21341400a33f8ca41a8800a33f8ca410b000a33f8c9f31289180000c9f41e88081ec02d3 (by decide +kernel)⟩
def s444_61 : St := ((0x61801041001861841040001860041000000041800000411041000010411840800410411000000410400,
    0x1041801060801041041860801840841820000041000000411041000010411040000410411000000410400,
    0x1041001061001041041040001040061020000041000000411061800010411860800410410820000410400),
    0x40000000000040000000000000000000000000000040000010010000000000001000000010000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x444_61 : PLift (ExclK d444 s444_61) := ⟨runQ_sound d444_right p444_right q444 t444 exk0 461
  0x51d22b887215204de0f080b3169c36d0c4c09d01c836d0c4c09d0074112010038d01b4caa1ef806d32a87be0f08153009c7be14c524b435134a21bd35938112ff465cf7b0da50380c600a200744be04480400038caf1f0c00e32a87be0f081530038caa03a88790038caaa4210202424873492d0d44d2876b438d2f0465cf7b384c3690c600a2009d0d31ef830e054c0271ef830e3db44be009c7be21e40271ef8531465c909492ce130c3d2ff435134a86852f08670112586c7020f08098054c7020f0809803a88791c083c202617f11c0814c0260874341441d3f5490921cd24b435134a465cf7b0dc92f0381086f4d6476b1258c7509d414c3db44be09d414c27ac01d03a811209d414c1ff0d053dec8730da4099465ce130c3d2ff492cfd524484264d650e340bcdb9168c5492ba618d3410caa2a388ae05300b31474a8415248ae16883c20da030e0261f2624348b318f45a71390318028a188351c39722b83680e5c8ae0da00954d28daa3dec5490c600a20e5c8ae0da0098025534a0e5c8ae0c380954d28e1336e5303081c5a210703c20530207168841c0f0814ca40cc2f10703c205300954bfce044d28daa0c604be16883c20da030e02617ec0f0836802600954bfd34a5fb03c20da00985fb036802600954bfd34a384cdb9138102f5f9d2f02a3c87330f800e40a4cb4154837207e0e1312f80400038caa0f080ea0038caa0f085ae004c0270038caa1c30fd540806390f0d0d421cd24b038087c03a800e32a83680629020860c5ae02cc01304480270484d09054470c3f550203dec63915243c30da50d421cd24b4d29197384c5a33708318028802743743720288027437437202881f80f083680c3809807e03680c3809807e03680c3809827ac0ea07e03680c3802743508730265197492d34a07e03c20da030e02601f80da030e02601f80c3809803a9197492d34a1650e1336e4702028a8fe044800e43740a23da000e0c600a200383130288117465d24b18e534a3deccab0dc80bd1c083c20da00981c083c20da009821a9197492e8f91c08368026086a465c8af2bc887c1c083680260027435086a465d24b4d2830f384cdb9168d02f0e209082a012f01efd07a85e5089 (by decide +kernel)⟩
def s444_62 : St := ((0x61801041001861841840801860041820000041800020c11041000830411840800410411000000410400,
    0x1041801060801041041860801840841820000041000000431061800010c31840000410c11800000410400,
    0x1061801061001041841040001060061020000041000000411061800010411860800c30410820000c30400),
    0x40000000000000000000000000000000000000000040000000010000000000001000000010000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x444_62 : PLift (ExclK d444 s444_62) := ⟨runQ_sound d444_right p444_right q444 t444 (exk1 x444_61.down exk0) 485
  0x106c000106ceb8001490c0014c450014c4524245a30014c450014c4524240003ad80003ad841d00292f838304af0484dc2343815602881213708d0e1f2015602892f0438d0894d4c00a4be0e0c12bd08918d534a43521923f78dc2343887c1f20318408006d40e0fde343887c1f2031836a83c3168c5492a3c9191ef854813783c20da030e026013a0f083680c3814c026041d22b8072153436d0c4c09d01c854d0db4313027490902cc36d0c4c09d02cc36d0c4c09d242401d0164112010000e420ccb422e07c8004c00e420ccb43ddca0e24207be1bec14c30e415328387be1bec14c03a8a0e1ef86fb0530c2041e8873492d0d4242534a0038caa1ef8d514d2841d600097240812f018e43c3324c7c342251973dece130da4dc20c600a2220d0d322b86fb0c3814c220d0d322b830e053041d01b50791ef830e054c06d1ef86fb0c3814c02552ff435134a01b47be1bec30e05300983df134a242419e25c47be053015301b47be0c3814c02552ff435134a067907905300983df134a242441d3ddd2f05fd8e0412bd0890f0d02f21bd0dd4d641534d4d0e30074112010038d01b4cb41f2088343512ff465cf7b0da50380c600a236a8549168ca8f3c849191ef854813783c20da030e02606123de85481378eb822b80b3169c36d0c4c09d338cd09169c3c70db415131080720db4313027419934243c70c4c1510274c4200740400510f7a34107be0f0814c01b4f8434387c81098d4c4bfcdaa465c36940e0318028801d01640400510f7a0510f7a34107be0f0814c09483b00510f7a32a86354d28ce331089091efd0d44081197384c3690c600a2abc8eb734107be0f0814c2234eb732a83c20c3830b32a809802552ff4d2804032a83c20c380980c2ccaa026030b32a8098b3d41ee17f89d712f804032a80985fecfd5384c8af1efc3c30c3d089492d34a4bc004034103c20c3814c0260d424d2a5484bc0c4221f9359438c06d1ef830e01b47be0c39359196108918d534a43505a9016409d27ac0bd01b4caa1ef85fe0ec04c332a8d4c4bfc2cf4d289091efd0890c3c099384c0271f0c09d196108918d534a4350ce33108369465d02f36e45a31524a8f0024f211a4c40a3424caf2a4ca831f0c4e30c4c1510274918b3c0fd921dc63d1534313054409d32701df3c80eb621c830e0260f6c (by decide +kernel)⟩
def s444_63 : St := ((0x61801061801861841860801860061820000041800020c11041000830411840800c10411000000410400,
    0x1041801060801041041860801840841820000041800000c31061800010c31860800410c11820000410400,
    0x1061801061001861841040001860861020000041000000411061800010411860800c30c10820000c30400),
    0x40000000010000000000001000000010000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x444_63 : PLift (ExclK d444 s444_63) := ⟨runQ_sound d444_right p444_right q444 t444 (exk1 x444_62.down exk0) 559
  0x9cd2ba08ae15204de0f0891922b87be15204de0f083680c38098144c8ae16883c218e90d341e405912bc0954bfa1b54bc1353438ce1340b8db842245480f08368053009804e83c20da030e053009886c0fd40da2cfa32a85480f083680530f7232d05ac0dc8f7232d05ac0dc918836a9038028a90d32a8548062800e32d05520dc800e32d05520dc918807e000e32a800e32aa1ab0038caa012924b05352f04d28176465c5a3384d80547890d44080318028a91c0da014c0260004012924b03808974bbc14c0260d51152030e0530098225d2f04d2924b465d0e3009d0d440bcdb92194db836a0caa152014c026135918c12ff3c841df3db0c9a836436831081711d5c54d224840a08469170da29122680072004c51d01642a2223448700110d441e8f12384cae918e45a30f0c36940809093708318028888840bc8af1524cab34241513db0eb81a4c41d1efca8f21cc0001a4441c2460000106c6a200251f185d10ada3d0db836a216f41e89181a88caa4658fd43c80eb62a388721ef854813783680c3809810b015d39b81df3dc0c9c0f0c1512a4ca8322cc8771f0c5a7153442a01c8caf2bb48b3153436d0c4c09d022ccaf21dc3c70db4313027408b32bc8770f1c36d0c4c09d022ccaa3268c4521dc62b9e80caf0c4c09d13fc7cf9e80d424d250792770db84224c9c0c4c09d31083c31524ae947c44211a4c90905608ae21dc7c3138c3c70db43130274a80001490c1a885a32c9887215204de0da0f120544000310042c246d24b25f49cd0f1c000106c6a23270aed22cc54d05c4d3d2bb48b30f1c0db1c0019e10748b3169c3c7b3ac7c30f1c36d09ac06d312c7c83d8c4b985a8700121c06d1ef83c25f8934a435041d47891884bfd07a36a90380c600a285943c70db409d016518c22cc36d027616039b84af1f7851d359518742c87be34e11e24bfcae922bc70001148ae0c390b21ef830e34e11e24bfc41d5f612f0438cc9c0f0ce134d4d7d34351089169107a36e4972856cc931f0d0893708318241534e46307c309ac487009c7c30dc80271f0c3c785592f04d28f6312e40271f0c3c785449a001c801306c8e6e1af02a2009c7c35f24ae93c48e043270c4218e45a30f0c3694d291e246212ff435107a36a83180288e69241534e46303130c90905461c31324151870c4c6304bfd34a5f112f0384d0e3009d0d41efcdb9219535940bc4211a4c08b32ac5491ba4000106ccab1a88f6c21cc2ac3118a9321dc7c3153436d0c4c09d246015185310ad851cdb836a0f5e41e89181a891873104a8e21c87be15204de0da030e026042c0560000106c6a222cc8771f0c4e310a8a800a8854d0db51f118485481378f7b3ae0cf6 (by decide +kernel)⟩
def s444_64 : St := ((0x61801061001861841860001860061820000040800020411020800830411820800c10410820000410400,
    0x61801060800821841860800820841820000041800000c31061800010c31860800410411000000410400,
    0x1041800020801061800860801860861820000041000000411061800010411860800430c10820000c30400),
    0x1000000000000000000000000000000000000010000800000010000000000000000000010000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x444_64 : PLift (ExclK d444 s444_64) := ⟨runQ_sound d444_right p444_right q444 t444 exk0 390
  0x2061fb18e0000106c6a229fc80a4928f7a09a69583de8539137c41b09a4a310c38fd43410caa21c82c302629533f508720f0830e0b0c14c02621f60da02c309a45941bf000e3708cb40dc827302890203e2d03832d037209cc0a236a804525c694e24242690531846a52503332bc26e89e0caf0db426e02748dd32a830e0b0c269026010d4bfc8a14bc0e134d4c0cc32a83680b0c26902600cc0c382c302608a14d280cc0c382c302608a14d28e134bc010d03303680c382c309a40980cf40cc0da030e0b0c098610583c24c80cc0c382c3026089c1cd10c1033030e0b0c342384cd0532ac09940bcfd53dec639422426a492c0cc0c382c3026033d033030e0b0c09887b108909a924b38113594bfd0d436e425741ea94437080a2408014d25c54d624246fc879c6a229fc80a47c61e23410caa18e014c5e70fd418e0269053018f3f6431309b81510274266111925443750380c600a2877400e32a82c309a50b70038caa09a4446492c2c44bc0e130c600a23e2c30e0b0c269026293f3e2c30e09a4098111924b0b112f040bcd563810db960dd2ff41e934a60c90892ba293a2a00873a4d412b1064f8b0aed0d318e02c3422453a40e031802884190aed0d332a86380b0cb8a318400e32a86387e0002c0bdc013075400e32aa9304350f7b18e44e00f0c3694bc01300038caa0b0d0b77e0002c0bdc01307548dd0038caa1c30fd54350f7b18e44e00f0c3690b112f01650e134d2907a408053a0c600a2248c2bb434c6380b0c098209084c0b0c00e0b0c09860a1089435182338112ff4d641174d28cab40bcdb9492c26a29fc80a16410e347c49081a4cf218760000106c6a24928caa310014c33d80f93410cf432a8c4029fc809164c3680c382c309a409810b09be137c3680c3826902605a33c40f861bb812b0000f10310524b33d81510f0c80e2a104e409b8c9c (by decide +kernel)⟩
def s444_65 : St := ((0x61801041001861841040001840041000000041000000411061000010411860800410410820000410400,
    0x61801060801861841060801840041820000041000000411041000010411040000410411000000410400,
    0x1041001060801041041060801040041820000041000000411061000010411860800410410820000410400),
    0x1040000000000000000000000000000000000000400000000010010000000000000000000010000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x444_65 : PLift (ExclK d444 s444_65) := ⟨runQ_sound d444_right p444_right q444 t444 exk0 572
  0x8a090333c94dbd32be28240b8f2036e0caa0db4cac8a0902e3c80db832a863811e228240b8f2036e0caa0c3809863492ff133411736e0caa0c38098171cc48045cdb832a830e0260473045cdb832a830e026089c045cdb832a830e639811736e0caa0c3a985381014d3f5409940bc2c4435011732a830e0b0c09811cc11732a830e026089c7c7011732a830e1c30fd536e409940bc2c44350e133decf2141e82cf42252ff4d286391efd19709a880a2a388ae111a9803424caf0f1c36d0c4c15102743ce16883680c383ce16883680c383ce16883680c3a27d0f385a20da030e16a40900f385a20c38d8321fa1970f3830e0a3902f3f54f21168d08918e4369465c7bf4d652ff109830b36e0caa07f47be14c51974bfc30b36e0caa16a411736e0caa0b3d0890da51974bc134a438c00e3c94dbd32bc5a70c2cdc232d01fd1ef8531465d2ff194ccaa168830e194ccaa168830e16a411732a85a20c3811732a83c20c398d740bd07a0da51974bc01fd1ef8531465d2ff384d34a19610894350b300da059405300980038f2036e0caa0260d7e422439c001030b36e0caa02601fd1ef82cf465d2ff0c2cdb832a80980b3d1974bc10e932a83c20c3809843a4caa0f0830e02602cf465d2f007f47be0b3d1974bfce044d2908943500ef21cc2c415269803424caf0f1c36d0c4c15102769803424caf0f1c36d0c4c15102748923424caf865c1a32a387be0c3809863487be0530081465d2ff2248d0432aa2734bfc4e03f55359109a9803410caa0f083680c3814c02629803410caa0f083680c3814c0260081465d2f013492ff13341a32a3830e0260081465d2ff1efd34a438c1a32a387be0c3809816b81a32a607c80c600a2068ca8e1ef830e02604d2068ca8e0c3809802051971efd34a4bfc1a32a387be0c38098068ca8e1ef830e02604cd1ef8081465d2f04d281a32a387be0c3809813481a32a3830e0260081465c7bf4d292ff384c3c341e8658422626e13810d4168e9803424caf0f1c36d0c4c15102769803424caf0f1c36d0c4c15102750e335f90890e729803424caf0f1c36d0c4c15102769803410caa0f083680c3814c02629803410caa0f083680c3814c0260081465d2ff068ca8e0c3809863492ff1efd8cd381135963229803410caa0f083680c3814c02629803410caa0f083680c3814c0260081465d2f0194ccaa0c38098194ccaa0c3809802051974bc0e1313492ff13341a32a3830e0260081465c1a32a3830e0260081465ce044bfc7bf3c8534a42250d403bc8730b1026a2064ae921d1353343842621d13533438426194cf2532bd8c385f862b194cf2032aa264a600d0432a83c20da014c897d34a138026a09707bf2ba487320645a362f82c4384d0d437083180289020 (by decide +kernel)⟩
def s444_66 : St := ((0x61801060801861841820801860061820000041800020c11061000830411860800c10410820000410400,
    0x61801060801861841860801840841820000041800000c31061800010c30860800410c10820000410400,
    0x21801060801861841060801860861820000041000000411061800010411860800c30c10820000c30400),
    0x800000000000000000000000000000000000010000000000000000000010000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x444_66 : PLift (ExclK d444 s444_66) := ⟨runQ_sound d444_right p444_right q444 t444 exk0 524
  0x290dc4208e0c00290dc4208e0c002908200290823708e04002908200290823708e040029082383000016482c300005920b0c41d1524000164841b896864900005920b0c00016482c31074f7b138081989540001648000164841d14e87bf09a88af0f0c00a383135900293524be10e33414a8f00290dc4208e0c000059213782c30000538137800a4d492f8383000a4208e0c62bc00016484de192439c0000592000059213810893dec819462134a43502c409a8d0500293524be0e0c0014f15311400a4208e0c00151e53c5443700151e500151e53c48e1332ad7ce0000cf4168c5494d29188435000016485380b0c00016482c30f38fd421c85a216485480f083680c3814c026167f2ba0872152254d3f505480f0814c16502c420647bf00005921378649068c8ae1ef83c20da030e0260f9012f88a60d0a250492a24b00112f047890e34224e133108db821c85a216483c20da030e05300981380f7b206400a4d492f8420800a4d492f8455cdc20f303720c60156028915737083cc0dc831805580a2bf008b80f303720c6015602892f04d29089384c0054794c4562a839c3e40caf0f1c36d0c4c15102762466295125890439700113594bfce0416504e047d51e52bb48b30db4313054409d31090892064f7b35e58a5137c30e2ba090822b887218e009813341e910dc82988f18a0001124b41e8f12384ccab21c85390f083680c3814c02608512ba03680c3809816512ff1efc6490e718a52ba0872137c3680c380983e411257e8e97100112f04788e0431084df0f083680c3814c0260594068c7bf4224f7b206534a46210d40b1026a3414a8f6c1cfde3708d0e2bc8a980dc80a24081b0240e0fde3438af22a603720288daa0000538137826924600053c54c4510b069334f6237a5b134e436107e1e7503336f508934147c315241510f1c63d4630caf2bb4a932a0c8b33db203e20a427088dd89ba59d89662440044bfd02f384cdb94d250d341e479d36e108934151e132a8c453db0f122a3c8ae0f0830e25c07be1be853913782690530098202a23230950d838208a688b50334224dbd384c7bf311836d02748b001dc01388a0c436230d7429b6223428d88709c04b900111e23db080a1650cfa35bc00421cd1e53f5507e36a826e0fb221e886588222ac39c12e4397001135947890893db0db933d85941524aed20652ff40bc2c861f45a33c48c421efd0d8382080b384c6390da409910846972424a9310785980b2080e2a001510f1c00524306a246308b30c4cc9c (by decide +kernel)⟩
def s444_67 : St := ((0x61801061801861841860801860061820000041800020c11061800830411860800c10410820000410400,
    0x61801060801861841860801860841820000041800000c31061800010c31860800410c11820000410400,
    0x1061801060801861841860801860861820000041000000411061800010411860800c30c10820000c30400),
    0x10000000000000000000010000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x444_67 : PLift (ExclK d444 s444_67) := ⟨runQ_sound d444_right p444_right q444 t444 (exk1 x444_64.down (exk1 x444_66.down (exk1 x444_65.down exk0))) 459
  0x298f4360e080038f810485353438d08936f4e1347d51e53c94d0932bc8b30f1c36d0c4c151027573322cc3c70db512a4d3907ebaa2287466c7ac63ae98a0010e0416502c8b4605a34bc11e646205492bb58e11ef880a40ccdbd4224fd932bc3c70db4313054409d3620fd93c94d0932bc009a5ecd090f1c151a5d8f2a32d0372351ed130db6d0e00b0419004c64e134826907f58b958a9e9f00111973c84cab09a87bf41e863914e83c30da480a2a388ae11180952a601fd1efd8b409a88192ba4f7b4bfd34a40e03180288daa1ce4a8047c524b1a4c909149d24f47d51e53dfcf2532bc3c70db415133d8ecd466d1f54794d090f1c36d0c4c1510274c42001490c1a5842c001490c1a8891b00151e53114f123dbcc9f0024eb80470638107030e61e080661cc0d151b42bb61b84373b848ab0010f6c1650a7f356e214001124b3f545922ba4e1332acdb836c902013803691a4841d434d07961a457251b4d6fa58841c21cc4e00da4fd43dbcc413270db8422453a461cf113adc6445c18cca883c04f88290791e4c3423d1620535a80041a4841d4d252f047891877a7d1f1438ce13422453a0da4caa3c844e020245943f50d043dec30f18e03c30b0c26905300980efcf8609c185f4784f1118e0f6c0f0cebc20384e409b827a13903c709b82703adc2696168dc235800db03303c20da02c3026010d03303680c382c3026185561400cc0da030e0b0d783033030e0b0cc9d32600cc0c382c30768e13310826a3ae0f12422463902651e28800e044d652ff4374d654d289721c0295d076905d4d4d0e3384c6380b0c09810746031294a6d18e0098043582d0b0e200381080b384d3594bfcca24d28f1214e89081084693095d07a36e502f35810380c60daa3db080a612c000106d24b1a891883270a7f356cebc09b8ae93de415133d80f933d4c4129fc809164c30e0b0c269026042c0014a832034c9b168c009465c8aea4ae1d340ba1ce41e86a110b0caf2a102c809b809d47d51e53f64f7f3c40c9f0c4c000106c3c10532926b42508840b8db836a2d044d250d341e842c33e8f704798a840c4c2c80274c9c3ae00053c40eb6327c5a3246033d20245930b0d24a4658c9f15247b0 (by decide +kernel)⟩
def s444_68 : St := ((0x1061801061801861841860801860061820000041800020c11061800830411860800c10411820000410400,
    0x1061801061801861841860801860841820000041800000c31061800010c31860800410c11820000410400,
    0x1061801061801861841860801860861820000041000000411061800010411860800c30c11820000c30400),
    0x10000000000000000000010000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x444_68 : PLift (ExclK d444 s444_68) := ⟨runQ_sound d444_right p444_right q444 t444 (exk1 x444_54.down (exk1 x444_55.down (exk1 x444_60.down (exk1 x444_63.down (exk1 x444_67.down exk0))))) 620
  0x2400033d000033d0c9c3da8289169c54d14f436d0c4c09d0000cf40a245a7153453d0db4313027519732aca8f001453d1390918607815d004c17106c98193280c4233e8f6c18e43c30264ebc2a4c8b321dc7c3169c54d14f43133d282fc08f800514f44e421cc7b022b86393daceb733d4c9b3104a803c48151b3fc5480da030e2ba0a8e21c88081ef87ae02621c93f50f7a2ba08b31eb814c04e841c0f083680c3814c0261a992ba0a8e22b87be1eb83c20da030e02600e08710ae822b83c20da035686fd349434d07945d41210a2454834404e04d652ff40b8db842245a30da030e0530098a4848ae0f0830e02603560c380981fb45480da070240e00a204845480da014c02607020f0836802601210da014c0260027435134a86e9814603d08504843680530098045d34a3f54cab2ba4549381102f602907a225d0e336e52f018c12ff168c7bf2a3cf21492d1971a4da992ba0a8e22b87be1eb83c20da030e02606fc001453d139091821cc0ea492919620291f134140001eb84df00007ae137c00014f51f13de4cf610b000920642d30024009002859c0b3000a16702cc33daca5439cdbd32bc877207480d1f0c7b8169c54d0db42d70276868439cfd936f4d0920387b416740a21380f6f3c86863439cf7536f480e1ed059d028adef439cebc36f4877169c54d0db43130b5c09d1efcc9c00292f83dbcf2441e891800241494d753034bcd24f47e91903dbc1d03dfcf25385c80e139036dab14dbd1ed059d0db409d0740e1309a919b3c6af9843b0f2a3830dc2204c7b916743720b340a24620f6f32ad2fb439cf1636f480e1ed04e40db42c809b809d32716ed43b1038383059d0288973439ce1731184e4206aac043b103838303720c602cd02881494bfc80a09a8f6c3ae00053c40eb6327d07a25c491814e8a800038f2a32d00054bcd07d3e0ccf62054f1b32948221f205ac00152f341f421606290e71f0d35915244211a4cf8306287c81a705ac47e91903da8f2105460341ef86381070368053000e3ca8cb420887c816b018a3e107c80dca02f3c8469347c4d050028e0c310442c0028cfe327c53a0000c9f202800031287b00b4c0054bcd07d00152f341f44de0b4d1f93e0c00a16482723da8f2137ec90821c88181ef8692168859215204de10703c20da014c0038f203ad8caa312890820247bd1a4859d109837209a8d050015190420cf6f002859713a0c422460000137826910b08153dacf113adccf5326c26980a826949291f03f50d0433d0ca43da919714e8a8037080a2408284032bc4260f3036d05592f847951a03dbc41932bc80e1ed13034be124f47e91a03dbc00041e0e031654f2a32d07b90dc81b732bc2c83c6080a24206933da91971654ebc1ed04e4327000a3dbcf24246053a2a0006d1f2055201b4f2a32d07c8154837206dccaf153417606dccaf207436d809454947c45a31a4cc9f465c06d1f0c54d3db000a33f8ca41ec000041e0e03327c80a0b4d0380c600a236a93b3 (by decide +kernel)⟩
def s444_69 : St := ((0x1061801061801861841860801860861820000041800020c11061800830411860800c10411820000410400,
    0x1061801061801861841860801860861820000041800000c31061800010c31860800410c11820000410400,
    0x1061801061801861841860801860861820000041800000411061800010411860800c30c11820000c30400),
    0x10000000000000000000010000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x444_69 : PLift (ExclK d444 s444_69) := ⟨runQ_sound d444_right p444_right q444 t444 (exk1 x444_49.down (exk1 x444_51.down (exk1 x444_52.down (exk1 x444_53.down (exk1 x444_68.down exk0))))) 573
  0x900260024d8930843b109238703cc0dcae8f4be535338344260f30372055800a4d492f8384d0d4000101e36a4821b21d2ef407ce0336a46380b0c269053000a383081943528090b0c26905312fe422101e20850e32a0000a4348db2204c6a200290d236c881324600a91ef854813780b320885ac0dc87d912090dd40a451840a43cc0dc802714748ae21c83c214603c20da05e510841515b5007220883725b3c15d004c24d1f296c50531ffd3c8534a38106390f0c8b35b0118805c4eb821cc5a32a3cfd54bc0ae940810d41a4c7bf1524daa02a50881ef85481378e0f434ce0310703680530daa04fce1c1f2035142505ac0f3015604fce131efc6934ecd2ff00290d236c86a200290dc383091800290d236c853a0000db21ec00004078da920282d3002519734140003f4cdb231282720000fd336c8272462000a0b3000a0b311880000fd336c8c4a00282cc15240003f4cdb2151d1882a0059400290dc3831fdf380cc41164c4df1780e123808db21ee42cd4ecc8212a00ef0380cc4121c87be02a4e123808db21f202d20b313b32020549002859213a027247c400524307ae1684f2133e8f6c00290dc38300a9422101e3f508721ef85a21648548137836811f4e034374cb416b055236a85420b4dfda380c4df4374cb40dc82cd1280539137c3680b0c269384c54720280001ef47ae16745473db000a16484e809c8f125a3800013782724bc1188341442c002428916b05520dc9f621fc84e91ee4a89150c3720028a881ee0549165101f380c80a306cf753b0459d0dc82894374ec12bc8a981ee05ac0dc800a2a207b816505491c0163e329487c16b05429ebcf1136a4c9b2a016393820dae2ba0a8e21dc7ae084494b169c54d14f43c7306cebc29fc81316743721ec028916b05520dcae763adce0336a46382a01f5d434cc417d60c3410146df40702fc0a7442816604e40f1c6da00b0013061442816604e409490d447886390f0c3694bc080a1ec053a29fc6d52a3d1884080f6c3c48daa266cae9327134a24248af1a4c151107400a165c4e847c400a32908083c8400a16705423deccf6002859c150800a165c4e800004e8106ccab33d96252ba0a8e24208ae21c88081ef87ae18e00e047ac8770dc9ae93dace0336a490818e0a80310828916b05520dcade0380cda932a8c4022b86380530a803f5400013a0cf4327c42c0000c4024606930d586cb4374f2a32d07c87d4d0dd3ca8cb47d38d0932d03720a245520dc82891548372009c4140da014c0a104140559f49031c112105015642140e004fce12045d34a1b54daa492cfd521ccf7b3c84d0532ac3692a3df3f38110204350909107428932d0af22a2091215484210dc8cf61efc693168d1f1465c00920642d341e83180288d50 (by decide +kernel)⟩
def s444_70 : St := ((0x1061801061001861841060001860841020000000800000431021800830c20820800410c11820000410400,
    0x1021801061800820841860801820861820000041000000431041000010c11860800c30411000000c20400,
    0x1041801021801061000820801840021820000041800020c11061800820411860800430411820000430400),
    0x1000000000000000000040000000000800000400000000000000020000000000000000010000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x444_70 : PLift (ExclK d444 s444_70) := ⟨runQ_sound d444_right p444_right q444 t444 exk0 593
  0x5863dfcf25311426e1618f7f3c94c4509b8000106c3cc438d35c4230d508abd1fa3e10f2a22f48b7204c7b916742cd19751f547948bd22dc59d13902c809ba2b44bd0d5418f416c203826e22fc0c764b0dae13901d5365ed3118f42c805448b519748bd8abc7b90b348af1380daa4d28f7b09a8f211650d59408124b32ad0d407191f547947b4139108902881c647d51e51ed04e407191f547947b413922aa3c94e17054468a47d51e518f415107191f547944e4a68d303027416c492c80a1ec026a04851f547944e409b815102752f004851f5479480e18f44e409b8151027534a32ad0e336e436900005ec106c36d479502836c8f12135d1f017b441c0f0830d09a414c02622a540b901e3de8f1017b44df0c342c34eccfa909cd1fa22f48b7204c59d0b36e0817b43c20da030d09a414c0260d921ebc5ed137c30d135ed2c380c2c3053030f09a80a2595cd4f137c41c09a437847c534a36a84d747c05ed10703c20c34269053009826d12fe36e05ed10703c20da030d0b0c26905300987b805ed164c41c0f0830d09a414c36487af17b44df0c344d7bac90883f50db80c3c26a02651f140bd0e3bab51f5479480e13904210f1c26e05444281ed04e410843c70544a7747d51e510843c70db415144bc80e10843c705441d529dd1f547944210f1c1510c1ad27434cfea36e0dad17b53b30f1c2c8054416c492c4e02028f7b0da47b009a8099100080e139026e07191f01ebc5ed137c30d02601d529dd1f547944210f1c1510c180221976d2200112f047888be17b441c0f0830d0b0c14c026016c492c4e02028f7b09a83690e844281ed04e410843c70544fb3385c15110004e405b124b202826a090c7b90b342201650cb600883c202600220f0809887c41d500883c202600220b0c098065102f4224f7b09a924b4d640220f08098649d35947885f23eb88090b0c0980c3c0220f0809842f124b00883c202619220088269026019440bc4e042250bc492d35917c86a83eb88090b0c0986474809a67a1f12cc0eb403941d505b08092d250893dec7b018e42c409a8099492d35940bc30f47c43510b4c5944bfc36922bd3b30e207bf20cc4df0f0830d0b0c2694080fa40da030d0b0c269053009836a90e38a6d08840784df0f0830d0530098abdd1f017b459310703680c3409843504a0385c4e40db42c80d803d347d51e5108436d00005920c350e332ad0200ed480a028aafc422101e137c3c20532296137c41c0b0d0d40de026a0f104d747c05ed10703c20c34269053002219751f0137c41c0f083680530fa9b8213490f0836805311e209a88be17c99091ebc30f435036064105f2090d3b21ebc2c38a442c3435030f363534a32ad0200e207bf20280a214d8809164e9993fe4f7a137c8730b103783e903680c342c309a414c02610e363e91f5479436d054535936a8d503c84693 (by decide +kernel)⟩
def s444_71 : St := ((0x1061801061001861841060001860041020000041000000431061800830c21860800410c11000000410400,
    0x1041801061801061841860801860041820000041000000431041000010c11860800c30411000000c20400,
    0x1041801061001061041860001840041820000041000020c11061800820411860800430411820000430400),
    0x1000000000000000000040000000000000000400000000000000000000000001000000010000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x444_71 : PLift (ExclK d444 s444_71) := ⟨runQ_sound d444_right p444_right q444 t444 exk0 514
  0xf611f54794f7f3c94f15311481d169c54d8c9c3c7054524f47d51e53f64f7f3c40982207454d10843c7054503f47d51e531144210f1c15105122c84d3907ea6f0f811ff11f565c802265b40044bc08be17b91e2438ce1340ccdbd42248771f0c4210f1c09d8b485f205d838d281041c0f0814c23248c23ad06301f0c54d05463220d3026618c07be1520db0435107a107414d4d2863922bcdaa4bfd1f10c3d03802888c9230802202880220f0809865a0266008814c0260f688c74d88008814c0260bd043511f13f546394bc0e1c41e8cab4d281944bfd02f22bc5f223248c222e83c28c608ba0f099633812313384c14d4d6630e4d288af0c3cdb9492cf213dec5a30da42072bb4a9321dc81d169c4210f1c1511380693000030da6dce12380863817b45a216483c20da009802686380f08368026030f1076e1236e0ae821c85ed16885920f083680532d402ba0872206063816885920f08368053030f21805a7345405936f463d15343c7027595e27d48c28b341ad19083cc8c2419404487a206b46380f080c218201ad18e03c206b46380f081ee8bc005412581ad18e066221ccfd532acae90f0d089492cdb91525359438cf7b0c3c0993c8414d22bd1f1384c5a30da53030e985a70f1c36d4bc10336564054169c3c70db415131084e01074a8f2a04db820607ae1a485ed168859210703c20530378000030d40800000c34f1200152f3baf0dc223085ac15483cc05580a20e98a9816b03cc22bc3693c688101a4c05e2a04db817b45a216485480f0814c281041c0f0836805300980c3e2fa23081ad19084260f3015616cc6420f301563810766438c8af47c4a8136e05ed168859215203c205303782180a93169d95423087a222bc3690e849822a4c81d15344210f1c1512180a9300122f50530378492c5a300883c202600220f0809800883c202622f000883c2026019440bcae9422524b4d640220f0809800883c20260cd9422535947880220f0809800883c202609ff8bc00220f08098065102f2ba4819422524b653caf221f00220f08098065102f27fe2f00088a93028819440bcae92065089492d35947c45f2637000440bc30f64605940da48af438cf211a4d2ff1efc05e1f0c54d4d753034bccf1a1a8a2eb47d51e53c94f10311481d1a5c3c741e8efa47d51e53114a9320747c31a5c4e30f1c15136a93b30e4908d41f4f7f385ccaf0f1c15114e89ff4edd1f5479508d41f4fd93dfcf253c40c451a5c3c7054480a (by decide +kernel)⟩
def s444_72 : St := ((0x1061801061001861841060001860841020000041000000431061800830c21860800410c11820000410400,
    0x1061801061801861841860801860061820000041000000431041000010c11860800c30411000000c20400,
    0x1041801061801061041860801840041820000041800020c11061800820411860800430411820000430400),
    0x1000000000000000000040000000000000000400000000000000000000000000000000010000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x444_72 : PLift (ExclK d444 s444_72) := ⟨runQ_sound d444_right p444_right q444 t444 (exk1 x444_71.down exk0) 584
  0x1a291f54794caf18f4151089508d3c94dbd32bc68a47d51e532bc63d05443d347d51e532bc4210db43d347d51e532bc4210db4329385ccaf44d0dbd32bc3c70db513436f4caf0f1c36d119198b661a336360c004168c4e009a8a9320745bd09b853a3108dbd0db41513f1ccab17b88c28c108af4d6524b18e53b3422469302650e33ee11fa32d08c222dc42606a11f54794f253820dae32bc8c222dc36d05443d347d51e532bc4210db43d347d51e532bc4210db5fa847d51e53820caf054633106a12f932d08c222dc37206a0cb423088b71098464660498758bd97c0010c42168d07e0db415106a0cab2a3c81917b88c20f4ccb4109837222bc26a09707bf47c4e0418e502036a869302899774090f2532bc37843501354c0d35d4d34f2532bc3c70275089354000536b4d541a8800a22dd0d741f50283c48009000030d000030d0014c4500288b713222e61ef863815204de0f08368053030f168d0e347c5359028837600288b7000030d00288b713222e618e03c20da030f168d1f102883764350daa000030d1ec22e647d51e518f45a70f1ef892a4c69718f45a70f1c36d0544fc21f0c63d169c3c70db41513f087c3169c4210f1c1513f087c3169c4210f1c1512310e130da469315250e30d800000c341a82308fc243b07c81a7015606b46420f3015643508af1074fbd207463d0db41510e483c705441a8230ad3b190842605582664d288af168c5493810cab40800000c34005138cdaa1ec00a2955d08840788181ef8692168859215204de10722e12a4c81d1a5cdaa0de0f2100290d74090f1a1a88005408cdad14e80054078dad0f1c80a0e48caf2a4c7c31a5c4e30f1c1518b70f2536b8c4505442842a4c7c3138c2842a4c7c3138ca7c2a4c54d108415129f0a9315344210544a7c2a4c54d10841513634cab4d2924b4080daa1a4c5a33fd11fa36cca9823088b715481a84be4e0d32d0a9823088b713209f523089fa32d0a9820887c815488af0c3d1f1168ed364be4e0d23088b720887c81a7055265145f20d5830f47c5940009d349434c7be0f0814c0b512ef0f0814c09487e80b512ef0f0814c7f183c205302d4053193b0b5014cbd48fd521cd1e24bc134a232524b2a3c7bf43510201a4c8c2ac04f2a20887c815488af17c81760c3c4c827d48c20a6010327e88221548f13171c11236987c81548da61f205522644da61f203c91fa0dab0d8041412583d31a7066221ccfd53810cab2ba4a8f0f0d02015250d4492cf7b3c84daa4d292f005348af0c3d1f1338cc42168c41d2310e131fc8fcc2a4c69718f45a70f1ce1313800a20da4fb847e8cb422f48b710987b064d8caf207454d05446a20e48e0836b8caf0f1c15114ea5523834a9822dc8221f205ac1098f127d110243f64f253c40dae32bca8e1a5c3c7202907a35402d3 (by decide +kernel)⟩
def s444_73 : St := ((0x1061801060801861841860801860841020000041800000431061800830c21860800410c11000000410400,
    0x1041801061801061841860801860861820000041000000431041800010c11860800c30410820000c20400,
    0x61801061001861041860001860061820000041800020c11061800820411860800430411820000430400),
    0x40000000000000000400000000000000000000000001000000010000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x444_73 : PLift (ExclK d444 s444_73) := ⟨runQ_sound d444_right p444_right q444 t444 exk0 617
  0x4aa137c3680c34098422102e3848e0236e0da81aa80000c346aa000030d000030d45705a216485480f08368053009827e85a216485480da00980c3c41d4d646aa20647bf41e0db040b8098435199a665400a164842622bd1873c49349434d07936e0db20530098408000a1670542421c252137d079407ce0329fc8bd22dc8091a705ed16744268d78642420c8b716b0552002859c20285421efd087435000a22dc8081aa90e335400000d9c30e000030d000030d8d64054a72d1394630f2140b8e123809607b5292ef41e4db836c90204350cab22f85ed16885920da014c0262d45168859205300980c3c3c31efc41d00288b700288b70028e0c0028e0c22bc5a3107400a22dc00a383000a38308af107400a383000a38308af00010d200010d20c3e354bb04fd436e0872107014c0262d4510703c205300980c3d60743507bf0da634f40ccdbd21dc7c30f1c1513db0693168c54928387be18e05a216483680530a0e1ef863816885920da014c0c3c207208869c16b03cc0558207208869c16b03cc05588af3f587c819081563f587c8190815622be5663adcdb81a485ed0f0814c8d28eb736e014c0c3e9c621947073c58dbd0274fd11c1cdb821c86380f080980b1408621c85ed02601ee015008621c85ed0260a09021887217b460d3c4809940bccab0f0d0893ae118806b463817b43c202602c518701ad18e05ed0f0809807b97dd01501ad18e05ed026132340bccab2ba43c34224f123ae118822bc10822f43c2026066c462234517a81ad36e087218e03c219b118840bc09922bc30f3db11e24ecd2ff05444e13adc87217b43c205300980dfa9c61384eb721c85ed0f08098185c05409d44e13adc87217b40980b144e121c85ed0260a09138487217b460d3c4809940bceb8462108932ac3c3492d2ff05353b306b463817b43c205300980dfa9c606b463817b43c20260617015027506b463817b409866411884224cab0f0d24b4bfc14d4ecc8af04208bd0f0814c026037ea71810822f43c20260617015027504208bd026066c462108932ac3c3492d2ff05353b317aa5613adc87218e00988d1437ea71a5613adc87218e0617015027506b4eb721c863819b11884224cab0f0d24b4bfc14d02653b340bc8af0c3cfd14788fd50510f7b0da4cf7310887e3af11f10b1518c3c845a3152441d438ee17422102e168859215204de10703c20530378000030d202800a22dc6a200288b736a80000d9c30e408135900292f822dc00a22dcfcc1a4ce13000030d103d0790f0836802686380f083680c3cdaa4d280a2000107836a4378000030d20280000d9c30e4d846a206287c81a704821f202528d013534be508322dc82215482848ced2ef420c8b720885521d5c6c6031cc894630f2136a8cab20885521098464a70454810703c205306d5322441c0f0814c95711f13af0667462081936a85ee22f934a0288369168c7bf1a4d0d44080d5000005ec13783c70028e0c22dd3b340a0db214e8a8f (by decide +kernel)⟩
def s444_74 : St := ((0x1061801060801861841860801860841020000041800000431061800830c21860800410c11820000410400,
    0x1061801061801861841860801860861820000041000000431041800010c11860800c30410820000c20400,
    0x61801061801861041860801860061820000041800020c11061800820411860800430411820000430400),
    0x40000000000000000400000000000000000000000000000000010000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x444_74 : PLift (ExclK d444 s444_74) := ⟨runQ_sound d444_right p444_right q444 t444 (exk1 x444_73.down exk0) 493
  0x53c54ebc31140053c54ebc3114a800014f153af0c4500005920c34000164830d4ecc7b00014f153af00053c54c420014f153af0c450014f153af0c450028e0c0028e0c22bd3594ecc005479518c31140053c54c450014f15311400016482c300005920b0c30f15240053c54c4500004de00004de0c3c5a335e40054794f1500151e500151e53f64f1232ad34a0b1026a00005920c347b04620eb843503690014f153af0c453540ae91a4c00a22dc00a22dc00a22dc00a22dc00a22de9e45de4dbf66e0a9866cc2731ec0ebc47c4f7b17b909238708c70f3037205588ba0f3037222bc6394d652ff36e4693438c00a38308b7408232c0ac69df66e0a981f223721380ebc47c4f7b17b8d5940a464205592f9437508338348c71a7042636a80053c54ebc31140053c54ebc0014f153108000106c30d000041b0c353b30da40053c54ebc3114d501ec000a22dc000106c30da7690383870dc22a243cc0dca36d40e0e1c3708a8922bd35918e50e30014f153af0c45152400a381c8b7168c00a38308b740829d5437508338348b716745430b34daa0ed409814da3684d4d2f938348b70b3440f41e43c20da030d66b80220ad84df09a42d44be44260f30156031c49149283c209a414c199d34a6c451e23c84cab46302d90f0826905302d90f0826905306674d2918812442d90f082690530db50b643c209a414c17440900b643c209a4c4d22fc4140b643c209a43c91bcc2b10b64269031ccab3dec53a0f0d07a38105940b110d418e414d4bc041d4d291f1492cb853108eb80704f120da48be17dd9a40f740c70b5118c3c84cab18e52ef380c2c309a414c0c3cfd540807b00264daa3566f8e4bbd01f17b453910703c20da030d09a414c0260db929fcdba19093534be48b716742cd2a3d08700881e92f545ef130d1394630f21384cdb84224cab22f85ed14e44df0f083680c342c309a414c026102f10a07af14e44df10703c20c3414c667d088137c3680c34098a740539137c3c20da030d0b0c0988d8c41c0da030d0530098bb18a7f1ebc4df107030d05322a003942c31668f180f744c34e4518c3de83133c84cab36e014c00889b436e03c2053256b3c8518c0b64eb822f85ee42242c429fc7b00a387bf18e40994bfd0e340bc26a40782200da030d02612f93834a8922dc59d150c2cd36a93b3000030d36c85a31a4c80a00242d3 (by decide +kernel)⟩
def s444_75 : St := ((0x1061801061801861841060801860821820000041000000431061800830c21860800410c11820000410400,
    0x1061801061801861841860801860061820000001800000431061000010c11860800c30411820000c20400,
    0x1061801061801860841860801840841820000041800020c11061800820411860800430411820000430400),
    0x400000000000000000000000000000000410000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x444_75 : PLift (ExclK d444 s444_75) := ⟨runQ_sound d444_right p444_right q444 t444 exk0 506
  0xca53b7466cf253c54e1732bc69706a0caf23088b7109809d4bd11e546810dd4230d500014f153af0c4500288b70eace171a5cc9c41f53b323612f43c6ce0d231c426408118800290d741f50283c906a2a844f16493d18c3af0a9321dc81d1f0c697169c54d0dbd19b47d51e518f45a70f1c0000c340000c34cf63ae06a532ac00a22dc0054bccfc737088c215480a206b46420f308af466c00a22dceb80da4cab00288b7085800a22dc3ab493ce1721dc697169cc9c4d64549462042100288b700288b732706fc00288b700288b7a832cc33f5077033d85ee40e0dc2231c87c1a7064215481ad19083cc22bce13168c329385ccaf1a5c8602a4c5a7286081d18f454d0f1c8380512d6836f4caf18f454d02743a18f0885b384808b32a887218e00c2022ccaa21c8638160524b152535922c05ea022ccaa21c8638030808b32a887218e0581492c5494d6502f026430f33d91f122bd0e33c84a8f168c3693ded1975d8124f385c8771a5c5a70ead24f385c8771a5c5a734a524f385caed2a4c54d8ef40048ee0a9321dd1e2438c5a33ae1188327042101787c30f1c00a22dc05e1f0c3c7465ccab1bf19e013812ff00151e53e0cf241a880053c54ebc311507a0014ec0327cdaa4ecc0053c54ebc311453a1b1809d385cc452a4c81d1a5c54d00288b7a81d1f5479519b3c94f153114a9320745a715350d4408000a22dc00a22dc0000c350894351b1b493d08d3af0e1721dc81d169c00a22deb06493cebc36b88771a5c5a715350d44080c9c462000540a0f833c906a20014ec0327c53ab58d2f4493ca9321dc7c3169c4e30dbd1f5479519b3aec63d169c3c7031c36f47d51e523088b7169c3c78ecc108374ca9820888af0c3d34a466cf214080f1a32aef574be4a98231c7c81a705ac8eb8ebc2bb4a9323088b721dc697169c3c7121d76f493cebc2a4c8771a5c5a70f1c8013760ebc2074dd83b0482223608be168c5f70420dd32a6082222bc30f3c49020435054932711881084fe036b8a9320743c73f80e0836b8ca52a6082215491881bf00a20000cf400288b71904487234cdae2a4c5a70f1c8d336b8a93169c3c747890d41524c9c234cdae2a4c5a715343c747c442100151e53e0cf241bf037800151e53e0cf241a8800a327c53a41e8d500014f153af0c450014ec0327c00a1670542438d08c354080a001453d139102800005920c3400514f44e4465c6a540a0db232ac8081ec02d3 (by decide +kernel)⟩
def s444_76 : St := ((0x1061800061801861800860801860821820000041800000431061800830c21860800410c11820000410400,
    0x1061801061801861841860801860861820000000800000431020800010c11860800c30411820000c20400,
    0x1061801061801820841860800820861820000041800020c11061800820411860800430411820000430400),
    0x800000000000000000000000000400000000000000000000000000000000410000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x444_76 : PLift (ExclK d444 s444_76) := ⟨runQ_sound d444_right p444_right q444 t444 exk0 551
  0x5354c7ae06c887718f42d740787ae0014d53a7cc59314e43c20da030d0b0c0981ec026a4ecc26b2428a841a5c63d139036da7b934e4bd0a932a0c87720747ae0b4d07a36a8005138c26d1a8800509b400509b400509b50e34080b0d001426d14e430d001426d14e430d36b501e4ecc5360ad80908e541851c5802200108be17b919b284d1884788f1218e436902652f43820dae355080e1a5c3c709bad54b53c0908e403791c5802200108be17b919b67591884788f1218e43690264dbd20386974d753034bcd0e7423501e36b53b30b104e010859d1001426d1efc6fc001426d2064a800014dad3550cd48e2cfdb02404fa0de4716008800422f85ee466ca1346211e23c486390da40994d7534d435ce1736f4dad21dc5a70f1c2d7bb2cfdb02404fa31e8716008800422f85ee466ca1346211e23c486390da40994d38dae3550877169c3c70b5c0000c350e34080ae910846930014a8321dc7b01524c423738ca0199c8c222dc63d0db4cab4d3918c36b8d541a5c3240eacca02518f1618f436d32ad3b746306970f1c00a22dd020384d0e30014dad35506a202b880e09b80ae203826e00005ec106c3cc438d35c4230d5002b880e09b80ae203826e02b880e09b84a5673237732948af13903c702b826ea7a40900ed426b06148ce17dc1081b7c0ae09a6377327118822bc30f478907a36a863902883694bc080a3c487b04d28d5007680ae203826e12940ae203826e02b880e09b8eff13903c709ba38602b880e09b99c2090c67122f638117d237c8ddcca031083c702b880a462026a22bd2ff0b1135940bc53a36e53b33c487b020cc539137c3c20c342c309a5020438ce1310846930014dad35508190014dad35505492a0000514f44e4001453d139000013a041b0f310e34d7108c35400054d340054d345390c34a8030bd0243820dae13903c7021887300007ae137c30d438cd50021887795c108d40cce1736f44e40f1c08621cc7b04d646930218877021887700288b7438d020000030d37100000c340000c34815001534d4bd108937087f7001534d4bd10203540c9c1efcf122ba4005354c35102188771b18e172a4ca831534d501efd3b34bfd9bd16500a2021887217b437802188770c9008621dcdc4081c5a70f1c7cf44f8a931f0c3c7021887331085493c48ae9384d0e340bc5a441e826b44f8aed2a4ca831f0c54d0f1c08621cd07a36a84211a4c8190b4c00a22dd0d741f5028061436d02752ef4090d543280c461eb808621dc63d169c3c74d7508d4078dad1ee13b30b4c0ae17b43680c3426902604b9164c30d0b0c0984bf902e36b53b32028005138c26d1a891f13ae0cfa (by decide +kernel)⟩
def s444_77 : St := ((0x1061801061801861841860801860821820000041800000431061800830c21860800410c11820000410400,
    0x1061801061801861841860801860861820000001800000431061800010c11860800c30411820000c20400,
    0x1061801061801860841860801860861820000041800020c11061800820411860800430411820000430400),
    0x400000000000000000000000000000000010000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x444_77 : PLift (ExclK d444 s444_77) := ⟨runQ_sound d444_right p444_right q444 t444 (exk1 x444_76.down (exk1 x444_75.down exk0)) 504
  0x2400509b50280014dad355054900144e309b4005138c26d3542a020f1d3034bcd24f47d51e5439d08d40a0005138d01e108c7c31ecc69718f43c700147b3138102821cc2d34ecc71147d51e5466cebb22f48b71ed069713920ac20747c31ecc63d169c54d13a04260b7087336a800547950283c48005138c26d1a88cab000030d000030d0028e0722dc81909a800a22dc0000c3400a22dc873152535900151e543ac6a200003670c38272408000a16702cc36a8005138c26d00144e309b53b3b8847b418f44260f1c36d02752f4493d0dd42323a9312c877207480d1f0c7b81a5c54d13a0005138c59442300000d9c30e438c2d33541b16493ce1721dc81d20343c7430524f423503336f480e1ed03c7001480d1ed02d3138135900151e540a0f2132711888e9124f46310d84090f1b3af0dae35502c809b914336f4c460db426e027535d4c0d2f3493d18c439d08d40a13b3071919b47d51e51ed04e40db400017b041b0db400a38308b74ecceb80028e0c22dd02065291f5479519b46410243dfcf253c54ec022f48b7204c7b936a8caba7f52f4493cdae355080e139114336f426e027535d4c0d2f3493d0e742350284ecc0d647d51e5466cebb0f1c36d09b8005354dd8c0000cf463fc0d647c05ed0f0830d09a409803583c20da030d09a409833d90d40b1107a1ec119b0000cf43ae102003591f547943c70db426e0358e1736f480e0f1c2c809b842813903c703591f547943c70db69f83f64e1215a0cf6202826a02647b000288b7408119b812026e4edd1f5479501e3ae10e31c451fa466cf843ca88bd22dc8131ee471147e919b3e10f2a22f48b7204c7b9676c0d647d51e5466cebb22f48b70f1c26e0aed12f20383c70f248bf02403c410500c78e68fd915a0cf63c84e04202863916503c3028836935650201ec107a0b110d436a800547950283c48cab0000cf400288b72cfee1c40b8fd417b44df0da030d09a4098b578db835385ed137c3680c342690260cf64d642c441e13b3b5652f922f48b7204c7b916742cd36a90ee3c5924f3af04e40f1c26e3f94ebc36b8d54312c8bd22dc4e40f1c26e2c202d93c44eb717b43c20c3426902605362004fe53af08bd22dc3c709b81c11ec0f120264d5936a8cf62029020bbf4e0d22f48b716744e40b2026e43b924f40cd0233af080e13903c709b8db90eace134ecc0003f4cdb23c84c9c46204211a4c53a2a000093db0151 (by decide +kernel)⟩
def s444_78 : St := ((0x1061801061801861841860801860861820000041800000431061800830c21860800410c11820000410400,
    0x1061801061801861841860801860861820000041800000431061800010c11860800c30411820000c20400,
    0x1061801061801861841860801860861820000041800020c11061800820411860800430411820000430400),
    0x400000000000000000000000000000000010000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x444_78 : PLift (ExclK d444 s444_78) := ⟨runQ_sound d444_right p444_right q444 t444 (exk1 x444_70.down (exk1 x444_72.down (exk1 x444_74.down (exk1 x444_77.down exk0)))) 441
  0x900240098af880e1ed069718f43c7000030d108c8771a5c63d0f1c2d71efc5a3000030d000030d000030d1a28caa18e05ed0da014c0262f8440b8fd436e03c20da014c026030f47c4f2110743883f64f2531146970f1c151b8351f54794dbd18f454d0f1c36d054409d89a4e1736f454d10843c7054409d108e269385cdbd15344210f1c15102746480b4c69321cc7bf013ccaf0f1c15127c063d13903c70db69b2385cdbd18f44e40f1c09d27c063d13903c70db424310004e471f8cb61bcc4210f1c15105b124b16504e00da52ff1a4c2c420287b009a83883de8f2021c87be1a485a2164841c0f0814c08950883c80db832a8c40139026a0de00000c3400017b04e409a9020000030d09b507a00144e309b4daa4ecc005138c26d1a88005138c0000c34e13001502336b47b3108c7c31ecc69718f43c70b5e2c3108c7c31ecc4210f1c36d0b5c151000030d40806930288376384c54921cc9f01ed063d13903c70db400017b059d128108d385c4e40f1c36d02752ff438c26a00144e309b46a28af880e1ed069718f43c7000030d108c8771a5c63d0f1c2d71efc5a30f1087c1a7059c15482dc3e540000c341a84be4e0d32d08bd22dc59d09a8693202871122f48b71ed069713903c41a5c54d13a02dc21ce2b909cc7b922f48b7204c42636869ad3f78f8410988af3c86eb73f64caf15343c70db47f216743c70db415113804c8a6a087218e0548137814c36843c421f08121ee069c15488af3c8430f168c7e34bfcd9c19202d364c40000c3426d19206fc4d291f136a80a214d8da920387b41a5c3883c807be1a485a21648548137841c0f0814c0b4c37800144e309b46a241e8d5000005ec139036d479502836c80000d9c30e36c80000c34db216502d33c4800914e8a8000147ae0f1c00019185ec14f42d3b80c0984bf90e2422102e3848e0236e0d4e32a8c452a104e40f1c88840ccdbd32bc8771f0c54d000030d1ec053d0b4c00513783c709a50204ecedfe02610d341e501f380cd4f32a8c452a104e40f1ed1d0db534e4bd10243820caf2bb47b8438480d0b4d35c36a8f6c465cd05 (by decide +kernel)⟩
def s444_79 : St := ((0x1061801061801861841860801860861820000000800020831061800830c21820800c10c10820000410400,
    0x61801061800860841860801820861820000041800000c31061800010c31860800c30c01820000c20400,
    0x1061801020801861801860801860821820000041800020c11061800820411860800c30c11820000830400),
    0x800000000000000000000000000000000020000010000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x444_79 : PLift (ExclK d444 s444_79) := ⟨runQ_sound d444_right p444_right q444 t444 exk0 538
  0x14f15327c0053c54c9f0014f15327c0053c54c9f000041b0c34000106c30d4ecc3691a440053c54c9f00151e500151e53f64f1200151e53dbcc9c00003670c340981a4d34a0028e0c4d649180014f15327cd503ae080a1ec23ea4c2119138708c70b36b0b4ef13524be11913870c4b25c4813190859d0b348af438c0054794c9f3c863e54edd24f3f64f7f385cd0920387b414f84e447c400a38308b740808e24318de20d95643a894c41a880d0947c4378245c69317b841d05583c335650294be50dd38348c7204c7b916745430b34daa0028e0c22dc5a30f9cf163af0ca031187b414f84e4b5c90d836b8d543280c4620387b414f84e40b210cb3c58e0d3294c4b231c8131ee459d150c2cd3f94dae32808c222dc59d0b206713dd48c222dc4e40f9cf1b3294c4b231c54313a40ae3db080a1ec0de73c58c4614f84e436e50d43ae10208f811e64630ca0311880e0f9cf163af0ca0311853e13903e73c58ebc3280c4614f84e4b5b51e63280c4614f84e40f9cf163280c4614f84e40f9cf163280c4614f84e40f9cf1b3294c4b231c54313a571025c44e90f302cd22bc0ae3db080a4d64eb8384cdb91ec10cb3c58ebc3834ca5312c8c7204c7b916745430b350204ecc00547950283dec0052035028168c00536b4d543c8400536b4d5447c4cf600288b7435d07d40a08190014f153af00053c54ebc0014f153af00053c54ebc0014f153af0005479518c00151e53c48005479518c3c840000d9c30d026069324600001a4441c0c3463936e400a4be08b736a8d0520287b03dbe3db23890c63788365a8809171a4c5ee10743c30534d5936cd2f94374e0d34388c7204c7b916745430b34ddd36b8d5420387b414f8f6c408000a22dd07d3dbc00a22dd07d3dbc00a22dd0823dbc00a22dcf6f8f593878f463cc053a3c7245c69317b841d0f0c14d4c210ec34388c7167454313a42cd052530825c459d22bd9ef20384e40b20f6c4224e1336e47b00028cfe408000a33f8daa4ecc005479518c4374f6f40a05a32a191f54794f7f3c947b414f84e42a191f54794f7f3c947b414f84e43542a1b47d51e540ccf2536f459d0b2090f47d51e53f64f2534244e4a8593034bcce1713902c805b124b20287b0230883d25c48af4ef08dd47d51e53c942c84d2800a22dd020438eed047e8f843ca88c222dc8131ee459d150c2cd2a191f54794f7f3c947b414f84e4243d1f54794fd93c94d0923088b713919ea4bd0e0816604e405b124b20290204350daa00151e540a0f12001480d40a05a30014dad3550f6c465c00546410d740a0f6f2064cab (by decide +kernel)⟩
def s444_80 : St := ((0x1061801061801861841860801860861820000041000020831061000830c21860800c10c11800000410400,
    0x1061801061801061841860801840061820000041800000c31061800010c31860800c30c01820000c20400,
    0x1061801061001861841060801860841820000041800020c11061800820411860800c30c11820000830400),
    0x1000000000000000000000000000000000000000010000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x444_80 : PLift (ExclK d444 s444_80) := ⟨runQ_sound d444_right p444_right q444 t444 exk0 607
  0x5311400a0b3000a0b308af438c0053c54ebc0014f153424c424d2800a38308b70014f153af00053c54d0931090d40028e0c22dc0053c54ebc0014f153424c42435000a42088b700292f800292f822bce1300003670c380001a4441c0000691107030f0f0c00a420800a4208e0443ac00a420800a4208e0443ad2f022f800531151f10014c453db0005479518c3c8534a00151e500151e54eccf6f32700000d9c30e10b00001a4441c0f0837836e45490028e0c18dc80a168ea5c699e44e067a4493b042c54630cb43c8469317b841d05583c34ef10ec40e0e1c37088c721f08221f205ac15482dc8bfc7c816b03cc0b708af4d6400a4be08b736a847da95da62067a4443b0643f4630cb43c8469317b841d05583c33564db34be50dd38348c721f08221f205ac15482dc408000a22dd0d741f5028198924f3dbc8770b5e2d73820dae23088b7169d2f4437508c3540cab0f611f54794f25311481d169c54d0b5da5d4234e1732bc54d0f611f54794f25311481d15342d76960e1732bc662493c8770b5da5390e93034bcc7c30b5c1ee12d0d090f0c2d267956f23e7c87c1f20d1a4bfc8be25ec3291a4cd05053524b384ccab15253bc054d1f54794f25311454d4d29089168d0e343411fa3ca88c222dc8221f20552693907e3820dae32bc54d0f611f54794f25311481d15342d70f611f54794f25311481d15342d7b6052f938348c222dc8221f22a523c94caf2bb48c222dc8772074ff490d42d20de08c20f60f2a20882dc22bc54947c502036a85a34352a4d47d51e53c94caf20747c3138d089354000536b4d5414e800536b4d542028f7b00151e540a0f6f32711970014ebb3116a483280c4640cd0233af0dbd1f0c5a715342d700288b7b5f13b747d51e53c94e17311487720745a715351973ded0e3a90d2f4463107e3dd48c721f082216b02cc43408c222dd1f54794f7f3c94c4520747c31535197423000a479519042313b30014ebb3115359354000536b4d5414e800536b4d5420289143af0ca0311881d169c54d0b5c9143af0ca0311881d169c54d0b5d3b345851eb4644f75231c87c20887c816b05520b3243041f8e0836b8d5420747c31534fef3af0dae3280c462bb48c222dc877207516147ad1913dd48c721f08221f21a4990acc460b5ea3e312c8c720887c802188770b5cc84a8e47c80b70fef22f8ae936a8f6c3ae009932705493565a44311881d1f0c4e336e45a34351020a8d103336f4c462bb487720745a70218f704798ebc21dc2d7bb550e7385cca020747c30b5cce84234e172450ca020742d7333c914328081d0b5e426272156c699c2d29085a3f0f085ee02646481c01a3a107491825ec8470ccc0909070ae818e43690b4c4211a4cc9c05460b125ec2d210b11e24224e13168ceb831085494ef1a354630ebc169c54d4352d773af0e173280c4620747c3169c54d35413590014dad355080a0014dad355053a3c48cf6 (by decide +kernel)⟩
def s444_81 : St := ((0x1061801061801861841860801860861820000041800020831061800830c21860800c10c11820000410400,
    0x1061801061801861841860801860861820000041800000c31061800010c31860800c30c01820000c20400,
    0x1061801061801861841860801860861820000041800020c11061800820411860800c30c11820000830400),
    0x10000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x444_81 : PLift (ExclK d444 s444_81) := ⟨runQ_sound d444_right p444_right q444 t444 (exk1 x444_79.down (exk1 x444_80.down exk0)) 678
  0x28e0c22dc80d002859c0b313b340a00051ecd028203400a22dc80d41f50284eccf6c0028e0735608b720351f100151e546310dd3dbd02800151e546310283dbc00a16702cc3dbd0284ecca80002859c0b30daa00005ec13903cc47ad0d741f502836c880d0028e0c22dc80d40a00051ecd02820350d43ded19732ac00547950eb00151e543ac00547950eb00003670c340980014f150014f15310800a0b310e322f87b02028a8018dc00a0b300001a4441c0c346394d6400547950eb18dd19700151e543ac63733d800531151f100282cc408000a0b30daa0014c453db000a0b3000a0b300053114f6c4d2800a4370e0c18dd1f43dbd08935408f137d89c825c4973246014d0264cfa3dc13b747990e7423507d3c58e1736f4dad3118a841392453315c67123088b719c48c222dc2c4053409933e8f70479907e3af0dae3118a84139000a0b310e34230d503270ff969b090f23088b7243c8c222dc2c40534099466d1f5479507e3f64f7f36b8d543424caf2a104e43c74a84247135d4c0d2f3493d1f547950280524a840f1c36d4c0d2f3493d1f547950e7423501e25c463941f4dad4ecc00536b4d5433d8f2114e80000c340000d9c0000d9c30f002859c0b310e322f8376002859c0b3000a16702cc1ec135900151e543ac637465c0052a0c80d47c400a16702cc408000a16702cc36a800547950eb18dd1f433d80052a0c80d3db00052a0c80d3c840052a0c80d327000a16702cc002859c0b30f6f3c6919700287b8165cf1a3dbc00a16702cc00287b8165cf6c46210d4000030d47d0c9f422400a16702cc3dbcf244d64d500028e0c22dc00a38308b70028e0c22dc00a38308b700003670c3800a420800a4208e042461188168c2d30014a8347c50d40014a830f611fa466d1903e108c216b02dc20f53bc4d492f8466d19025c464216b03cc0b708af438cf210028e0c22dd0200f611fa466d1903e10f2a231c5ac0b70daa00151e540a00052a0c00a38308b74ecd02846200052a0d14847ad1913dd48c721f05ac0b70f274644e1c25c487c16702dc05588af41f53b345211eb4644f75231c87c16b02dc4080f1200288b7435d07d40a11f133d881915240092a3c00a38308b70014f150014f1531090d40014c453db08f137d8bee905c57268c0a1d5c545db026863d00008081ebc692246059414e84e010743690c3c3c79035a2b68988e7137c6fc19205ee1a882c4053409933e8f704edd1e6439d08d41f50333c58ebc385cdbd3118c9c0028cfe327cdaaa8bc8ec6885a1c685cdf1684a40837b1a0d35a84df1bf06a219205f2900d9f43c25a081ef841d0f0c3690c3cae92a3c97224602c405340993550c464d392f4479918c437507e3dd4f1b3834cff231d02000288b7435d07d40a11f108944b4680d0fd3ae63fe2875715191009a18f400020207af1a48918165053a138041d0da430f0f1e3f98fbcfea239c4df1bf064817b86a20b1014d026519b40cd3b747d51e5439d08d41f4fd93dfce1736f4dad3424cafa8a85d111ce3f467f8df167e63ef37b0d9c35a84df1bf06a219205f23ae59f436d48b51ef841d0f0c3690c3cae92a3c97224602c405340993dfce0836b8d0932bc8c222dd34e4bd124f47d51e5466d190437508c3540f6f3c840092a0026a (by decide +kernel)⟩
def s444_82 : St := ((0x1061801061801861841860801860861820000041800020c31061800830c31860800c10c11820000410400,
    0x1061801061801861841860801860861820000041800000c31061800010c31860800c30c11820000c30400,
    0x1061801061801861841860801860861820000041800020c11061800830411860800c30c11820000c30400),
    0x10000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x444_82 : PLift (ExclK d444 s444_82) := ⟨runQ_sound d444_right p444_right q444 t444 (exk1 x444_69.down (exk1 x444_78.down (exk1 x444_81.down exk0))) 721
  0x9002400531146a61a580000d9c30e00005ec139036d47c535c3540c9f00282cc463101e3dbcc9f00003670c3800017b04e40db51f1327cdb9438c00a0b3108c43ac00017b0593138c00a0b310e336e400531146a61a580051a5863d47950eb4230d50465c00536b4d54327000536b4d543db0ae90014c4518f000a22dc00a22dcc9c41f53b300288b700288b746210200014c4518f080a00292ee46310eb40a0db21ec00000d9c30e63d46a63820dae20747b843850873540f1fa6506a6439d033385cdbd2bb4a932a0c8771ee0f1f36b53593db069600003670c38db200003670c392f0001469618f44b43e10e1c12d0f8438708af438c0000d9c30e00003670c380051a5863d3e7c8c221f07c83e68db3383455222bccab2a3d24b4d710eb00003670c39089354000017b036d20280000d9c30e3c480000d9c30e3db119700290d241e0db21ec0d05168c0051a5863d47950eb001469618f4f213dbc0051a5863d47951903dbd0eb408000531146a61a580000c340000c34d503ae0c9f00288b763c0e0836b8d541ed06a61a584e40b200000c348b5001469618f4f9529c8d0932bc63d16602c81a4c80a1380d5936a80a20da4f1a327d19743acec83280c4620387b41c006a61a5853e3db1020001469618f51e54640f6f4d640000c3400017b036d00288b74080f6a3c411970014d53327000a22dcec83dfc80e1ed07001a9869614f80000c34220000030d0651b0c4388d0433d05390c3d02f466c0000c351884bfc5940da4f2140a0005311463c40786963db228c1a9935d439d08d40a070032713b3384c00a4bb918c43ad02836c80052034f6c168c00a435d07d40a0f6f2064a8009a842c242400900290dc4208e0c202054747d0f6f3c90c9f25e063814e44df0f0826925e063814e44df0f0826947d0c421ec15f30b4826d3de8f203ad8c9f01dc90822b869210703c247887ae168c0001a8059d151cf6f3af0c9f24600053c40eb6327c7ae09a442c01f0e12380881318e059d0f300bd3848e02206063816885920f082d347e400a3da880d3c85ee53848e021ebc638137c3c20b0c26902f4e12380863816885920f082722064d0501f0e1c204c64216743cc01f0e123808809164cb3f01dce170f1c24330583bf25041c1157908d3bac32e01dc3c20ccd1e246210e3384cf6c3c48c9c33e807731043c209a4fd52028a7f3044cff311826e2ba52ff1ec13590b10908108469347d0f8325e0e171ed063d13903c70b2026e3c841510344e1c1a7064210982cd055807c3870813190859d0f3007738703cc0b34923089508d3bac0b801f0593107014c04acfb30b0c14c10004e0492c26a465d0e3384ccab29fc80a24206933c84d0514e800a33f8c9f312854720845ab1a88000327c821168454741e88ae034469c18f44260f1c1514d753034bcd1904248f6f034508d3af0cff1a7064210983cc0558c4202f4e1c208864216b03cc0344e12380863815204de10703510344e123808638152041c11e00d132a8c40152041c57b90e318e519b47c47bf4bfc6933da80bd385c81d18f45a70f1cc9c22cc0d1387069c1908552109823e0344e12380869218e0548137841c2bd106c387064216b05521de80d1423463d0f1d06c384c5a310846932ba4cfa32708733db0eb80000c9f202800a33e4c4a14e814c0b4c00a33f8c9f31286a20028f6f3c9107a2a3c00a16702cc00144e309b4f6c3af09180028cfe329000a3808c41202826910b13b340e0dc20de05df (by decide +kernel)⟩
def s444_83 : St := ((0x1061801061801861841860801860861820000041800020431021800820c20820800430401820000c20400,
    0x1021801061800821841860801860861820000041800020431061800820c21860800430411820000820400,
    0x1061801021801861840820801860861820000041800020031061800820c21860800430411820000c20400),
    0x20020000000000000000000000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x444_83 : PLift (ExclK d444 s444_83) := ⟨runQ_sound d444_right p444_right q444 t444 exk0 736
  0x288b70f30000106c3cc001436c0270f6c36e536143ac00a3dd0f1a35510eb465c0050db009c00288b700288b70f0d02000288b70f310e300288b70f3135932700050db009d43ad1f10028e0c22e0000106c000106d1970f0c0050db009d001436c0274d503c8400a22dc00a22dc3c336a800a22dc3cc4d6400a22dc3cc438cd050028e0c22dc000106d36147d10eb19200050db009d00288b700288b719210e33c8400a22dc3cb408000a22dc3cb36a80050db009c3e0cdae355000502711e640780050db009c40a0c4236b53b3001436c0270f8391b00050db009c3e0d2ff463103336f42c809b800a22dc00a22dc3c3438ce1300288b70f2d0203ae00050db009d40a11f133d814d000041b000041b0da4000106c000106c36900283c10dc415536a93b3000041b000041b0da4bfd46451eb204c000106c000106c36940bd3b3001409c001409c0da400502700050270369001409c919c7b419304e40f581060a9cdae1ed064c02646a29188dae3280c4613901062338ebc1ed04e4026436909a80050271089001409c4d640000d9d0e33540000106c0050270daa001409c00288b70554d500da4005027000502700050270000106c4dc2338ebc1ed009940bc4e009a8369001409c001409c001409c379c0050271a8a1ed064c0db1a8a1ed064c0db009909a902f36e4c4213806a242253b33c48cf60000367001409c33d80050270000106d1e2001409c00288b70554c420da40050271089001409c4d640000d9d0e335400050270000106cf12001409c00288b70554c420da40050270005027036900283c10dc4156001409c001409c1a88cf631090894ecc0050db009d000041b000041b0da5020ac546a6193063c0f582c809b809d4d7534d423501e001409c001409c000041b000041b23ecf2116504e009a8005027134a4078369438c2a735507b4193063c0274005027190e001409c6a1400502700050271a8023ecf251390102492c26a4d28cab22f880a3564005027102f0da4daa3ded19725c4000106c000106c6a2000041b000041b0f0c00a0f043710554daa4ecc000106c000106c369001409c001409c1a88005027101e001409c40786a24eccc42001436c02725753550ca0311836d09b8106000041b9175a7b434c7af191c593137c2691074daa0f490203828dbd31183c70db42c809b8106439d01e001409c001409c23dab10461cdb835387af164c2691074c42138101e1a880050db009c36a93b33c48cf6001436c02700050db009c000041b0db409c000041b0f48d0540800050db009c000041b000041b1a88d05000036740800050db009c36a93b3001409c001409c0da400502700050270000106c2203828dbd0f1c2c809b81060fec7b418f44e40f1c2c809b80994bfc5944ef0005027134a32ac369001409c000041b000041b0e8400502714ef414cdb832a86470f4436709a441d3f548af3c853bc001409c4d2859413806a2000036740800050270daa438cffe09cd1fa204c59d0b34005027000502703690e84000106c00a055436922bd0e34ef0000106c000106c3694d28a8b1ee459d0b342734788ffe47e881316742cd09cc7bf91604e93f78d0e32d07b90b3487329011fa3f78d0e32d081316742d3290125447e8cb4204c7b916742cd33d8f21001409c000041b001409c69d800502710d50a9cdae1ed064c026426a4bc0cab16506a2000041b69c40050270d97001409c001409c43548fb3c947b413902c8026426a32ad34a492d0201650369001409c4d6400502710894350d503ded1972424a80 (by decide +kernel)⟩
def s444_84 : St := ((0x1061801061801861841860801860861820000041800020431021800820c20820800430411820000c20400,
    0x1021801061800821841860801860861820000041800020431061800820c21860800430411820000c20400,
    0x1061801021801861840820801860861820000041800020431061800820c21860800430411820000c20400),
    0x20000000000000000000000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x444_84 : PLift (ExclK d444 s444_84) := ⟨runQ_sound d444_right p444_right q444 t444 (exk1 x444_83.down exk0) 524
  0x6a50e0836b8d540b2026e001436c027101e3e0d07d36b53b3001436c027000a22dc00a22dc64840800001eb84df106c3cc3dec0001eb84df106c3cc438c00a22dc3cc4d64eb8001436c02750eb47c4160000041b0d9c0050db009d3c4119700007ae137c41b0f3000a22dc00a22dc6484231197354000a22dc3cc4d6400a22dc3cc438cd0500288b70f2c0050db009c3c6cebc33d800040b4ebc327c00a22dc3cb001436c0274f1a465cdaa4d2800a22dc3cb00288b70f2c000106c3673c851f933d90200028e0c22dc000106c000106ccf64d84648001436c0270f6c92000050db009d3c69359342431309b919732ec0001eb84df0d9c41d4edd35d4d342c809b800a22dc00a22dc6483f540050db009c327000a22dc00a22dc6483ae000a0f2d020438cdb90534000106c367001436c0274cf6000041b0d9c000106c367001409c32711f1001436c02753593540000106c367000041b0d9c00502711f13de4cf640790e3000041b0d9c63f385cdbd1ed064c139036c0b2026e0274cfc47c10e23de8d0433d0caa32686fb09a463940793b391ec368434cd0433d07af1bec4df106c2c309a42a735507b402746484d70daa000041b0d9cf6c3c84000106c367000041b0d9c00a0555359421cd50001409c41e101e000041b4d7000a22dc156438c6a295e8d4f1ebc6fb164c4df106c269001409c001409c001409c6a3c00502703693108d59408026a1a890d40c60000106c367453430e461cf111ebc6fb164c4df106c269001409c001409c2f7cf161ed064c13903d60c4c10618fce171ed064c139036c0b2009909a8c421a893b336e4000106c3673deccf63ae00050db009c000041b0d9c0050db009c33d935c3540000106c367001436c0270cf640790e3000041b0d9c005027000502706a24d64a8b3c80d0433d0caa31007af1bec593137c41b0b0c2694d70000106c0050270bad0a9cd541ed064c0db009909a919b47c535c1a88daa2a2cf203410cf432a8c401ebc6fb164c4df106c2c309a400502700050270000106c3a1001409c91d880a22bcf21138026a4ef0005027134a466c000106d1881a8901e438cf7b0c4c000106c367000041b0d9c00a0555359421cd50001436c02700050d9c09c000041b0d9c000106c36791c4c9c435026a3565020001436c027101e438c318001436702708f631047af1bec4df106c269001409c001409c001409c23da4123c44e1238087af191c30e0b0c41d31084e009a86a24eccdb9000041b0d9cf7b33d8eb82424a8000245ee (by decide +kernel)⟩
def s444_85 : St := ((0x1061801061801801840840801860861820000041800020431021800820c21800800430410820000c20400,
    0x61801061800801840840801860861820000041800020431021800820c21840800430411820000c20400,
    0x1061801020801801840840801860861820000041800020431021800820c21840800430411820000c20400),
    0x20000000000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x444_85 : PLift (ExclK d444 s444_85) := ⟨runQ_sound d444_right p444_right q444 t444 exk0 11
  0x524300052430369001490c001490c0f48099 (by decide +kernel)⟩
def s444_86 : St := ((0x1061801061001001800840801820861820000040800020431021800820c21840800430411800000c00400,
    0x1061801061001001800840801820861820000040800020431021800020c21840800430411800000c20400,
    0x1061801061001001800840801820861820000040800020411021800820c21840800430411800000c20400),
    0x400)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x444_86 : PLift (ExclK d444 s444_86) := ⟨runQ_sound d444_right p444_right q444 t444 exk0 2
  0x1436c (by decide +kernel)⟩
end MixSeven
namespace MixSeven
open AddSeven
def a444_0 : ℕ := 0xf1e3f870e1c078f1fc3870e03c78fe1c3870e1c380f1e3c7f0e1c078f1e3f870e03c78f1fc38701e3c78f
def a444_1 : ℕ := 0xf1e3f870e1c078f1fc3870e03c78fe1c3870e1c38071e3c7f0e1c078f1e3f870e03c78f1fc38701e3c78e
def a444_2 : ℕ := 0xf1e3f870e1c078f1fc3870e03c78fe1c3870e1c38030e3c7f0e1c038f1e3f870e03c78f1dc38701e3c70c
def a444_3 : ℕ := 0xf1e3f870e1c078f1fc3870e03c78fe1c3870e1c38010e1c7f0e1c038f1e3b870e01c78f1dc38701e38708
def a444_4 : ℕ := 0x71e3d870e1c078f1fc3870e03c78ee1c386061c38010e1c7f0e1c038f1e3b870e01c78f1dc38601e38708
def a444_5 : ℕ := 0x71e3c870e1c038f1fc3870c03c70ee1c386060c38010e1c7f0e1c038f1e3b870e01c78f1dc38401e38708
def a444_6 : ℕ := 0x70e3c870e1c038f1cc3870c03c70ee1c384020c38010e1c7f0e1c038f1e3b870e01c78f1dc30401e38708
def a444_7 : ℕ := 0x30e3c830e1c038f1cc3870c03c70ce1c304020c38010e1c7b0e1c038f1e3b870c01c78f1dc30401e38708
def a444_8 : ℕ := 0x30e3c830e1c038f1cc3870c03c70ce1c304020c3801061c7b0e1c01871e3b870c01c78e19c30401e38608
def a444_9 : ℕ := 0x10e3c83061c038f1cc3870c03c708e18304020c3801061c7b0e1801871e39870c01c78e19c30401e38608
def a444_10 : ℕ := 0x10e3c83061c038f1cc3870c03c708e18304020c3801060c7b0e1800871e31870c01c30e19c30401e38408
def a444_11 : ℕ := 0x10e3c83061c038f1cc3870c03c708e18304020c3801020c7b0e1800870c31870c00c30e11c30401e30408
def a444_12 : ℕ := 0x10e3c83061c03861c43870803c708e1830402043801020c7b0e1800870c31870c00c30e11c20401e30408
def a444_13 : ℕ := 0x10e3c81061c01861c43860803c608e1830402043801020c7b061800870c31870800c30e11c20401e30408
def a444_14 : ℕ := 0x1063c81061c01861841860803c608e1820402043801020c79061800870c31860800c30e11c20401e30408
def a444_15 : ℕ := 0x1063c81061c01861841860803c608e1820402043800020c31061800870c31860800c30e11c20400c30400
def a444_16 : ℕ := 0x1063c81061c01861841860803c608e1820402043800020c31061800830c31860800c30c11c20400c30400
def a444_17 : ℕ := 0x1063c010618018618418608018608e1820402041800020c31061800830c31860800c30c11c20000c30400
def a444_18 : ℕ := 0x1061801061801861841860801860861820000041800020c31061800830c31860800c30c11820000c30400
def a444_19 : ℕ := 0x1061801061801861841860801860861820000041800020431061800820c21860800430411820000c20400
def a444_20 : ℕ := 0x1061801061801801840840801860861820000041800020431021800820c21840800430411820000c20400
def a444_21 : ℕ := 0x1061801061001001800840801820861820000040800020431021800820c21840800430411800000c20400
def a444_22 : ℕ := 0x1061801061001001800840801820861820000040800020401021800020c21840800030411800000c00000
theorem o444_22 : ExclS 4 a444_22 :=
  orb_end (p := 4) d444_right ⟨rfl,rfl,rfl⟩ (o := 0) (by decide +kernel) (by norm_num) (by decide +kernel)
theorem o444_21 : ExclS 4 a444_21 :=
  orb_step (p := 4) d444_right ⟨rfl,rfl,rfl⟩ (by norm_num) (n := 10) (by decide +kernel) (by norm_num) (by decide +kernel)
    x444_86.down (by decide +kernel) o444_22
theorem o444_20 : ExclS 4 a444_20 :=
  orb_step (p := 4) d444_right ⟨rfl,rfl,rfl⟩ (by norm_num) (n := 41) (by decide +kernel) (by norm_num) (by decide +kernel)
    x444_85.down (by decide +kernel) o444_21
theorem o444_19 : ExclS 4 a444_19 :=
  orb_step (p := 4) d444_right ⟨rfl,rfl,rfl⟩ (by norm_num) (n := 89) (by decide +kernel) (by norm_num) (by decide +kernel)
    x444_84.down (by decide +kernel) o444_20
theorem o444_18 : ExclS 4 a444_18 :=
  orb_step (p := 4) d444_right ⟨rfl,rfl,rfl⟩ (by norm_num) (n := 16) (by decide +kernel) (by norm_num) (by decide +kernel)
    x444_82.down (by decide +kernel) o444_19
theorem o444_17 : ExclS 4 a444_17 :=
  orb_step (p := 4) d444_right ⟨rfl,rfl,rfl⟩ (by norm_num) (n := 46) (by decide +kernel) (by norm_num) (by decide +kernel)
    x444_47.down (by decide +kernel) o444_18
theorem o444_16 : ExclS 4 a444_16 :=
  orb_step (p := 4) d444_right ⟨rfl,rfl,rfl⟩ (by norm_num) (n := 34) (by decide +kernel) (by norm_num) (by decide +kernel)
    x444_41.down (by decide +kernel) o444_17
theorem o444_15 : ExclS 4 a444_15 :=
  orb_step (p := 4) d444_right ⟨rfl,rfl,rfl⟩ (by norm_num) (n := 57) (by decide +kernel) (by norm_num) (by decide +kernel)
    x444_33.down (by decide +kernel) o444_16
theorem o444_14 : ExclS 4 a444_14 :=
  orb_step (p := 4) d444_right ⟨rfl,rfl,rfl⟩ (by norm_num) (n := 3) (by decide +kernel) (by norm_num) (by decide +kernel)
    x444_30.down (by decide +kernel) o444_15
theorem o444_13 : ExclS 4 a444_13 :=
  orb_step (p := 4) d444_right ⟨rfl,rfl,rfl⟩ (by norm_num) (n := 88) (by decide +kernel) (by norm_num) (by decide +kernel)
    x444_21.down (by decide +kernel) o444_14
theorem o444_12 : ExclS 4 a444_12 :=
  orb_step (p := 4) d444_right ⟨rfl,rfl,rfl⟩ (by norm_num) (n := 82) (by decide +kernel) (by norm_num) (by decide +kernel)
    x444_19.down (by decide +kernel) o444_13
theorem o444_11 : ExclS 4 a444_11 :=
  orb_step (p := 4) d444_right ⟨rfl,rfl,rfl⟩ (by norm_num) (n := 40) (by decide +kernel) (by norm_num) (by decide +kernel)
    x444_17.down (by decide +kernel) o444_12
theorem o444_10 : ExclS 4 a444_10 :=
  orb_step (p := 4) d444_right ⟨rfl,rfl,rfl⟩ (by norm_num) (n := 15) (by decide +kernel) (by norm_num) (by decide +kernel)
    x444_14.down (by decide +kernel) o444_11
theorem o444_9 : ExclS 4 a444_9 :=
  orb_step (p := 4) d444_right ⟨rfl,rfl,rfl⟩ (by norm_num) (n := 9) (by decide +kernel) (by norm_num) (by decide +kernel)
    x444_12.down (by decide +kernel) o444_10
theorem o444_8 : ExclS 4 a444_8 :=
  orb_step (p := 4) d444_right ⟨rfl,rfl,rfl⟩ (by norm_num) (n := 97) (by decide +kernel) (by norm_num) (by decide +kernel)
    x444_9.down (by decide +kernel) o444_9
theorem o444_7 : ExclS 4 a444_7 :=
  orb_step (p := 4) d444_right ⟨rfl,rfl,rfl⟩ (by norm_num) (n := 8) (by decide +kernel) (by norm_num) (by decide +kernel)
    x444_7.down (by decide +kernel) o444_8
theorem o444_6 : ExclS 4 a444_6 :=
  orb_step (p := 4) d444_right ⟨rfl,rfl,rfl⟩ (by norm_num) (n := 81) (by decide +kernel) (by norm_num) (by decide +kernel)
    x444_6.down (by decide +kernel) o444_7
theorem o444_5 : ExclS 4 a444_5 :=
  orb_step (p := 4) d444_right ⟨rfl,rfl,rfl⟩ (by norm_num) (n := 39) (by decide +kernel) (by norm_num) (by decide +kernel)
    x444_5.down (by decide +kernel) o444_6
theorem o444_4 : ExclS 4 a444_4 :=
  orb_step (p := 4) d444_right ⟨rfl,rfl,rfl⟩ (by norm_num) (n := 33) (by decide +kernel) (by norm_num) (by decide +kernel)
    x444_4.down (by decide +kernel) o444_5
theorem o444_3 : ExclS 4 a444_3 :=
  orb_step (p := 4) d444_right ⟨rfl,rfl,rfl⟩ (by norm_num) (n := 32) (by decide +kernel) (by norm_num) (by decide +kernel)
    x444_3.down (by decide +kernel) o444_4
theorem o444_2 : ExclS 4 a444_2 :=
  orb_step (p := 4) d444_right ⟨rfl,rfl,rfl⟩ (by norm_num) (n := 2) (by decide +kernel) (by norm_num) (by decide +kernel)
    x444_2.down (by decide +kernel) o444_3
theorem o444_1 : ExclS 4 a444_1 :=
  orb_step (p := 4) d444_right ⟨rfl,rfl,rfl⟩ (by norm_num) (n := 1) (by decide +kernel) (by norm_num) (by decide +kernel)
    x444_1.down (by decide +kernel) o444_2
theorem o444_0 : ExclS 4 a444_0 :=
  orb_step (p := 4) d444_right ⟨rfl,rfl,rfl⟩ (by norm_num) (n := 0) (by decide +kernel) (by norm_num) (by decide +kernel)
    x444_0.down (by decide +kernel) o444_1
theorem excl444 : Excl d444 (d444.bs.getD 0 0,d444.bs.getD 1 0,d444.bs.getD 2 0) :=
  excl_of_sym (p := 4) ⟨rfl,rfl,rfl⟩ (by decide +kernel) o444_0
end MixSeven
open MixSeven
/-- **Four, four and four positive numbers.** -/
theorem mul_type_444 : MulType (4,4,4) := fun _ _ _ H hA hB hC p q r =>
  mix_claim d444_right excl444 H hA hB hC p q r
open Finset
open scoped Classical

end OMA.S_g_gasca_maeztu_7

open OMA.S_g_gasca_maeztu_7 OMA.S_g_gasca_maeztu_7.MixSeven in
theorem OMA.solution : OMA.R_g_gasca_maeztu_7_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1.H1 := by
  classical
  intro A B C Q a0 b0 c0 p q r P N d ne x y z pts
  have H : CarrierNumbers (fun a b c => a*b*c = 1) (fun x y => y*P = x) A B C :=
    ⟨⟨x.1,y.1,z.1⟩,⟨x.2.1,y.2.1,z.2.1⟩,⟨x.2.2,y.2.2,z.2.2⟩⟩
  exact mul_type_444 A B C H.plain a0 b0 c0 p q r Q pts
