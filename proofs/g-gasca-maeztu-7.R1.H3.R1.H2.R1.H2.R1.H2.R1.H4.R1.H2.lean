import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1
import Mathlib

/-!
# Gasca-Maeztu for n = 7, step H2 of R1.H3.R1.H2.R1.H2.R1.H2.R1.H4.R1

Three sets of seven numbers other than 0, with four, four and three positive numbers and many solutions of
a*b*c = 1, each defect at most 9. At most three points are on five lines of solutions.

Outline.
* List each set with the positive numbers first, each sign class by absolute value. Two different solutions
  (i, j, m) of the positions with the same signs are not comparable. This bounds the solutions of each number by
  the longest chains in a table of possible cells.
* On a line, the order of a number a and of -1/a give the order of the other two numbers. So the possible sets of
  five solutions on a line are cliques in a table.
* The logarithms of the absolute values satisfy a linear equation for each known solution. Combinations of these
  equations make two different numbers equal, or give further solutions.
* Changing all signs in two sets and turning the sets gives three positive numbers in each set. There, turning
  the sets, and inverting all numbers while exchanging two sets, act on the cells. So after one cell of an orbit
  is excluded, the whole orbit is removed.
* A certificate splits on single cells until the bounds fail, the equations give a contradiction, or no four sets of
  five cells with at most one common cell are left. The checker is proved correct, and the kernel runs it, in 84
  pieces. Each piece is one packed number.
* Thirteen complete states are left. There all numbers are powers of one ratio. In eleven states three cells of a
  line give a determinant that is not 0, and in two states four cells give two polynomials without a common zero.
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
noncomputable def negPart (A : Finset ℝ) : Finset ℝ := A.filter (¬0 < ·)
theorem parts_card (A : Finset ℝ) : (posPart A).card+(negPart A).card = A.card := card_filter_add_card_filter_not _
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
theorem solCount_scale {B C : Finset ℝ} {α β γ : ℝ} (h : α*β*γ = 1) (a : ℝ) :
    solCount (fun a b c => a*b*c = 1) (B.image (β*·)) (C.image (γ*·)) (α*a) = solCount (fun a b c => a*b*c = 1) B C a := by
  have b0 : β ≠ 0 := by rintro rfl; simp at h
  have k : ∀ b c, α*a*(β*b)*(γ*c) = a*b*c := fun b c => by linear_combination a*b*c*h
  symm
  refine card_bij (fun b _ => β*b) (fun b hb => ?_) (fun b _ b' _ e => mul_left_cancel₀ b0 e) fun x hx => ?_
  · obtain ⟨x,c,hc,e⟩ := mem_filter.mp hb
    exact mem_filter.mpr ⟨mem_image_of_mem _ x,γ*c,mem_image_of_mem _ hc,(k b c).trans e⟩
  · obtain ⟨x,y,hy,e⟩ := mem_filter.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp x
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hy
    exact ⟨b,mem_filter.mpr ⟨hb,c,hc,(k b c).symm.trans e⟩,rfl⟩
theorem CarrierNumbers.scale {A B C : Finset ℝ} (H : PlainNumbers A B C) {α β γ : ℝ} (h : α*β*γ = 1) :
    PlainNumbers (A.image (α*·)) (B.image (β*·)) (C.image (γ*·)) := by
  have a0 : α ≠ 0 := by rintro rfl; simp at h
  have b0 : β ≠ 0 := by rintro rfl; simp at h
  have c0 : γ ≠ 0 := by rintro rfl; simp at h
  have h' : β*γ*α = 1 := by linear_combination h
  have h'' : γ*α*β = 1 := by linear_combination h
  have ca : ∀ {x : ℝ} (S : Finset ℝ), x ≠ 0 → (S.image (x*·)).card = S.card := fun S hx =>
    card_image_of_injective _ (mul_right_injective₀ hx)
  have de : ∀ {x y z : ℝ} (X Y Z : Finset ℝ), x*y*z = 1 → x ≠ 0 →
      arithDefect (fun a b c => a*b*c = 1) (fun _ _ => False) (X.image (x*·)) (Y.image (y*·)) (Z.image (z*·)) =
        arithDefect (fun a b c => a*b*c = 1) (fun _ _ => False) X Y Z := fun X Y Z e hx => by
    rw [arithDefect,sum_image fun _ _ _ _ k => mul_left_cancel₀ hx k]
    exact sum_congr rfl fun a _ => by simp only [and_false,exists_false,if_false,solCount_scale e]
  have th : ∀ {x y z : ℝ} {X Y Z : Finset ℝ}, x*y*z = 1 → (∀ a ∈ X, 3 ≤ solCount (fun a b c => a*b*c = 1) Y Z a) →
      ∀ a ∈ X.image (x*·), 3 ≤ solCount (fun a b c => a*b*c = 1) (Y.image (y*·)) (Z.image (z*·)) a := fun e k a ha => by
    obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
    simp only [solCount_scale e]; exact k b hb
  exact ⟨⟨(ca A a0).trans H.seven.1,(ca B b0).trans H.seven.2.1,(ca C c0).trans H.seven.2.2⟩,
    ⟨th h H.three.1,th h' H.three.2.1,th h'' H.three.2.2⟩,
    ⟨(de A B C h a0).le.trans H.nine.1,(de B C A h' b0).le.trans H.nine.2.1,(de C A B h'' c0).le.trans H.nine.2.2⟩⟩
theorem MulFor.of_scale {A B C : Finset ℝ} {α β γ : ℝ} (h : α*β*γ = 1)
    (H : MulFor (A.image (α*·)) (B.image (β*·)) (C.image (γ*·))) : MulFor A B C := by
  have a0 : α ≠ 0 := by rintro rfl; simp at h
  have b0 : β ≠ 0 := by rintro rfl; simp at h
  intro Q hQ
  let f : ℝ × ℝ → ℝ × ℝ := fun p => (α*β*p.1,β*p.2)
  have hf : Function.Injective f := fun p q e => by
    have e1 : α*β*p.1 = α*β*q.1 := congrArg Prod.fst e
    have e2 : β*p.2 = β*q.2 := congrArg Prod.snd e
    exact Prod.ext (mul_left_cancel₀ (mul_ne_zero a0 b0) e1) (mul_left_cancel₀ b0 e2)
  rw [← card_image_of_injective Q hf]
  refine H _ fun p hp => ?_
  obtain ⟨p,hp',rfl⟩ := mem_image.mp hp
  obtain ⟨x,y,z⟩ := hQ p hp'
  refine ⟨mul_ne_zero (mul_ne_zero a0 b0) x,mul_ne_zero b0 y,z.trans ?_⟩
  refine card_le_card_of_injOn (fun t => (α*t.1,β*t.2)) (fun t ht => ?_) fun s _ t _ e => ?_
  · obtain ⟨u,⟨c,hc,v⟩,w⟩ := mem_filter.mp (mem_coe.mp ht)
    obtain ⟨m,n⟩ := mem_product.mp u
    refine mem_coe.mpr (mem_filter.mpr ⟨mem_product.mpr ⟨mem_image_of_mem _ m,mem_image_of_mem _ n⟩,
      ⟨γ*c,mem_image_of_mem _ hc,?_⟩,?_⟩)
    · simp only; linear_combination t.1*t.2*c*h+v
    · simp only [f]; linear_combination α*β*w
  · have e1 : α*s.1 = α*t.1 := congrArg Prod.fst e
    have e2 : β*s.2 = β*t.2 := congrArg Prod.snd e
    exact Prod.ext (mul_left_cancel₀ a0 e1) (mul_left_cancel₀ b0 e2)
open Finset
open scoped Classical

theorem zero_scale {S : Finset ℝ} (h : 0 ∉ S) {x : ℝ} (hx : x ≠ 0) : 0 ∉ S.image (x*·) := fun k => by
  obtain ⟨s,hs,e⟩ := mem_image.mp k
  exact h ((mul_eq_zero.mp e).resolve_left hx ▸ hs)
theorem posPart_one (S : Finset ℝ) : (posPart (S.image ((1 : ℝ)*·))).card = (posPart S).card := by
  have : S.image ((1 : ℝ)*·) = S := by simp
  rw [this]
theorem posPart_neg {S : Finset ℝ} (h : 0 ∉ S) : (posPart (S.image ((-1 : ℝ)*·))).card = (negPart S).card := by
  have : posPart (S.image ((-1 : ℝ)*·)) = (negPart S).image ((-1 : ℝ)*·) := by
    ext x; constructor
    · intro hx
      obtain ⟨u,v⟩ := mem_filter.mp hx
      obtain ⟨s,hs,rfl⟩ := mem_image.mp u
      refine mem_image_of_mem _ (mem_filter.mpr ⟨hs,fun k => ?_⟩)
      have v : 0 < (-1 : ℝ)*s := v
      linarith
    · intro hx
      obtain ⟨s,hs,rfl⟩ := mem_image.mp hx
      obtain ⟨u,v⟩ := mem_filter.mp hs
      have n : s ≠ 0 := fun e => h (e ▸ u)
      refine mem_filter.mpr ⟨mem_image_of_mem _ u,?_⟩
      have := lt_of_le_of_ne (not_lt.mp v) n
      change 0 < (-1 : ℝ)*s
      linarith
  rw [this,card_image_of_injective _ (mul_right_injective₀ (by norm_num))]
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
/-- Change all signs in the last two sets. -/
theorem MulType.flip {p q r : ℕ} (h : MulType (p,7-q,7-r)) : MulType (p,q,r) := fun A B C H hA hB hC e f g => by
  have o : (1 : ℝ) ≠ 0 := by norm_num
  have m : (-1 : ℝ) ≠ 0 := by norm_num
  have x : (1 : ℝ)*(-1)*(-1) = 1 := by norm_num
  have nB := parts_card B; have nC := parts_card C
  have f : (posPart B).card = q := f
  have g : (posPart C).card = r := g
  rw [H.seven.2.1] at nB; rw [H.seven.2.2] at nC
  exact MulFor.of_scale x (h _ _ _ (H.scale x) (zero_scale hA o) (zero_scale hB m) (zero_scale hC m)
    (by rw [posPart_one]; exact e) (by rw [posPart_neg hB]; change _ = 7-q; omega)
    (by rw [posPart_neg hC]; change _ = 7-r; omega))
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
open AddSeven Finset
open scoped Classical
def d333 : Dat := ⟨3,3,3,
  [0x7ffffc0000003ffffe0000001fffff0000000ffffffffffffffffffffffffffffffffffffffffff,
    0x7ffffff800003ffffffc00001ffffffe00000fffffff000007ffffffffffffffffffffffffffffffffffff,
    0x7ffffffffffffffffffffffffffffffffffffffffffffffff80000007ffffc0000003ffffe0000001fffff,
    0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffff800003ffffffc00001ffffffe00000,
    0x7ffffc0000003ffffe0000001fffff0000000ffffffffffffffffffffffffffffffffffffffffff,
    0x7ffffff800003ffffffc00001ffffffe00000fffffff000007ffffffffffffffffffffffffffffffffffff,
    0x7ffffffffffffffffffffffffffffffffffffffffffffffff80000007ffffc0000003ffffe0000001fffff,
    0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffff800003ffffffc00001ffffffe00000,
    0x7ffffc0000003ffffe0000001fffff0000000ffffffffffffffffffffffffffffffffffffffffff,
    0x7ffffff800003ffffffc00001ffffffe00000fffffff000007ffffffffffffffffffffffffffffffffffff,
    0x7ffffffffffffffffffffffffffffffffffffffffffffffff80000007ffffc0000003ffffe0000001fffff,
    0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffff800003ffffffc00001ffffffe00000],
  [0x7ffffff800003ffffffc00001ffffffe00000fffffff000007ffffff800003ffffffc00001ffffffe00000,
    0x7ffffc0000003ffffe0000001fffff0000000fffff80000007ffffc0000003ffffe0000001fffff,
    0x7ffffff800003ffffffc00001ffffffe00000fffffff000007ffffff800003ffffffc00001ffffffe00000,
    0x7ffffc0000003ffffe0000001fffff0000000fffff80000007ffffc0000003ffffe0000001fffff,
    0x7ffffff800003ffffffc00001ffffffe00000fffffff000007ffffff800003ffffffc00001ffffffe00000,
    0x7ffffc0000003ffffe0000001fffff0000000fffff80000007ffffc0000003ffffe0000001fffff],
  [0x70e1c3f8f1e03870e1fc78f01c3870fe3c780e1c387f1e3c78f1e3c070e1fc78f1e03870fe3c78f01c387,
    0x70e1c3f8f1e03870e1fc78f01c3870fe3c780e1c387f1e3c78f1e3c070e1fc78f1e03870fe3c78f01c387,
    0x70e1c3f8f1e03870e1fc78f01c3870fe3c780e1c387f1e3c78f1e3c070e1fc78f1e03870fe3c78f01c387],
  [0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe000000000000,
    0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc000000000000000000000000,
    0x7ffffffffffffffffffffffffffffffffffffffffffffffff8000000000000000000000000000000000000,
    0x0,
    0xffffffffffff8000000000000000000000000000000000000,
    0x1ffffffffffffffffffffffff8000000000000000000000000000000000000,
    0x3ffffffffffffffffffffffffffffffffffff8000000000000000000000000000000000000,
    0x0,
    0x1ffffffffffff,
    0x3ffffffffffffffffffffffff,
    0x7ffffffffffffffffffffffffffffffffffff0000000000007ffffffffffffffffffffffffffffffffffff,
    0x7fffffffffffffffffffffffe0000000000000000000000007ffffffffffffffffffffffffffffffffffff,
    0x7fffffffffffc0000000000000000000000000000000000007ffffffffffffffffffffffffffffffffffff,
    0x7ffffffffffffffffffffffffffffffffffff,
    0x7ffe000000003fff000000001fff800000000fffc000000007ffe000000003fff000000001fff80,
    0x7f00000000003f80000000001fc0000000000fe00000000007f00000000003f80000000001fc000,
    0x0,
    0x7ffffc0000003ffffe0000001fffff0000000fffff80000007ffffc0000003ffffe0000001fffff,
    0x3ffffffc00001ffffffe00000fffffff000007ffffff800003ffffffc00001ffffffe00000fffffff,
    0x1ffffffffc000ffffffffe0007ffffffff0003ffffffff8001ffffffffc000ffffffffe0007ffffffff,
    0xffffffffffc07fffffffffe03ffffffffff01ffffffffff80ffffffffffc07fffffffffe03ffffffffff,
    0x7ffffff800003ffffffc00001ffffffe00000fffffff000007ffffff800003ffffffc00001ffffffe00000,
    0x7ffffff8001ffffffffc000ffffffffe0007ffffffff0003ffffffff8001ffffffffc000ffffffffe0007f,
    0x7ffffff80ffffffffffc07fffffffffe03ffffffffff01ffffffffff80ffffffffffc07fffffffffe03fff,
    0x7ffffc0000003ffffe0000001fffff0000000fffff80000007ffffc0000003ffffe0000001fffff0000000,
    0x7ffe000000003fff000000001fff800000000fffc000000007ffe000000003fff000000001fff800000000,
    0x7f00000000003f80000000001fc0000000000fe00000000007f00000000003f80000000001fc0000000000,
    0x0,
    0x7fffffffffffffffffffffffe000000000000,
    0x7fffffffffffc000000000000000000000000,
    0x0,
    0x7ffffffffffffffffffffffffffffffffffff,
    0xfffffffffffffffffffffffffffffffffffffffffffffffff,
    0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
    0x3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
    0x7ffffffffffffffffffffffffffffffffffffffffffffffff8000000000000000000000000000000000000,
    0x7ffffffffffffffffffffffffffffffffffffffffffffffff8000000000000000000000001ffffffffffff,
    0x7ffffffffffffffffffffffffffffffffffffffffffffffff8000000000003ffffffffffffffffffffffff,
    0x7ffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000,
    0x7fffffffffffffffffffffffe0000000000000000000000000000000000000000000000000000000000000,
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
theorem d333_right : d333.Right := by
  refine ⟨?_,?_,?_,?_,by decide⟩ <;> decide +kernel
def p333 : Pack := ⟨0x7fffffffffe03ffffffffff01ffffffffff80000000000000000000000000000000000000000000000000001ffffffffc000ffffffffe0007fffffffffe00000000007f00000000003f80000000000000000000000000007ffffff800003ffffffc00001ffffffffff800000000fffc000000007ffe0000000000000000000000000001fffff0000000fffff80000007fffffffffe0000001fffff0000000fffff800000000000000000000000000000000000000000000000000000007ffffff80ffffffffffc07fffffffffe03fff00000000000000000007f00000000003f80000000001fc000fffffff0003ffffffff8001ffffffffc000fe0000000000000000000fffc000000007ffe000000003fff01ffffffe00000fffffff000007ffffff80000000000000000000000000000001ffffffffff80ffffffffffc0000000000000000000000000000000000007f000000000000000000000000007ffffffff0003ffffffffff00000000003f80000000001fc0000000000fffc00000000000000000000000001ffffffe00000ffffffffffc000000007ffe000000003fff000000001fffff000000000000000000000000007ffffc0000003ffffffffff0000000fffff80000007ffffc0000003ffffffc07ffe0000000000000000000000000000000000003ffffffc07fffffffffe03ffffffffff01ffffffffff8001fc0000000000000000001fc0000000000fe0007ffffff8001ffffffffc000ffffffffe0007ffffffff0000000000000000000000003fff000000001fff80fffffff000007ffffff800003ffffffc00000000000000000000000000000000000000000007fffffffffe0000000000000000000000000000000000003f80000000001fc00000000000000000000000001ffffffffff80000000001fc0000000000fe00000000007ffe000000003fff000000000000000000000000007fffffffffe000000003fff000000001fff800000000fffff80000007ffffc00000000000000000000000001ffffffffff80000007ffffc0000003ffffe0000001ffffffe03ffffffffff01fff8000000000000000000000001ffffffe03ffffffffff01ffffffffff80ffffffffffc000ffffffffe0007f00000000000000000007f0003ffffffc000ffffffffe0007ffffffff0003ffffffff800003ffffffc000000000000000000000000fffc07ffffff800003ffffffc00001ffffffe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fc0000000000fe00000000007f00000000000000000000001fc0000000000fe00000000007f00000000003fff000000001fff800000000fffc000000000000000000003fff000000001fff800000000fffc000000007ffffc0000003ffffe0000001fffff00000000000000000007ffffc0000003ffffe0000001fffff0000000fffffff01ffffffffff80ffffffffffc07ffe000000000000fffffff01ffffffffff80ffffffffffc07fffffffffe0007ffffffff0003ffffffff8001fc000000000001ffffffe0007ffffffff0003ffffffff8001ffffffffc00001ffffffe00000fffffff000000000000000003ffffffc00001ffffffe00000fffffff0000000ffffffffffc07fffffffffe03ffffffffff01ffffffffff80000000000000000000000000000000000000003ffffffff8001ffffffffc000ffffffffe0007ffffffff0000000000007f00000000003f8000000000000000fffffff000007ffffff800003ffffffc00001ffffffe000000000000fffc000000007ffe0000000000000003ffffe0000001fffff0000000fffff80000007ffffc000000000001fffff0000000fffff800000000000000000000000000000000000000000000000000000000000000000003ffffffc07fffffffffe03fff0000000fe00000000007f00000000003f80000000001fc0000000000000007ffffff8001ffffffffc000fe0000001fff800000000fffc000000007ffe000000003fff00000000000000fffffff000007ffffff80000007fffffffffe03ffffffffff01ffffffffff80ffffffffffc07fffffffffe0000000000000000000000000001ffffffffc000ffffffffe0007ffffffff0003ffffffff8001ffffffffc000000000001fc0000000000000007ffffff800003ffffffc00001ffffffe00000fffffff000007ffffff8000000000003fff0000000000000001fffff0000000fffff80000007ffffc0000003ffffe0000001fffff0000000000007ffffc00000000000000000000000000000000000000000000000000000000000000000000000000000000fffffff01fff80000007f00000000003f80000000001fc0000000000fe00000000007f0000000000000001ffffffe0007f0000000fffc000000007ffe000000003fff000000001fff800000000fffc00000000000003ffffffc0000003ffffffffff01ffffffffff80ffffffffffc07fffffffffe03ffffffffff01ffffffffff8000000000000000ffffffffe0007ffffffff0003ffffffff8001ffffffffc000ffffffffe0007ffffffff000000000000000003ffffffc00001ffffffe00000fffffff000007ffffff800003ffffffc00001ffffffe0000000000000000000fffff80000007ffffc0000003ffffe0000001fffff0000000fffff80000007ffffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003f80000000001fc0000000000fe00000000007f00000000003f80000000001fc00000000000000000000007ffe000000003fff000000001fff800000000fffc000000007ffe000000003fff00000000000000,
  0xffffffffffc07fffffffffe03ffffffffff0000000000007f00000000003f80000000001fc00000000000003ffffffff8001ffffffffc000ffffffffe000000000000fffc000000007ffe000000003fff00000000000000fffffff000007ffffff800003ffffffc000000000001fffff0000000fffff80000007ffffc00000000000003ffffe0000001fffff0000000fffff8000000000003ffffffc07fffffffffe03ffffffffff01fff80000000000000000000000000000000000000000000000007ffffff8001ffffffffc000ffffffffe0007f0000000fe00000000007f00000000003f8000000000000000fffffff000007ffffff800003ffffffc000000000001fff800000000fffc000000007ffe0007fffffffffe000000000000000000000000000000000000007fffffffffe03ffffffffff01ffffffffff8001ffffffffc000000000001fc0000000000fe00000000000001ffffffffc000ffffffffe0007ffffffff000007ffffff8000000000003fff000000001fff800000000000007ffffff800003ffffffc00001ffffffe0000001fffff0000000000007ffffc0000003ffffe00000000000001fffff0000000fffff80000007ffffc000000000000000000000000fffffff01ffffffffff80fffc00000000000000000000000000000000000000000007f0000000000000001ffffffe0007ffffffff0003f80000007f00000000003f80000000001fc0000000000fffc00000000000003ffffffc00001ffffffe000000000000fffc000000007ffe000000003fff0003ffffffffff01ffffffffff800000000000000000000000003ffffffffff01ffffffffff80ffffffffffc000ffffffffe0007ffffffff0000000000007f00000000000000ffffffffe0007ffffffff0003ffffffff800003ffffffc00001ffffffe000000000000fffc00000000000003ffffffc00001ffffffe00000fffffff0000000fffff80000007ffffc000000000001fffff00000000000000fffff80000007ffffc0000003ffffe0000000000000000000000000000000000003ffffffc07ffe00000000000000000000000000000000000000000003f80000000001fc0000000000000007ffffff8001fc0000003f80000000001fc0000000000fe00000000007ffe000000003fff00000000000000fffffff0000000000007ffe000000003fff000000001fff8001ffffffffff80ffffffffffc07fffffffffe00000000000001ffffffffff80ffffffffffc07fffffffffe0007ffffffff0003ffffffff8001ffffffffc0000000000000007ffffffff0003ffffffff8001ffffffffc00001ffffffe00000fffffff000007ffffff800000000000000001ffffffe00000fffffff000007ffffff80000007ffffc0000003ffffe0000001fffff00000000000000000007ffffc0000003ffffe0000001fffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fc0000000000fe00000000007f00000000000000000000001fc0000000000fe00000000007f00000000003fff000000001fff800000000fffc000000000000000000003fff000000001fff800000000fffc00000000000000000000000000000000000000000000000000000000000000007fffffffffe03fffffffffffe00000000007f00000000003f80000000001fc00000000000000000000000001ffffffffc000ffffffffffff800000000fffc000000007ffe000000003fff000000000000000000000000007ffffff800003fffffffffffe0000001fffff0000000fffff80000007ffffc00000000000000000000000001fffff0000000ffffffffffff80ffffffffffc07fffffffffe03ffffffffff01fff8000000000000000000000000000000000000fffffff0003ffffffff8001ffffffffc000ffffffffe0007f00000000000000000007f00000000003f8001ffffffe00000fffffff000007ffffff800003ffffffc000000000000000000000000fffc000000007ffe00000000000000000000000000000000000000000000000000000000000000000000000000001ffffffffffff00000000003f80000000001fc0000000000fe00000000007f000000000000000000000000007fffffffffffc000000007ffe000000003fff000000001fff800000000fffc00000000000000000000000001ffffffffffff0000000fffff80000007ffffc0000003ffffe0000001fffff000000000000000000000000007fffffffffffc07fffffffffe03ffffffffff01ffffffffff80ffffffffffc07ffe0000000000000000000000007ffffff8001ffffffffc000ffffffffe0007ffffffff0003ffffffff8001fc0000000000000000001fc000fffffff000007ffffff800003ffffffc00001ffffffe00000fffffff0000000000000000000000003fff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000003f80000000001fc0000000000fe00000000007f00000000003f80000000001fc00000000000000000000007ffe000000003fff000000001fff800000000fffc000000007ffe000000003fff000000000000000000000fffff80000007ffffc0000003ffffe0000001fffff0000000fffff80000007ffffc0000000000000000001ffffffe03ffffffffff01ffffffffff80ffffffffffc07fffffffffe03ffffffffff01fff8000000000003ffffffc000ffffffffe0007ffffffff0003ffffffff8001ffffffffc000ffffffffe0007f0000000000007ffffff800003ffffffc00001ffffffe00000fffffff000007ffffff800003ffffffc00000000000000000,
  0x1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c38000000000000183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c18300000000000001020408102040810204081020408102040810204081020408102040810204081020408102000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c780000000000007cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf8000000000000fdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdf83870e1c3870e00000000000070e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c478f1e3c78f1c00000000000060c183060c183060c183060c183060c183060c183060c183060c183060c18cf9f3e7cf9f380000000000004081020408102040810204081020408102040810204081020408102040811dfbf7efdfbf700000000000000000000000000000000000000000000000000000000000000000000000000183060c18306000000000000f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c0102040810204000000000001f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7c0000000000000000000000003f7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efc1c3870e1c3870e1c3870e1c38000000000001c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e23c78f1e3c78f1e3c78f1e3c7000000000000183060c183060c183060c183060c183060c183060c183060c67cf9f3e7cf9f3e7cf9f3e7ce0000000000001020408102040810204081020408102040810204081020408efdfbf7efdfbf7efdfbf7efdc00000000000000000000000000000000000000000000000000000000000000c183060c183060c183060c18000000000003c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e00810204081020408102040810000000000007cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e0000000000000000000000000000000000000fdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7e0e1c3870e1c3870e1c3870e1c3870e1c3870e00000000000070e1c3870e1c3870e1c3870e1c3870e1c38711e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1c00000000000060c183060c183060c183060c183060c1830633e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3800000000000040810204081020408102040810204081020477efdfbf7efdfbf7efdfbf7efdfbf7efdfbf70000000000000000000000000000000000000000000000000060c183060c183060c183060c183060c18306000000000000f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f00408102040810204081020408102040810204000000000001f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f00000000000000000000000000000000000000000000000003f7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf070e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c380000000000003870e1c3870e1c3870e1c3878f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c7000000000000478f1e3c78f1e3c78f1e3c78f9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7ce000000000000cf9f3e7cf9f3e7cf9f3e7cf9fbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdc000000000001dfbf7efdfbf7efdfbf7efdfb83060c183060c183060c183060c183060c183060c183060c18000000000000183060c183060c183060c18302040810204081020408102040810204081020408102040810000000000000102040810204081020408102000000000000000000000000000000000000000000000000000000000000000000000000000000000000003870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1dc3870e1c38700000000000000e1c3870e1c3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3983060c1830600000000000011e3c78f1e3c7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e710204081020400000000000033e7cf9f3e7cfdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7ee00000000000000000000000077efdfbf7efdc183060c183060c183060c183060c183060c183060c183060fc78f1e3c78f0000000000000060c183060c18102040810204081020408102040810204081020408102040fcf9f3e7cf9f00000000000000408102040810000000000000000000000000000000000000000000000000fdfbf7efdfbf00000000000000000000000001c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870ee1c3870e1c3870e1c3870e1c00000000000023c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1cc183060c183060c183060c1800000000000067cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f38810204081020408102040810000000000000efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf700000000000000000000000000000000000000c183060c183060c183060c183060c183060c183060c18307e3c78f1e3c78f1e3c78f1e3c00000000000000810204081020408102040810204081020408102040810207e7cf9f3e7cf9f3e7cf9f3e7c00000000000000000000000000000000000000000000000000000000000007efdfbf7efdfbf7efdfbf7efc000000000000,
  0x3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c387000000000000478f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78e000000000000cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9c000000000001dfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfb8000000000000183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c1830000000000000102040810204081020408102040810204081020408102040810204081020408102040810200000000000000000000000000000000000000000000000000000000000000000000000000000000000001c3870e1c38700000000000000e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3983060c1830600000000000011e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c710204081020400000000000033e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7ce00000000000000000000000077efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfc78f1e3c78f0000000000000060c183060c183060c183060c183060c183060c183060c183060c183060c1fcf9f3e7cf9f00000000000000408102040810204081020408102040810204081020408102040810204081fdfbf7efdfbf00000000000000000000000000000000000000000000000000000000000000000000000000e1c3870e1c3870e1c3870e1c00000000000003870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1cc183060c183060c183060c18000000000000478f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e38810204081020408102040810000000000000cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e70000000000000000000000000000000000001dfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efe3c78f1e3c78f1e3c78f1e3c0000000000000183060c183060c183060c183060c183060c183060c183060fe7cf9f3e7cf9f3e7cf9f3e7c0000000000000102040810204081020408102040810204081020408102040fefdfbf7efdfbf7efdfbf7efc000000000000000000000000000000000000000000000000000000000000070e1c3870e1c3870e1c3870e1c3870e1c38700000000000000e1c3870e1c3870e1c3870e1c3870e1c3870e60c183060c183060c183060c183060c1830600000000000011e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1c40810204081020408102040810204081020400000000000033e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3800000000000000000000000000000000000000000000000077efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f0000000000000060c183060c183060c183060c183060c18307f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f00000000000000408102040810204081020408102040810207f7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf00000000000000000000000000000000000000000000000003870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c0000000000001c3870e1c3870e1c3870e1c383060c183060c183060c183060c183060c183060c183060c18000000000000183060c183060c183060c183020408102040810204081020408102040810204081020408100000000000001020408102040810204081020000000000000000000000000000000000000000000000000000000000000000000000000000000000000078f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c0000000000003c78f1e3c78f1e3c78f1e3c78f9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7c0000000000007cf9f3e7cf9f3e7cf9f3e7cf9fbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efc000000000000fdfbf7efdfbf7efdfbf7efdf9c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e03870e1c3870e00000000000070e1c3870e1c183060c183060c183060c183060c183060c183060c183060c478f1e3c78f1c00000000000060c183060c181020408102040810204081020408102040810204081020408cf9f3e7cf9f380000000000004081020408100000000000000000000000000000000000000000000000001dfbf7efdfbf70000000000000000000000003c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e0183060c18306000000000000f1e3c78f1e3c7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e0102040810204000000000001f3e7cf9f3e7cfdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7e0000000000000000000000003f7efdfbf7efce1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c38701c3870e1c3870e1c3870e1c38000000000000c183060c183060c183060c183060c183060c183060c1830623c78f1e3c78f1e3c78f1e3c7000000000000081020408102040810204081020408102040810204081020467cf9f3e7cf9f3e7cf9f3e7ce0000000000000000000000000000000000000000000000000000000000000efdfbf7efdfbf7efdfbf7efdc000000000001e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f00c183060c183060c183060c18000000000003e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f00810204081020408102040810000000000007efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf0000000000000000000000000000000000000⟩
theorem p333_right : p333.Right d333 := by constructor <;> decide +kernel
section
variable {p q r : ℕ} {a b c : ℕ → ℝ}
theorem sol_lg (h : Mix p q r a b c) {n : ℕ} (s : SolN a b c n) :
    Real.log (a (n/49))+Real.log (b (n/7%7))+Real.log (c (n%7)) = 0 := by
  have := sol_log h s
  rwa [lg_a _ _ _ (by have := s.1; omega),lg_b _ _ _ (by omega),lg_c] at this
theorem ratio_ex (h : Mix p q r a b c) (m : ℝ) (hm : 0 < m) (hp : 1 < p) :
    ∃ x : ℝ, 1 < x ∧ Real.log (a 1)-Real.log (a 0) = m*Real.log x := by
  have a0 := h.oa.pos 0 (by norm_num) (by omega)
  have a1 := h.oa.pos 1 (by norm_num) hp
  have lt := h.oa.mono 0 1 (by norm_num) (by norm_num) (Or.inl hp)
  rw [abs_of_pos a0,abs_of_pos a1] at lt
  have l := Real.log_lt_log a0 lt
  refine ⟨Real.exp ((Real.log (a 1)-Real.log (a 0))/m),Real.one_lt_exp_iff.mpr (div_pos (by linarith) hm),?_⟩
  rw [Real.log_exp,mul_div_cancel₀ _ hm.ne']
variable {t i j n : ℕ} {f : ℕ → ℝ} {x α : ℝ}
theorem pw_a (hx : 1 < x) (o : Ord t f) (hi : i < 7) (hj : j < 7) (hα : α = |f j|)
    (e : Real.log (f i) = Real.log (f j)+n*Real.log x) : |f i| = α*x^n := by
  subst hα
  have px : 0 < x := by linarith
  have a1 := abs_pos.mpr (o.ne hi)
  have a2 := abs_pos.mpr (o.ne hj)
  refine Real.log_injOn_pos (Set.mem_Ioi.mpr a1) (Set.mem_Ioi.mpr (by positivity)) ?_
  rw [Real.log_mul a2.ne' (by positivity),Real.log_pow,Real.log_abs,Real.log_abs]; exact e
theorem pw_p (hx : 1 < x) (o : Ord t f) (hi : i < 7 ∧ i < t) (hj : j < 7) (hα : α = |f j|)
    (e : Real.log (f i) = Real.log (f j)+n*Real.log x) : f i = α*x^n := by
  rw [← pw_a hx o hi.1 hj hα e,abs_of_pos (o.pos i hi.1 hi.2)]
theorem pw_n (hx : 1 < x) (o : Ord t f) (hi : i < 7 ∧ t ≤ i) (hj : j < 7) (hα : α = |f j|)
    (e : Real.log (f i) = Real.log (f j)+n*Real.log x) : f i = -(α*x^n) := by
  rw [← pw_a hx o hi.1 hj hα e,abs_of_neg (o.neg i hi.1 hi.2),neg_neg]
end
def s333_S0 : St := ((0x420010400010400410400410400410400410000410000000210000208008210008208208200008200,
    0x8010400000208410400008208410400410000800000010410000208410410008208410400008200,
    0x410010000010410400200410400008200410000208200800410000208010410008208410400008200),
    0x420010400010400410400410400410400410000410000000210000208008210008208208200008200)
def s333_S1 : St := ((0x410020800010410420800410400420000410000400000000208000208008208000208208208004200,
    0x8010400000208410400008208410400208200410000010410000004820800008208820000008200,
    0x20800000200820010008200800400208200010000208200010410000208410410008200410400008004),
    0x410020800010410420800410400420000410000400000000208000208008208000208208208004200)
def s333_S2 : St := ((0x420010400010400410400410400410400410000410000000210010410008210010400208200010000,
    0x8010400000208410400008208410400410000800000010410010410410410010400410400010000,
    0x410010000010410400200410400008200410000208200800410010410010410010400410400010000),
    0x420010400010400410400410400410400410000410000000210010410008210010400208200010000)
def s333_S3 : St := ((0x420010400010400410400410400410400410000410000000210000004008210000104208200004104,
    0x8010400000208410400008208410400410000800000010410000004410410000104410400004104,
    0x410010000010410400200410400008200410000208200800410000004010410000104410400004104),
    0x420010400010400410400410400410400410000410000000210000004008210000104208200004104)
def s333_S4 : St := ((0x410010400010410410400410400410400410000410000000208000208008208008208410400010000,
    0x400010400010008410400400208410400008200410000010410010008410410000208410400008200,
    0x410000400010410008400410400208400410000208000010410000210410410008200410400008200),
    0x410010400010410410400410400410400410000410000000208000208008208008208410400010000)
def s333_S5 : St := ((0x420010400010400410400410400410400410000410000000210000208008210008208410400010000,
    0x400010400010008410400400208410400410000800000010410010008410410000208410400008200,
    0x410010400010410400400410400008400410000208000800410000210010410008200410400008200),
    0x420010400010400410400410400410400410000410000000210000208008210008208410400010000)
def s333_S6 : St := ((0x410010400010410410400410400410400410000410000010410000208410410008208820000010000,
    0x20010010400800410410400010400410400410000410000010410010008410410000208410400008200,
    0x410010800010410410800410400410000410000410000010410000210410410008200410400008200),
    0x410010400010410410400410400410400410000410000010410000208410410008208820000010000)
def s333_S7 : St := ((0x20010010400800410410400010400410400410000410000010410010008410410000208820000010000,
    0x20010010800800410410800010400410000410000410000010410010010410410000200410400008200,
    0x410010800010410410800410400410000410000410000010410000210410410008200820000010000),
    0x20010010400800410410400010400410400410000410000010410010008410410000208820000010000)
def s333_S8 : St := ((0x410010800010410410800410400410000410000410000010410000210410410008200820000010000,
    0x20010010400800410410400010400410400410000410000010410010008410410000208820000010000,
    0x20010010800800410410800010400410000410000410000010410010010410410000200410400008200),
    0x410010800010410410800410400410000410000410000010410000210410410008200820000010000)
def s333_S9 : St := ((0x410010400010410010400410400210400410000210000010410000004410410000104820000004200,
    0x20010010400800410410400010400410400410000410000000208000004410410008004410400000104,
    0x410010800010400410800410008410000400200410000010410000008410410000100410400004104),
    0x410010400010410010400410400210400410000210000010410000004410410000104820000004200)
def s333_S10 : St := ((0x410010400010410010400410400210400410000210000010410000410410410008400820000010000,
    0x20010010400800410410400010400410400410000410000000208010008410410010400410400010000,
    0x410010800010400410800410008410000400200410000010410010410410410010000410400000200),
    0x410010400010410010400410400210400410000210000010410000410410410008400820000010000)
def s333_S11 : St := ((0x410010400010410410400410400410400410000410000010410000004410410000104410400004104,
    0x410010400010410410400410400410400410000410000010410000004410410000104410400004104,
    0x410010400010410410400410400410400410000410000010410000004410410000104410400004104),
    0x410010400010410410400410400410400410000410000010410000004410410000104410400004104)
def s333_S12 : St := ((0x410010400010410410400410400410400410000410000010410000208410410008208410400008200,
    0x410010400010410410400410400410400410000410000010410000208410410008208410400008200,
    0x410010400010410410400410400410400410000410000010410000208410410008208410400008200),
    0x410010400010410410400410400410400410000410000010410000208410410008208410400008200)
/-- The cells 136 243 361 are not on a line. -/
theorem x333_S0 : ExclK d333 s333_S0 := by
  intro a b c h F g
  refine finB_sound d333_right p333_right h F (w := 0x400000000000000200000000000010000000000000000000) (fun u v _ _ k => ?_) g.1.1 g.1.2.1 (by decide +kernel)
  replace h : Mix 3 3 3 a b c := h
  have e9 : Real.log (a 0)+Real.log (b 1)+Real.log (c 2) = 0 := sol_lg h (g.2 9 (by decide +kernel))
  have e15 : Real.log (a 0)+Real.log (b 2)+Real.log (c 1) = 0 := sol_lg h (g.2 15 (by decide +kernel))
  have e33 : Real.log (a 0)+Real.log (b 4)+Real.log (c 5) = 0 := sol_lg h (g.2 33 (by decide +kernel))
  have e39 : Real.log (a 0)+Real.log (b 5)+Real.log (c 4) = 0 := sol_lg h (g.2 39 (by decide +kernel))
  have e45 : Real.log (a 0)+Real.log (b 6)+Real.log (c 3) = 0 := sol_lg h (g.2 45 (by decide +kernel))
  have e57 : Real.log (a 1)+Real.log (b 1)+Real.log (c 1) = 0 := sol_lg h (g.2 57 (by decide +kernel))
  have e63 : Real.log (a 1)+Real.log (b 2)+Real.log (c 0) = 0 := sol_lg h (g.2 63 (by decide +kernel))
  have e81 : Real.log (a 1)+Real.log (b 4)+Real.log (c 4) = 0 := sol_lg h (g.2 81 (by decide +kernel))
  have e87 : Real.log (a 1)+Real.log (b 5)+Real.log (c 3) = 0 := sol_lg h (g.2 87 (by decide +kernel))
  have e105 : Real.log (a 2)+Real.log (b 1)+Real.log (c 0) = 0 := sol_lg h (g.2 105 (by decide +kernel))
  have e124 : Real.log (a 2)+Real.log (b 3)+Real.log (c 5) = 0 := sol_lg h (g.2 124 (by decide +kernel))
  have e129 : Real.log (a 2)+Real.log (b 4)+Real.log (c 3) = 0 := sol_lg h (g.2 129 (by decide +kernel))
  have e190 : Real.log (a 3)+Real.log (b 6)+Real.log (c 1) = 0 := sol_lg h (g.2 190 (by decide +kernel))
  have e214 : Real.log (a 4)+Real.log (b 2)+Real.log (c 4) = 0 := sol_lg h (g.2 214 (by decide +kernel))
  have e232 : Real.log (a 4)+Real.log (b 5)+Real.log (c 1) = 0 := sol_lg h (g.2 232 (by decide +kernel))
  have e238 : Real.log (a 4)+Real.log (b 6)+Real.log (c 0) = 0 := sol_lg h (g.2 238 (by decide +kernel))
  have e256 : Real.log (a 5)+Real.log (b 1)+Real.log (c 4) = 0 := sol_lg h (g.2 256 (by decide +kernel))
  have e274 : Real.log (a 5)+Real.log (b 4)+Real.log (c 1) = 0 := sol_lg h (g.2 274 (by decide +kernel))
  have e317 : Real.log (a 6)+Real.log (b 3)+Real.log (c 2) = 0 := sol_lg h (g.2 317 (by decide +kernel))
  have e322 : Real.log (a 6)+Real.log (b 4)+Real.log (c 0) = 0 := sol_lg h (g.2 322 (by decide +kernel))
  obtain ⟨x,x1,hx⟩ := ratio_ex h 1 (by norm_num) (by norm_num)
  obtain ⟨α,ha,hα⟩ : ∃ α, 0 < α ∧ α = |a 3| := ⟨_,abs_pos.mpr (h.oa.ne (by norm_num)),rfl⟩
  obtain ⟨β,hb,hβ⟩ : ∃ β, 0 < β ∧ β = |b 3| := ⟨_,abs_pos.mpr (h.ob.ne (by norm_num)),rfl⟩
  have a1 : a 1 = α*x^2 := pw_p x1 h.oa (by norm_num) (by norm_num) hα
    (by push_cast; linear_combination (1)*e39+(1)*e45+(1/2)*e57+(-1/2)*e81+(-1)*e87+(-1)*e190+(-1/2)*e256+(1/2)*e274+(2/1)*hx)
  have a2 : a 2 = α*x^3 := pw_p x1 h.oa (by norm_num) (by norm_num) hα
    (by push_cast; linear_combination (5/2)*e15+(1/2)*e39+(-1)*e57+(-2)*e63+(1)*e105+(-1)*e190+(-1/2)*e214+(-1/2)*e232+(1)*e238+(3/1)*hx)
  have a3 : a 3 = -(α*x^0) := pw_n x1 h.oa (by norm_num) (by norm_num) hα
    (by push_cast; linear_combination (0/1)*hx)
  have b3 : b 3 = -(β*x^0) := pw_n x1 h.ob (by norm_num) (by norm_num) hβ
    (by push_cast; linear_combination (0/1)*hx)
  have b4 : b 4 = -(β*x^2) := pw_n x1 h.ob (by norm_num) (by norm_num) hβ
    (by push_cast; linear_combination (1)*e9+(1)*e15+(-1)*e57+(-1)*e63+(-1)*e317+(1)*e322+(2/1)*hx)
  have b6 : b 6 = -(β*x^4) := pw_n x1 h.ob (by norm_num) (by norm_num) hβ
    (by push_cast; linear_combination (1)*e33+(2)*e39+(1)*e45+(-2)*e81+(-2)*e87+(-1)*e124+(1)*e129+(4/1)*hx)
  have l0 : a 1*b 3+a 1*v+u = 0 := (k 76 (by decide +kernel)).2
  rw [a1,b3] at l0
  have l1 : a 2*b 4+a 2*v+u = 0 := (k 129 (by decide +kernel)).2
  rw [a2,b4] at l1
  have l2 : a 3*b 6+a 3*v+u = 0 := (k 190 (by decide +kernel)).2
  rw [a3,b6] at l2
  obtain ⟨y,hy,rfl⟩ : ∃ y : ℝ, 0 < y ∧ x = 1+y := ⟨x-1,by linarith,by ring⟩
  have d : α^2*β*(y^6 + 6*y^5 + 15*y^4 + 20*y^3 + 14*y^2 + 4*y) = 0 := by linear_combination ((α*(1+y)^3)-(-(α*(1+y)^0)))*l0+((-(α*(1+y)^0))-(α*(1+y)^2))*l1+((α*(1+y)^2)-(α*(1+y)^3))*l2
  have n : 0 < α^2*β*(y^6 + 6*y^5 + 15*y^4 + 20*y^3 + 14*y^2 + 4*y) := by positivity
  linarith
/-- The cells 361 506 614 are not on a line. -/
theorem x333_S1 : ExclK d333 s333_S1 := by
  intro a b c h F g
  refine finB_sound d333_right p333_right h F (w := 0x20000000000000800000000000000400000000000000000000000000000000000000000000000) (fun u v _ _ k => ?_) g.1.1 g.1.2.1 (by decide +kernel)
  replace h : Mix 3 3 3 a b c := h
  have e9 : Real.log (a 0)+Real.log (b 1)+Real.log (c 2) = 0 := sol_lg h (g.2 9 (by decide +kernel))
  have e33 : Real.log (a 0)+Real.log (b 4)+Real.log (c 5) = 0 := sol_lg h (g.2 33 (by decide +kernel))
  have e39 : Real.log (a 0)+Real.log (b 5)+Real.log (c 4) = 0 := sol_lg h (g.2 39 (by decide +kernel))
  have e45 : Real.log (a 0)+Real.log (b 6)+Real.log (c 3) = 0 := sol_lg h (g.2 45 (by decide +kernel))
  have e51 : Real.log (a 1)+Real.log (b 0)+Real.log (c 2) = 0 := sol_lg h (g.2 51 (by decide +kernel))
  have e75 : Real.log (a 1)+Real.log (b 3)+Real.log (c 5) = 0 := sol_lg h (g.2 75 (by decide +kernel))
  have e81 : Real.log (a 1)+Real.log (b 4)+Real.log (c 4) = 0 := sol_lg h (g.2 81 (by decide +kernel))
  have e87 : Real.log (a 1)+Real.log (b 5)+Real.log (c 3) = 0 := sol_lg h (g.2 87 (by decide +kernel))
  have e166 : Real.log (a 3)+Real.log (b 2)+Real.log (c 5) = 0 := sol_lg h (g.2 166 (by decide +kernel))
  have e184 : Real.log (a 3)+Real.log (b 5)+Real.log (c 2) = 0 := sol_lg h (g.2 184 (by decide +kernel))
  have e226 : Real.log (a 4)+Real.log (b 4)+Real.log (c 2) = 0 := sol_lg h (g.2 226 (by decide +kernel))
  have e232 : Real.log (a 4)+Real.log (b 5)+Real.log (c 1) = 0 := sol_lg h (g.2 232 (by decide +kernel))
  have e257 : Real.log (a 5)+Real.log (b 1)+Real.log (c 5) = 0 := sol_lg h (g.2 257 (by decide +kernel))
  have e262 : Real.log (a 5)+Real.log (b 2)+Real.log (c 3) = 0 := sol_lg h (g.2 262 (by decide +kernel))
  have e268 : Real.log (a 5)+Real.log (b 3)+Real.log (c 2) = 0 := sol_lg h (g.2 268 (by decide +kernel))
  have e299 : Real.log (a 6)+Real.log (b 0)+Real.log (c 5) = 0 := sol_lg h (g.2 299 (by decide +kernel))
  have e305 : Real.log (a 6)+Real.log (b 1)+Real.log (c 4) = 0 := sol_lg h (g.2 305 (by decide +kernel))
  have e316 : Real.log (a 6)+Real.log (b 3)+Real.log (c 1) = 0 := sol_lg h (g.2 316 (by decide +kernel))
  obtain ⟨x,x1,hx⟩ := ratio_ex h 2 (by norm_num) (by norm_num)
  obtain ⟨α,ha,hα⟩ : ∃ α, 0 < α ∧ α = |a 3| := ⟨_,abs_pos.mpr (h.oa.ne (by norm_num)),rfl⟩
  obtain ⟨β,hb,hβ⟩ : ∃ β, 0 < β ∧ β = |b 0| := ⟨_,abs_pos.mpr (h.ob.ne (by norm_num)),rfl⟩
  have a3 : a 3 = -(α*x^0) := pw_n x1 h.oa (by norm_num) (by norm_num) hα
    (by push_cast; linear_combination (0/2)*hx)
  have a5 : a 5 = -(α*x^4) := pw_n x1 h.oa (by norm_num) (by norm_num) hα
    (by push_cast; linear_combination (1)*e33+(1)*e39+(-1)*e81+(-1)*e87+(-1)*e166+(1)*e262+(4/2)*hx)
  have a6 : a 6 = -(α*x^6) := pw_n x1 h.oa (by norm_num) (by norm_num) hα
    (by push_cast; linear_combination (2)*e33+(1)*e39+(-1)*e75+(-2)*e81+(-1)*e184+(-1)*e257+(1)*e268+(1)*e305+(6/2)*hx)
  have b0 : b 0 = β*x^0 := pw_p x1 h.ob (by norm_num) (by norm_num) hβ
    (by push_cast; linear_combination (0/2)*hx)
  have b1 : b 1 = β*x^2 := pw_p x1 h.ob (by norm_num) (by norm_num) hβ
    (by push_cast; linear_combination (1)*e9+(-1)*e51+(2/2)*hx)
  have b6 : b 6 = -(β*x^7) := pw_n x1 h.ob (by norm_num) (by norm_num) hβ
    (by push_cast; linear_combination (1)*e33+(3/2)*e39+(1)*e45+(-1/2)*e51+(-1/2)*e75+(-3/2)*e81+(-1)*e87+(1/2)*e226+(-1/2)*e232+(-1/2)*e299+(1/2)*e316+(7/2)*hx)
  have l0 : a 3*b 6+a 3*v+u = 0 := (k 190 (by decide +kernel)).2
  rw [a3,b6] at l0
  have l1 : a 5*b 0+a 5*v+u = 0 := (k 251 (by decide +kernel)).2
  rw [a5,b0] at l1
  have l2 : a 6*b 1+a 6*v+u = 0 := (k 305 (by decide +kernel)).2
  rw [a6,b1] at l2
  obtain ⟨y,hy,rfl⟩ : ∃ y : ℝ, 0 < y ∧ x = 1+y := ⟨x-1,by linarith,by ring⟩
  have d : α^2*β*(y^13 + 12*y^12 + 65*y^11 + 210*y^10 + 450*y^9 + 673*y^8 + 722*y^7 + 568*y^6 + 341*y^5 + 169*y^4 + 73*y^3 + 24*y^2 + 4*y) = 0 := by linear_combination ((-(α*(1+y)^4))-(-(α*(1+y)^6)))*l0+((-(α*(1+y)^6))-(-(α*(1+y)^0)))*l1+((-(α*(1+y)^0))-(-(α*(1+y)^4)))*l2
  have n : 0 < α^2*β*(y^13 + 12*y^12 + 65*y^11 + 210*y^10 + 450*y^9 + 673*y^8 + 722*y^7 + 568*y^6 + 341*y^5 + 169*y^4 + 73*y^3 + 24*y^2 + 4*y) := by positivity
  linarith
/-- The cells 220 361 442 are not on a line. -/
theorem x333_S2 : ExclK d333 s333_S2 := by
  intro a b c h F g
  refine finB_sound d333_right p333_right h F (w := 0x400000000400000000000000000010000000000000000000000000000) (fun u v _ _ k => ?_) g.1.1 g.1.2.1 (by decide +kernel)
  replace h : Mix 3 3 3 a b c := h
  have e16 : Real.log (a 0)+Real.log (b 2)+Real.log (c 2) = 0 := sol_lg h (g.2 16 (by decide +kernel))
  have e33 : Real.log (a 0)+Real.log (b 4)+Real.log (c 5) = 0 := sol_lg h (g.2 33 (by decide +kernel))
  have e39 : Real.log (a 0)+Real.log (b 5)+Real.log (c 4) = 0 := sol_lg h (g.2 39 (by decide +kernel))
  have e45 : Real.log (a 0)+Real.log (b 6)+Real.log (c 3) = 0 := sol_lg h (g.2 45 (by decide +kernel))
  have e58 : Real.log (a 1)+Real.log (b 1)+Real.log (c 2) = 0 := sol_lg h (g.2 58 (by decide +kernel))
  have e64 : Real.log (a 1)+Real.log (b 2)+Real.log (c 1) = 0 := sol_lg h (g.2 64 (by decide +kernel))
  have e81 : Real.log (a 1)+Real.log (b 4)+Real.log (c 4) = 0 := sol_lg h (g.2 81 (by decide +kernel))
  have e87 : Real.log (a 1)+Real.log (b 5)+Real.log (c 3) = 0 := sol_lg h (g.2 87 (by decide +kernel))
  have e106 : Real.log (a 2)+Real.log (b 1)+Real.log (c 1) = 0 := sol_lg h (g.2 106 (by decide +kernel))
  have e112 : Real.log (a 2)+Real.log (b 2)+Real.log (c 0) = 0 := sol_lg h (g.2 112 (by decide +kernel))
  have e124 : Real.log (a 2)+Real.log (b 3)+Real.log (c 5) = 0 := sol_lg h (g.2 124 (by decide +kernel))
  have e166 : Real.log (a 3)+Real.log (b 2)+Real.log (c 5) = 0 := sol_lg h (g.2 166 (by decide +kernel))
  have e184 : Real.log (a 3)+Real.log (b 5)+Real.log (c 2) = 0 := sol_lg h (g.2 184 (by decide +kernel))
  have e208 : Real.log (a 4)+Real.log (b 1)+Real.log (c 5) = 0 := sol_lg h (g.2 208 (by decide +kernel))
  have e214 : Real.log (a 4)+Real.log (b 2)+Real.log (c 4) = 0 := sol_lg h (g.2 214 (by decide +kernel))
  have e226 : Real.log (a 4)+Real.log (b 4)+Real.log (c 2) = 0 := sol_lg h (g.2 226 (by decide +kernel))
  have e232 : Real.log (a 4)+Real.log (b 5)+Real.log (c 1) = 0 := sol_lg h (g.2 232 (by decide +kernel))
  have e238 : Real.log (a 4)+Real.log (b 6)+Real.log (c 0) = 0 := sol_lg h (g.2 238 (by decide +kernel))
  have e304 : Real.log (a 6)+Real.log (b 1)+Real.log (c 3) = 0 := sol_lg h (g.2 304 (by decide +kernel))
  have e317 : Real.log (a 6)+Real.log (b 3)+Real.log (c 2) = 0 := sol_lg h (g.2 317 (by decide +kernel))
  obtain ⟨x,x1,hx⟩ := ratio_ex h 2 (by norm_num) (by norm_num)
  obtain ⟨α,ha,hα⟩ : ∃ α, 0 < α ∧ α = |a 3| := ⟨_,abs_pos.mpr (h.oa.ne (by norm_num)),rfl⟩
  obtain ⟨β,hb,hβ⟩ : ∃ β, 0 < β ∧ β = |b 3| := ⟨_,abs_pos.mpr (h.ob.ne (by norm_num)),rfl⟩
  have a2 : a 2 = α*x^5 := pw_p x1 h.oa (by norm_num) (by norm_num) hα
    (by push_cast; linear_combination (2)*e16+(1/2)*e39+(-3/2)*e58+(-1)*e64+(1)*e106+(-1/2)*e166+(-1/2)*e184+(1/2)*e208+(-1/2)*e214+(5/2)*hx)
  have a3 : a 3 = -(α*x^0) := pw_n x1 h.oa (by norm_num) (by norm_num) hα
    (by push_cast; linear_combination (0/2)*hx)
  have a4 : a 4 = -(α*x^2) := pw_n x1 h.oa (by norm_num) (by norm_num) hα
    (by push_cast; linear_combination (1)*e39+(-1)*e81+(-1)*e184+(1)*e226+(2/2)*hx)
  have b2 : b 2 = β*x^5 := pw_p x1 h.ob (by norm_num) (by norm_num) hβ
    (by push_cast; linear_combination (3/2)*e16+(1)*e39+(-1)*e58+(-1/2)*e81+(-1)*e87+(-1/2)*e214+(1/2)*e226+(1)*e304+(-1)*e317+(5/2)*hx)
  have b4 : b 4 = -(β*x^4) := pw_n x1 h.ob (by norm_num) (by norm_num) hβ
    (by push_cast; linear_combination (1)*e16+(1)*e33+(-1)*e58+(-1)*e64+(1)*e106+(-1)*e124+(4/2)*hx)
  have b6 : b 6 = -(β*x^8) := pw_n x1 h.ob (by norm_num) (by norm_num) hβ
    (by push_cast; linear_combination (1)*e33+(1)*e39+(2)*e45+(-1)*e64+(-1)*e81+(-2)*e87+(1)*e112+(-1)*e124+(1)*e232+(-1)*e238+(8/2)*hx)
  have l0 : a 2*b 2+a 2*v+u = 0 := (k 112 (by decide +kernel)).2
  rw [a2,b2] at l0
  have l1 : a 3*b 6+a 3*v+u = 0 := (k 190 (by decide +kernel)).2
  rw [a3,b6] at l1
  have l2 : a 4*b 4+a 4*v+u = 0 := (k 226 (by decide +kernel)).2
  rw [a4,b4] at l2
  obtain ⟨y,hy,rfl⟩ : ∃ y : ℝ, 0 < y ∧ x = 1+y := ⟨x-1,by linarith,by ring⟩
  have d : α^2*β*(y^13 + 12*y^12 + 65*y^11 + 211*y^10 + 460*y^9 + 717*y^8 + 834*y^7 + 749*y^6 + 531*y^5 + 295*y^4 + 121*y^3 + 32*y^2 + 4*y) = 0 := by linear_combination ((-(α*(1+y)^2))-(-(α*(1+y)^0)))*l0+((α*(1+y)^5)-(-(α*(1+y)^2)))*l1+((-(α*(1+y)^0))-(α*(1+y)^5))*l2
  have n : 0 < α^2*β*(y^13 + 12*y^12 + 65*y^11 + 211*y^10 + 460*y^9 + 717*y^8 + 834*y^7 + 749*y^6 + 531*y^5 + 295*y^4 + 121*y^3 + 32*y^2 + 4*y) := by positivity
  linarith
/-- The cells 136 243 361 are not on a line. -/
theorem x333_S3 : ExclK d333 s333_S3 := by
  intro a b c h F g
  refine finB_sound d333_right p333_right h F (w := 0x400000000000000200000000000010000000000000000000) (fun u v _ _ k => ?_) g.1.1 g.1.2.1 (by decide +kernel)
  replace h : Mix 3 3 3 a b c := h
  have e2 : Real.log (a 0)+Real.log (b 0)+Real.log (c 2) = 0 := sol_lg h (g.2 2 (by decide +kernel))
  have e8 : Real.log (a 0)+Real.log (b 1)+Real.log (c 1) = 0 := sol_lg h (g.2 8 (by decide +kernel))
  have e14 : Real.log (a 0)+Real.log (b 2)+Real.log (c 0) = 0 := sol_lg h (g.2 14 (by decide +kernel))
  have e33 : Real.log (a 0)+Real.log (b 4)+Real.log (c 5) = 0 := sol_lg h (g.2 33 (by decide +kernel))
  have e39 : Real.log (a 0)+Real.log (b 5)+Real.log (c 4) = 0 := sol_lg h (g.2 39 (by decide +kernel))
  have e45 : Real.log (a 0)+Real.log (b 6)+Real.log (c 3) = 0 := sol_lg h (g.2 45 (by decide +kernel))
  have e56 : Real.log (a 1)+Real.log (b 1)+Real.log (c 0) = 0 := sol_lg h (g.2 56 (by decide +kernel))
  have e76 : Real.log (a 1)+Real.log (b 3)+Real.log (c 6) = 0 := sol_lg h (g.2 76 (by decide +kernel))
  have e81 : Real.log (a 1)+Real.log (b 4)+Real.log (c 4) = 0 := sol_lg h (g.2 81 (by decide +kernel))
  have e87 : Real.log (a 1)+Real.log (b 5)+Real.log (c 3) = 0 := sol_lg h (g.2 87 (by decide +kernel))
  have e124 : Real.log (a 2)+Real.log (b 3)+Real.log (c 5) = 0 := sol_lg h (g.2 124 (by decide +kernel))
  have e129 : Real.log (a 2)+Real.log (b 4)+Real.log (c 3) = 0 := sol_lg h (g.2 129 (by decide +kernel))
  have e160 : Real.log (a 3)+Real.log (b 1)+Real.log (c 6) = 0 := sol_lg h (g.2 160 (by decide +kernel))
  have e166 : Real.log (a 3)+Real.log (b 2)+Real.log (c 5) = 0 := sol_lg h (g.2 166 (by decide +kernel))
  have e184 : Real.log (a 3)+Real.log (b 5)+Real.log (c 2) = 0 := sol_lg h (g.2 184 (by decide +kernel))
  have e190 : Real.log (a 3)+Real.log (b 6)+Real.log (c 1) = 0 := sol_lg h (g.2 190 (by decide +kernel))
  have e250 : Real.log (a 5)+Real.log (b 0)+Real.log (c 5) = 0 := sol_lg h (g.2 250 (by decide +kernel))
  have e262 : Real.log (a 5)+Real.log (b 2)+Real.log (c 3) = 0 := sol_lg h (g.2 262 (by decide +kernel))
  have e280 : Real.log (a 5)+Real.log (b 5)+Real.log (c 0) = 0 := sol_lg h (g.2 280 (by decide +kernel))
  obtain ⟨x,x1,hx⟩ := ratio_ex h 2 (by norm_num) (by norm_num)
  obtain ⟨α,ha,hα⟩ : ∃ α, 0 < α ∧ α = |a 3| := ⟨_,abs_pos.mpr (h.oa.ne (by norm_num)),rfl⟩
  obtain ⟨β,hb,hβ⟩ : ∃ β, 0 < β ∧ β = |b 3| := ⟨_,abs_pos.mpr (h.ob.ne (by norm_num)),rfl⟩
  have a1 : a 1 = α*x^5 := pw_p x1 h.oa (by norm_num) (by norm_num) hα
    (by push_cast; linear_combination (1)*e8+(1/2)*e14+(1)*e45+(-1)*e56+(-1/2)*e87+(-1)*e190+(-1/2)*e262+(1/2)*e280+(5/2)*hx)
  have a2 : a 2 = α*x^7 := pw_p x1 h.oa (by norm_num) (by norm_num) hα
    (by push_cast; linear_combination (1/2)*e2+(1/2)*e8+(1/2)*e33+(3/2)*e39+(1/2)*e45+(-1/2)*e56+(-3/2)*e81+(-3/2)*e87+(1)*e129+(-1/2)*e184+(-1/2)*e190+(-1/2)*e250+(1/2)*e280+(7/2)*hx)
  have a3 : a 3 = -(α*x^0) := pw_n x1 h.oa (by norm_num) (by norm_num) hα
    (by push_cast; linear_combination (0/2)*hx)
  have b3 : b 3 = -(β*x^0) := pw_n x1 h.ob (by norm_num) (by norm_num) hβ
    (by push_cast; linear_combination (0/2)*hx)
  have b4 : b 4 = -(β*x^4) := pw_n x1 h.ob (by norm_num) (by norm_num) hβ
    (by push_cast; linear_combination (1)*e14+(1)*e33+(-1)*e56+(-1)*e76+(1)*e160+(-1)*e166+(4/2)*hx)
  have b6 : b 6 = -(β*x^8) := pw_n x1 h.ob (by norm_num) (by norm_num) hβ
    (by push_cast; linear_combination (1)*e33+(2)*e39+(1)*e45+(-2)*e81+(-2)*e87+(-1)*e124+(1)*e129+(8/2)*hx)
  have l0 : a 1*b 3+a 1*v+u = 0 := (k 76 (by decide +kernel)).2
  rw [a1,b3] at l0
  have l1 : a 2*b 4+a 2*v+u = 0 := (k 129 (by decide +kernel)).2
  rw [a2,b4] at l1
  have l2 : a 3*b 6+a 3*v+u = 0 := (k 190 (by decide +kernel)).2
  rw [a3,b6] at l2
  obtain ⟨y,hy,rfl⟩ : ∃ y : ℝ, 0 < y ∧ x = 1+y := ⟨x-1,by linarith,by ring⟩
  have d : α^2*β*(y^16 + 15*y^15 + 105*y^14 + 456*y^13 + 1377*y^12 + 3070*y^11 + 5236*y^10 + 6985*y^9 + 7392*y^8 + 6259*y^7 + 4257*y^6 + 2321*y^5 + 1000*y^4 + 326*y^3 + 72*y^2 + 8*y) = 0 := by linear_combination ((α*(1+y)^7)-(-(α*(1+y)^0)))*l0+((-(α*(1+y)^0))-(α*(1+y)^5))*l1+((α*(1+y)^5)-(α*(1+y)^7))*l2
  have n : 0 < α^2*β*(y^16 + 15*y^15 + 105*y^14 + 456*y^13 + 1377*y^12 + 3070*y^11 + 5236*y^10 + 6985*y^9 + 7392*y^8 + 6259*y^7 + 4257*y^6 + 2321*y^5 + 1000*y^4 + 326*y^3 + 72*y^2 + 8*y) := by positivity
  linarith
/-- The cells 120 361 442 are not on a line. -/
theorem x333_S4 : ExclK d333 s333_S4 := by
  intro a b c h F g
  refine finB_sound d333_right p333_right h F (w := 0x400000000400000000000000000000000000000008000000000000000) (fun u v _ _ k => ?_) g.1.1 g.1.2.1 (by decide +kernel)
  replace h : Mix 3 3 3 a b c := h
  have e16 : Real.log (a 0)+Real.log (b 2)+Real.log (c 2) = 0 := sol_lg h (g.2 16 (by decide +kernel))
  have e34 : Real.log (a 0)+Real.log (b 4)+Real.log (c 6) = 0 := sol_lg h (g.2 34 (by decide +kernel))
  have e40 : Real.log (a 0)+Real.log (b 5)+Real.log (c 5) = 0 := sol_lg h (g.2 40 (by decide +kernel))
  have e46 : Real.log (a 0)+Real.log (b 6)+Real.log (c 4) = 0 := sol_lg h (g.2 46 (by decide +kernel))
  have e51 : Real.log (a 1)+Real.log (b 0)+Real.log (c 2) = 0 := sol_lg h (g.2 51 (by decide +kernel))
  have e63 : Real.log (a 1)+Real.log (b 2)+Real.log (c 0) = 0 := sol_lg h (g.2 63 (by decide +kernel))
  have e81 : Real.log (a 1)+Real.log (b 4)+Real.log (c 4) = 0 := sol_lg h (g.2 81 (by decide +kernel))
  have e166 : Real.log (a 3)+Real.log (b 2)+Real.log (c 5) = 0 := sol_lg h (g.2 166 (by decide +kernel))
  have e184 : Real.log (a 3)+Real.log (b 5)+Real.log (c 2) = 0 := sol_lg h (g.2 184 (by decide +kernel))
  have e202 : Real.log (a 4)+Real.log (b 0)+Real.log (c 6) = 0 := sol_lg h (g.2 202 (by decide +kernel))
  have e214 : Real.log (a 4)+Real.log (b 2)+Real.log (c 4) = 0 := sol_lg h (g.2 214 (by decide +kernel))
  have e226 : Real.log (a 4)+Real.log (b 4)+Real.log (c 2) = 0 := sol_lg h (g.2 226 (by decide +kernel))
  have e238 : Real.log (a 4)+Real.log (b 6)+Real.log (c 0) = 0 := sol_lg h (g.2 238 (by decide +kernel))
  obtain ⟨x,x1,hx⟩ := ratio_ex h 2 (by norm_num) (by norm_num)
  obtain ⟨α,ha,hα⟩ : ∃ α, 0 < α ∧ α = |a 0| := ⟨_,abs_pos.mpr (h.oa.ne (by norm_num)),rfl⟩
  obtain ⟨β,hb,hβ⟩ : ∃ β, 0 < β ∧ β = |b 0| := ⟨_,abs_pos.mpr (h.ob.ne (by norm_num)),rfl⟩
  have a1 : a 1 = α*x^2 := pw_p x1 h.oa (by norm_num) (by norm_num) hα
    (by push_cast; linear_combination (2/2)*hx)
  have a3 : a 3 = -(α*x^0) := pw_n x1 h.oa (by norm_num) (by norm_num) hα
    (by push_cast; linear_combination (-1/2)*e16+(-1/2)*e40+(1/2)*e166+(1/2)*e184+(0/2)*hx)
  have a4 : a 4 = -(α*x^1) := pw_n x1 h.oa (by norm_num) (by norm_num) hα
    (by push_cast; linear_combination (-1/2)*e46+(-1/2)*e63+(1/2)*e214+(1/2)*e238+(1/2)*hx)
  have b2 : b 2 = β*x^2 := pw_p x1 h.ob (by norm_num) (by norm_num) hβ
    (by push_cast; linear_combination (1)*e16+(-1)*e51+(2/2)*hx)
  have b4 : b 4 = -(β*x^1) := pw_n x1 h.ob (by norm_num) (by norm_num) hβ
    (by push_cast; linear_combination (1/2)*e34+(-1/2)*e51+(-1/2)*e202+(1/2)*e226+(1/2)*hx)
  have b6 : b 6 = -(β*x^3) := pw_n x1 h.ob (by norm_num) (by norm_num) hβ
    (by push_cast; linear_combination (1/2)*e34+(1)*e46+(-1/2)*e51+(-1)*e81+(-1/2)*e202+(1/2)*e226+(3/2)*hx)
  have l0 : a 1*b 2+a 1*v+u = 0 := (k 63 (by decide +kernel)).2
  rw [a1,b2] at l0
  have l1 : a 3*b 6+a 3*v+u = 0 := (k 190 (by decide +kernel)).2
  rw [a3,b6] at l1
  have l2 : a 4*b 4+a 4*v+u = 0 := (k 226 (by decide +kernel)).2
  rw [a4,b4] at l2
  obtain ⟨y,hy,rfl⟩ : ∃ y : ℝ, 0 < y ∧ x = 1+y := ⟨x-1,by linarith,by ring⟩
  have d : α^2*β*(y^4 + 4*y^3 + 5*y^2 + 2*y) = 0 := by linear_combination ((-(α*(1+y)^1))-(-(α*(1+y)^0)))*l0+((α*(1+y)^2)-(-(α*(1+y)^1)))*l1+((-(α*(1+y)^0))-(α*(1+y)^2))*l2
  have n : 0 < α^2*β*(y^4 + 4*y^3 + 5*y^2 + 2*y) := by positivity
  linarith
/-- The cells 136 243 361 are not on a line. -/
theorem x333_S5 : ExclK d333 s333_S5 := by
  intro a b c h F g
  refine finB_sound d333_right p333_right h F (w := 0x400000000000000200000000000010000000000000000000) (fun u v _ _ k => ?_) g.1.1 g.1.2.1 (by decide +kernel)
  replace h : Mix 3 3 3 a b c := h
  have e16 : Real.log (a 0)+Real.log (b 2)+Real.log (c 2) = 0 := sol_lg h (g.2 16 (by decide +kernel))
  have e34 : Real.log (a 0)+Real.log (b 4)+Real.log (c 6) = 0 := sol_lg h (g.2 34 (by decide +kernel))
  have e40 : Real.log (a 0)+Real.log (b 5)+Real.log (c 5) = 0 := sol_lg h (g.2 40 (by decide +kernel))
  have e46 : Real.log (a 0)+Real.log (b 6)+Real.log (c 4) = 0 := sol_lg h (g.2 46 (by decide +kernel))
  have e51 : Real.log (a 1)+Real.log (b 0)+Real.log (c 2) = 0 := sol_lg h (g.2 51 (by decide +kernel))
  have e57 : Real.log (a 1)+Real.log (b 1)+Real.log (c 1) = 0 := sol_lg h (g.2 57 (by decide +kernel))
  have e63 : Real.log (a 1)+Real.log (b 2)+Real.log (c 0) = 0 := sol_lg h (g.2 63 (by decide +kernel))
  have e76 : Real.log (a 1)+Real.log (b 3)+Real.log (c 6) = 0 := sol_lg h (g.2 76 (by decide +kernel))
  have e81 : Real.log (a 1)+Real.log (b 4)+Real.log (c 4) = 0 := sol_lg h (g.2 81 (by decide +kernel))
  have e99 : Real.log (a 2)+Real.log (b 0)+Real.log (c 1) = 0 := sol_lg h (g.2 99 (by decide +kernel))
  have e105 : Real.log (a 2)+Real.log (b 1)+Real.log (c 0) = 0 := sol_lg h (g.2 105 (by decide +kernel))
  have e166 : Real.log (a 3)+Real.log (b 2)+Real.log (c 5) = 0 := sol_lg h (g.2 166 (by decide +kernel))
  have e184 : Real.log (a 3)+Real.log (b 5)+Real.log (c 2) = 0 := sol_lg h (g.2 184 (by decide +kernel))
  obtain ⟨x,x1,hx⟩ := ratio_ex h 2 (by norm_num) (by norm_num)
  obtain ⟨α,ha,hα⟩ : ∃ α, 0 < α ∧ α = |a 0| := ⟨_,abs_pos.mpr (h.oa.ne (by norm_num)),rfl⟩
  obtain ⟨β,hb,hβ⟩ : ∃ β, 0 < β ∧ β = |b 3| := ⟨_,abs_pos.mpr (h.ob.ne (by norm_num)),rfl⟩
  have a1 : a 1 = α*x^2 := pw_p x1 h.oa (by norm_num) (by norm_num) hα
    (by push_cast; linear_combination (2/2)*hx)
  have a2 : a 2 = α*x^3 := pw_p x1 h.oa (by norm_num) (by norm_num) hα
    (by push_cast; linear_combination (1/2)*e16+(-1/2)*e51+(-1/2)*e57+(-1/2)*e63+(1/2)*e99+(1/2)*e105+(3/2)*hx)
  have a3 : a 3 = -(α*x^0) := pw_n x1 h.oa (by norm_num) (by norm_num) hα
    (by push_cast; linear_combination (-1/2)*e16+(-1/2)*e40+(1/2)*e166+(1/2)*e184+(0/2)*hx)
  have b3 : b 3 = -(β*x^0) := pw_n x1 h.ob (by norm_num) (by norm_num) hβ
    (by push_cast; linear_combination (0/2)*hx)
  have b4 : b 4 = -(β*x^2) := pw_n x1 h.ob (by norm_num) (by norm_num) hβ
    (by push_cast; linear_combination (1)*e34+(-1)*e76+(2/2)*hx)
  have b6 : b 6 = -(β*x^4) := pw_n x1 h.ob (by norm_num) (by norm_num) hβ
    (by push_cast; linear_combination (1)*e34+(1)*e46+(-1)*e76+(-1)*e81+(4/2)*hx)
  have l0 : a 1*b 3+a 1*v+u = 0 := (k 76 (by decide +kernel)).2
  rw [a1,b3] at l0
  have l1 : a 2*b 4+a 2*v+u = 0 := (k 129 (by decide +kernel)).2
  rw [a2,b4] at l1
  have l2 : a 3*b 6+a 3*v+u = 0 := (k 190 (by decide +kernel)).2
  rw [a3,b6] at l2
  obtain ⟨y,hy,rfl⟩ : ∃ y : ℝ, 0 < y ∧ x = 1+y := ⟨x-1,by linarith,by ring⟩
  have d : α^2*β*(y^6 + 6*y^5 + 15*y^4 + 20*y^3 + 14*y^2 + 4*y) = 0 := by linear_combination ((α*(1+y)^3)-(-(α*(1+y)^0)))*l0+((-(α*(1+y)^0))-(α*(1+y)^2))*l1+((α*(1+y)^2)-(α*(1+y)^3))*l2
  have n : 0 < α^2*β*(y^6 + 6*y^5 + 15*y^4 + 20*y^3 + 14*y^2 + 4*y) := by positivity
  linarith
/-- The cells 136 201 424 613 are not on a line. -/
theorem x333_S6 : ExclK d333 s333_S6 := by
  intro a b c h F g
  refine finB_sound d333_right p333_right h F (w := 0x10000000000000000000000400000000000000000000000000008000010000000000000000000) (fun u v _ _ k => ?_) g.1.1 g.1.2.1 (by decide +kernel)
  replace h : Mix 3 3 3 a b c := h
  have e16 : Real.log (a 0)+Real.log (b 2)+Real.log (c 2) = 0 := sol_lg h (g.2 16 (by decide +kernel))
  have e41 : Real.log (a 0)+Real.log (b 5)+Real.log (c 6) = 0 := sol_lg h (g.2 41 (by decide +kernel))
  have e51 : Real.log (a 1)+Real.log (b 0)+Real.log (c 2) = 0 := sol_lg h (g.2 51 (by decide +kernel))
  have e57 : Real.log (a 1)+Real.log (b 1)+Real.log (c 1) = 0 := sol_lg h (g.2 57 (by decide +kernel))
  have e76 : Real.log (a 1)+Real.log (b 3)+Real.log (c 6) = 0 := sol_lg h (g.2 76 (by decide +kernel))
  have e82 : Real.log (a 1)+Real.log (b 4)+Real.log (c 5) = 0 := sol_lg h (g.2 82 (by decide +kernel))
  have e88 : Real.log (a 1)+Real.log (b 5)+Real.log (c 4) = 0 := sol_lg h (g.2 88 (by decide +kernel))
  have e94 : Real.log (a 1)+Real.log (b 6)+Real.log (c 3) = 0 := sol_lg h (g.2 94 (by decide +kernel))
  have e105 : Real.log (a 2)+Real.log (b 1)+Real.log (c 0) = 0 := sol_lg h (g.2 105 (by decide +kernel))
  have e124 : Real.log (a 2)+Real.log (b 3)+Real.log (c 5) = 0 := sol_lg h (g.2 124 (by decide +kernel))
  have e130 : Real.log (a 2)+Real.log (b 4)+Real.log (c 4) = 0 := sol_lg h (g.2 130 (by decide +kernel))
  have e136 : Real.log (a 2)+Real.log (b 5)+Real.log (c 3) = 0 := sol_lg h (g.2 136 (by decide +kernel))
  have e160 : Real.log (a 3)+Real.log (b 1)+Real.log (c 6) = 0 := sol_lg h (g.2 160 (by decide +kernel))
  have e184 : Real.log (a 3)+Real.log (b 5)+Real.log (c 2) = 0 := sol_lg h (g.2 184 (by decide +kernel))
  have e190 : Real.log (a 3)+Real.log (b 6)+Real.log (c 1) = 0 := sol_lg h (g.2 190 (by decide +kernel))
  have e202 : Real.log (a 4)+Real.log (b 0)+Real.log (c 6) = 0 := sol_lg h (g.2 202 (by decide +kernel))
  have e208 : Real.log (a 4)+Real.log (b 1)+Real.log (c 5) = 0 := sol_lg h (g.2 208 (by decide +kernel))
  have e214 : Real.log (a 4)+Real.log (b 2)+Real.log (c 4) = 0 := sol_lg h (g.2 214 (by decide +kernel))
  have e226 : Real.log (a 4)+Real.log (b 4)+Real.log (c 2) = 0 := sol_lg h (g.2 226 (by decide +kernel))
  have e232 : Real.log (a 4)+Real.log (b 5)+Real.log (c 1) = 0 := sol_lg h (g.2 232 (by decide +kernel))
  have e250 : Real.log (a 5)+Real.log (b 0)+Real.log (c 5) = 0 := sol_lg h (g.2 250 (by decide +kernel))
  have e262 : Real.log (a 5)+Real.log (b 2)+Real.log (c 3) = 0 := sol_lg h (g.2 262 (by decide +kernel))
  have e268 : Real.log (a 5)+Real.log (b 3)+Real.log (c 2) = 0 := sol_lg h (g.2 268 (by decide +kernel))
  have e274 : Real.log (a 5)+Real.log (b 4)+Real.log (c 1) = 0 := sol_lg h (g.2 274 (by decide +kernel))
  have e280 : Real.log (a 5)+Real.log (b 5)+Real.log (c 0) = 0 := sol_lg h (g.2 280 (by decide +kernel))
  have e298 : Real.log (a 6)+Real.log (b 0)+Real.log (c 4) = 0 := sol_lg h (g.2 298 (by decide +kernel))
  have e304 : Real.log (a 6)+Real.log (b 1)+Real.log (c 3) = 0 := sol_lg h (g.2 304 (by decide +kernel))
  have e316 : Real.log (a 6)+Real.log (b 3)+Real.log (c 1) = 0 := sol_lg h (g.2 316 (by decide +kernel))
  have e322 : Real.log (a 6)+Real.log (b 4)+Real.log (c 0) = 0 := sol_lg h (g.2 322 (by decide +kernel))
  obtain ⟨x,x1,hx⟩ := ratio_ex h 4 (by norm_num) (by norm_num)
  obtain ⟨α,ha,hα⟩ : ∃ α, 0 < α ∧ α = |a 0| := ⟨_,abs_pos.mpr (h.oa.ne (by norm_num)),rfl⟩
  obtain ⟨β,hb,hβ⟩ : ∃ β, 0 < β ∧ β = |b 3| := ⟨_,abs_pos.mpr (h.ob.ne (by norm_num)),rfl⟩
  have a1 : a 1 = α*x^4 := pw_p x1 h.oa (by norm_num) (by norm_num) hα
    (by push_cast; linear_combination (4/4)*hx)
  have a2 : a 2 = α*x^6 := pw_p x1 h.oa (by norm_num) (by norm_num) hα
    (by push_cast; linear_combination (1/2)*e41+(-1/2)*e76+(-1/2)*e82+(-1/2)*e88+(1/2)*e124+(1/2)*e130+(6/4)*hx)
  have a4 : a 4 = -(α*x^3) := pw_n x1 h.oa (by norm_num) (by norm_num) hα
    (by push_cast; linear_combination (-1/4)*e16+(-1/4)*e51+(-1/4)*e76+(-1/4)*e82+(1/4)*e124+(-1/4)*e130+(1/4)*e202+(1/4)*e214+(1/2)*e226+(3/4)*hx)
  have a6 : a 6 = -(α*x^7) := pw_n x1 h.oa (by norm_num) (by norm_num) hα
    (by push_cast; linear_combination (3/4)*e41+(-1/4)*e51+(-1/4)*e57+(-3/4)*e76+(-1/2)*e88+(1/4)*e208+(-1/4)*e232+(-1/4)*e250+(1/4)*e268+(1/2)*e298+(1/2)*e316+(7/4)*hx)
  have b0 : b 0 = β*x^1 := pw_p x1 h.ob (by norm_num) (by norm_num) hβ
    (by push_cast; linear_combination (1/4)*e41+(1/2)*e51+(-3/4)*e76+(1/2)*e202+(-1/4)*e226+(-1/4)*e232+(-1/4)*e268+(1/4)*e274+(1/4)*hx)
  have b1 : b 1 = β*x^3 := pw_p x1 h.ob (by norm_num) (by norm_num) hβ
    (by push_cast; linear_combination (3/4)*e41+(-3/4)*e76+(1/2)*e105+(-1/2)*e136+(1/4)*e274+(-1/4)*e280+(1/2)*e304+(-1/4)*e316+(-1/4)*e322+(3/4)*hx)
  have b2 : b 2 = β*x^5 := pw_p x1 h.ob (by norm_num) (by norm_num) hβ
    (by push_cast; linear_combination (3/4)*e16+(1/2)*e41+(-1/4)*e57+(-3/4)*e76+(-1/4)*e94+(1/4)*e160+(-1/2)*e184+(1/4)*e190+(1/4)*e262+(-1/4)*e268+(5/4)*hx)
  have b3 : b 3 = -(β*x^0) := pw_n x1 h.ob (by norm_num) (by norm_num) hβ
    (by push_cast; linear_combination (0/4)*hx)
  have l0 : a 1*b 3+a 1*v+u = 0 := (k 76 (by decide +kernel)).2
  rw [a1,b3] at l0
  have l1 : a 2*b 0+a 2*v+u = 0 := (k 99 (by decide +kernel)).2
  rw [a2,b0] at l1
  have l2 : a 4*b 2+a 4*v+u = 0 := (k 214 (by decide +kernel)).2
  rw [a4,b2] at l2
  have l3 : a 6*b 1+a 6*v+u = 0 := (k 304 (by decide +kernel)).2
  rw [a6,b1] at l3
  obtain ⟨y,hy,rfl⟩ : ∃ y : ℝ, 0 < y ∧ x = 1+y := ⟨x-1,by linarith,by ring⟩
  have d0 : α^2*β*(y^14 + 15*y^13 + 104*y^12 + 443*y^11 + 1299*y^10 + 2782*y^9 + 4500*y^8 + 5598*y^7 + 5391*y^6 + 4003*y^5 + 2256*y^4 + 935*y^3 + 269*y^2 + 48*y + 4)*(y^2 + y - 1) = 0 := by linear_combination ((α*(1+y)^6)-(-(α*(1+y)^7)))*l0+((-(α*(1+y)^7))-(α*(1+y)^4))*l1+((α*(1+y)^4)-(α*(1+y)^6))*l3
  have f0 := (mul_eq_zero.mp d0).resolve_left (by positivity)
  have d1 : α^2*β*(y^12 + 12*y^11 + 65*y^10 + 211*y^9 + 459*y^8 + 707*y^7 + 791*y^6 + 645*y^5 + 376*y^4 + 149*y^3 + 36*y^2 + 4*y)*(y^3 + 2*y^2 + y - 1) = 0 := by linear_combination ((-(α*(1+y)^3))-(-(α*(1+y)^7)))*l0+((-(α*(1+y)^7))-(α*(1+y)^4))*l2+((α*(1+y)^4)-(-(α*(1+y)^3)))*l3
  have f1 := (mul_eq_zero.mp d1).resolve_left (by positivity)
  have : (1 : ℝ) = 0 := by linear_combination (-y^2 - 2*y - 2)*f0+(y + 1)*f1
  exact one_ne_zero this
/-- The cells 325 406 650 are not on a line. -/
theorem x333_S7 : ExclK d333 s333_S7 := by
  intro a b c h F g
  refine finB_sound d333_right p333_right h F (w := 0x20000000000000000000000000000000400000000400000000000000000000000000000000000000000) (fun u v _ _ k => ?_) g.1.1 g.1.2.1 (by decide +kernel)
  replace h : Mix 3 3 3 a b c := h
  have e16 : Real.log (a 0)+Real.log (b 2)+Real.log (c 2) = 0 := sol_lg h (g.2 16 (by decide +kernel))
  have e41 : Real.log (a 0)+Real.log (b 5)+Real.log (c 6) = 0 := sol_lg h (g.2 41 (by decide +kernel))
  have e47 : Real.log (a 0)+Real.log (b 6)+Real.log (c 5) = 0 := sol_lg h (g.2 47 (by decide +kernel))
  have e51 : Real.log (a 1)+Real.log (b 0)+Real.log (c 2) = 0 := sol_lg h (g.2 51 (by decide +kernel))
  have e57 : Real.log (a 1)+Real.log (b 1)+Real.log (c 1) = 0 := sol_lg h (g.2 57 (by decide +kernel))
  have e76 : Real.log (a 1)+Real.log (b 3)+Real.log (c 6) = 0 := sol_lg h (g.2 76 (by decide +kernel))
  have e82 : Real.log (a 1)+Real.log (b 4)+Real.log (c 5) = 0 := sol_lg h (g.2 82 (by decide +kernel))
  have e88 : Real.log (a 1)+Real.log (b 5)+Real.log (c 4) = 0 := sol_lg h (g.2 88 (by decide +kernel))
  have e94 : Real.log (a 1)+Real.log (b 6)+Real.log (c 3) = 0 := sol_lg h (g.2 94 (by decide +kernel))
  have e99 : Real.log (a 2)+Real.log (b 0)+Real.log (c 1) = 0 := sol_lg h (g.2 99 (by decide +kernel))
  have e124 : Real.log (a 2)+Real.log (b 3)+Real.log (c 5) = 0 := sol_lg h (g.2 124 (by decide +kernel))
  have e130 : Real.log (a 2)+Real.log (b 4)+Real.log (c 4) = 0 := sol_lg h (g.2 130 (by decide +kernel))
  have e160 : Real.log (a 3)+Real.log (b 1)+Real.log (c 6) = 0 := sol_lg h (g.2 160 (by decide +kernel))
  have e166 : Real.log (a 3)+Real.log (b 2)+Real.log (c 5) = 0 := sol_lg h (g.2 166 (by decide +kernel))
  have e184 : Real.log (a 3)+Real.log (b 5)+Real.log (c 2) = 0 := sol_lg h (g.2 184 (by decide +kernel))
  have e190 : Real.log (a 3)+Real.log (b 6)+Real.log (c 1) = 0 := sol_lg h (g.2 190 (by decide +kernel))
  have e202 : Real.log (a 4)+Real.log (b 0)+Real.log (c 6) = 0 := sol_lg h (g.2 202 (by decide +kernel))
  have e208 : Real.log (a 4)+Real.log (b 1)+Real.log (c 5) = 0 := sol_lg h (g.2 208 (by decide +kernel))
  have e214 : Real.log (a 4)+Real.log (b 2)+Real.log (c 4) = 0 := sol_lg h (g.2 214 (by decide +kernel))
  have e226 : Real.log (a 4)+Real.log (b 4)+Real.log (c 2) = 0 := sol_lg h (g.2 226 (by decide +kernel))
  have e250 : Real.log (a 5)+Real.log (b 0)+Real.log (c 5) = 0 := sol_lg h (g.2 250 (by decide +kernel))
  have e256 : Real.log (a 5)+Real.log (b 1)+Real.log (c 4) = 0 := sol_lg h (g.2 256 (by decide +kernel))
  have e262 : Real.log (a 5)+Real.log (b 2)+Real.log (c 3) = 0 := sol_lg h (g.2 262 (by decide +kernel))
  have e268 : Real.log (a 5)+Real.log (b 3)+Real.log (c 2) = 0 := sol_lg h (g.2 268 (by decide +kernel))
  have e274 : Real.log (a 5)+Real.log (b 4)+Real.log (c 1) = 0 := sol_lg h (g.2 274 (by decide +kernel))
  have e287 : Real.log (a 5)+Real.log (b 6)+Real.log (c 0) = 0 := sol_lg h (g.2 287 (by decide +kernel))
  have e298 : Real.log (a 6)+Real.log (b 0)+Real.log (c 4) = 0 := sol_lg h (g.2 298 (by decide +kernel))
  have e304 : Real.log (a 6)+Real.log (b 1)+Real.log (c 3) = 0 := sol_lg h (g.2 304 (by decide +kernel))
  have e316 : Real.log (a 6)+Real.log (b 3)+Real.log (c 1) = 0 := sol_lg h (g.2 316 (by decide +kernel))
  have e329 : Real.log (a 6)+Real.log (b 5)+Real.log (c 0) = 0 := sol_lg h (g.2 329 (by decide +kernel))
  obtain ⟨x,x1,hx⟩ := ratio_ex h 4 (by norm_num) (by norm_num)
  obtain ⟨α,ha,hα⟩ : ∃ α, 0 < α ∧ α = |a 0| := ⟨_,abs_pos.mpr (h.oa.ne (by norm_num)),rfl⟩
  obtain ⟨β,hb,hβ⟩ : ∃ β, 0 < β ∧ β = |b 3| := ⟨_,abs_pos.mpr (h.ob.ne (by norm_num)),rfl⟩
  have a3 : a 3 = -(α*x^1) := pw_n x1 h.oa (by norm_num) (by norm_num) hα
    (by push_cast; linear_combination (-1/4)*e16+(-1/2)*e47+(-1/4)*e57+(1/2)*e166+(1/2)*e190+(-1/4)*e262+(1/4)*e268+(1/4)*e304+(-1/4)*e316+(1/4)*hx)
  have a4 : a 4 = -(α*x^3) := pw_n x1 h.oa (by norm_num) (by norm_num) hα
    (by push_cast; linear_combination (-1/4)*e16+(-1/4)*e51+(-1/2)*e82+(1/4)*e208+(1/4)*e214+(1/2)*e226+(1/4)*e250+(-1/4)*e256+(3/4)*hx)
  have a6 : a 6 = -(α*x^7) := pw_n x1 h.oa (by norm_num) (by norm_num) hα
    (by push_cast; linear_combination (3/4)*e47+(-1/2)*e57+(-1/4)*e82+(-1)*e94+(-1/4)*e160+(1/4)*e190+(1/4)*e202+(-1/4)*e208+(-1/4)*e250+(1/4)*e274+(1)*e304+(7/4)*hx)
  have b0 : b 0 = β*x^1 := pw_p x1 h.ob (by norm_num) (by norm_num) hβ
    (by push_cast; linear_combination (1/4)*e47+(-1/4)*e88+(1/2)*e99+(-1/2)*e124+(1/4)*e250+(-1/4)*e287+(1/4)*e298+(-1/2)*e316+(1/4)*e329+(1/4)*hx)
  have b2 : b 2 = β*x^5 := pw_p x1 h.ob (by norm_num) (by norm_num) hβ
    (by push_cast; linear_combination (1/2)*e16+(3/4)*e41+(-3/4)*e76+(-1/2)*e88+(-1/4)*e124+(1/4)*e130+(1/4)*e166+(-1/4)*e184+(1/4)*e214+(-1/4)*e226+(5/4)*hx)
  have b5 : b 5 = -(β*x^4) := pw_n x1 h.ob (by norm_num) (by norm_num) hβ
    (by push_cast; linear_combination (1)*e41+(-1)*e76+(4/4)*hx)
  have l0 : a 3*b 2+a 3*v+u = 0 := (k 166 (by decide +kernel)).2
  rw [a3,b2] at l0
  have l1 : a 4*b 0+a 4*v+u = 0 := (k 202 (by decide +kernel)).2
  rw [a4,b0] at l1
  have l2 : a 6*b 5+a 6*v+u = 0 := (k 329 (by decide +kernel)).2
  rw [a6,b5] at l2
  obtain ⟨y,hy,rfl⟩ : ∃ y : ℝ, 0 < y ∧ x = 1+y := ⟨x-1,by linarith,by ring⟩
  have d : α^2*β*(y^14 + 13*y^13 + 77*y^12 + 275*y^11 + 660*y^10 + 1123*y^9 + 1395*y^8 + 1290*y^7 + 909*y^6 + 510*y^5 + 242*y^4 + 97*y^3 + 28*y^2 + 4*y) = 0 := by linear_combination ((-(α*(1+y)^3))-(-(α*(1+y)^7)))*l0+((-(α*(1+y)^7))-(-(α*(1+y)^1)))*l1+((-(α*(1+y)^1))-(-(α*(1+y)^3)))*l2
  have n : 0 < α^2*β*(y^14 + 13*y^13 + 77*y^12 + 275*y^11 + 660*y^10 + 1123*y^9 + 1395*y^8 + 1290*y^7 + 909*y^6 + 510*y^5 + 242*y^4 + 97*y^3 + 28*y^2 + 4*y) := by positivity
  linarith
/-- The cells 065 532 640 are not on a line. -/
theorem x333_S8 : ExclK d333 s333_S8 := by
  intro a b c h F g
  refine finB_sound d333_right p333_right h F (w := 0x400000000000010000000000000000000000000000000000000000000000000000000800000000000) (fun u v _ _ k => ?_) g.1.1 g.1.2.1 (by decide +kernel)
  replace h : Mix 3 3 3 a b c := h
  have e41 : Real.log (a 0)+Real.log (b 5)+Real.log (c 6) = 0 := sol_lg h (g.2 41 (by decide +kernel))
  have e47 : Real.log (a 0)+Real.log (b 6)+Real.log (c 5) = 0 := sol_lg h (g.2 47 (by decide +kernel))
  have e57 : Real.log (a 1)+Real.log (b 1)+Real.log (c 1) = 0 := sol_lg h (g.2 57 (by decide +kernel))
  have e63 : Real.log (a 1)+Real.log (b 2)+Real.log (c 0) = 0 := sol_lg h (g.2 63 (by decide +kernel))
  have e76 : Real.log (a 1)+Real.log (b 3)+Real.log (c 6) = 0 := sol_lg h (g.2 76 (by decide +kernel))
  have e82 : Real.log (a 1)+Real.log (b 4)+Real.log (c 5) = 0 := sol_lg h (g.2 82 (by decide +kernel))
  have e88 : Real.log (a 1)+Real.log (b 5)+Real.log (c 4) = 0 := sol_lg h (g.2 88 (by decide +kernel))
  have e94 : Real.log (a 1)+Real.log (b 6)+Real.log (c 3) = 0 := sol_lg h (g.2 94 (by decide +kernel))
  have e100 : Real.log (a 2)+Real.log (b 0)+Real.log (c 2) = 0 := sol_lg h (g.2 100 (by decide +kernel))
  have e105 : Real.log (a 2)+Real.log (b 1)+Real.log (c 0) = 0 := sol_lg h (g.2 105 (by decide +kernel))
  have e124 : Real.log (a 2)+Real.log (b 3)+Real.log (c 5) = 0 := sol_lg h (g.2 124 (by decide +kernel))
  have e130 : Real.log (a 2)+Real.log (b 4)+Real.log (c 4) = 0 := sol_lg h (g.2 130 (by decide +kernel))
  have e160 : Real.log (a 3)+Real.log (b 1)+Real.log (c 6) = 0 := sol_lg h (g.2 160 (by decide +kernel))
  have e190 : Real.log (a 3)+Real.log (b 6)+Real.log (c 1) = 0 := sol_lg h (g.2 190 (by decide +kernel))
  have e208 : Real.log (a 4)+Real.log (b 1)+Real.log (c 5) = 0 := sol_lg h (g.2 208 (by decide +kernel))
  have e232 : Real.log (a 4)+Real.log (b 5)+Real.log (c 1) = 0 := sol_lg h (g.2 232 (by decide +kernel))
  have e238 : Real.log (a 4)+Real.log (b 6)+Real.log (c 0) = 0 := sol_lg h (g.2 238 (by decide +kernel))
  have e251 : Real.log (a 5)+Real.log (b 0)+Real.log (c 6) = 0 := sol_lg h (g.2 251 (by decide +kernel))
  have e256 : Real.log (a 5)+Real.log (b 1)+Real.log (c 4) = 0 := sol_lg h (g.2 256 (by decide +kernel))
  have e262 : Real.log (a 5)+Real.log (b 2)+Real.log (c 3) = 0 := sol_lg h (g.2 262 (by decide +kernel))
  have e268 : Real.log (a 5)+Real.log (b 3)+Real.log (c 2) = 0 := sol_lg h (g.2 268 (by decide +kernel))
  have e274 : Real.log (a 5)+Real.log (b 4)+Real.log (c 1) = 0 := sol_lg h (g.2 274 (by decide +kernel))
  have e280 : Real.log (a 5)+Real.log (b 5)+Real.log (c 0) = 0 := sol_lg h (g.2 280 (by decide +kernel))
  have e299 : Real.log (a 6)+Real.log (b 0)+Real.log (c 5) = 0 := sol_lg h (g.2 299 (by decide +kernel))
  have e304 : Real.log (a 6)+Real.log (b 1)+Real.log (c 3) = 0 := sol_lg h (g.2 304 (by decide +kernel))
  have e316 : Real.log (a 6)+Real.log (b 3)+Real.log (c 1) = 0 := sol_lg h (g.2 316 (by decide +kernel))
  obtain ⟨x,x1,hx⟩ := ratio_ex h 4 (by norm_num) (by norm_num)
  obtain ⟨α,ha,hα⟩ : ∃ α, 0 < α ∧ α = |a 0| := ⟨_,abs_pos.mpr (h.oa.ne (by norm_num)),rfl⟩
  obtain ⟨β,hb,hβ⟩ : ∃ β, 0 < β ∧ β = |b 0| := ⟨_,abs_pos.mpr (h.ob.ne (by norm_num)),rfl⟩
  have a0 : a 0 = α*x^0 := pw_p x1 h.oa (by norm_num) (by norm_num) hα
    (by push_cast; linear_combination (0/4)*hx)
  have a5 : a 5 = -(α*x^5) := pw_n x1 h.oa (by norm_num) (by norm_num) hα
    (by push_cast; linear_combination (1/4)*e47+(-1/2)*e57+(-1/4)*e63+(-1/4)*e82+(-1/4)*e94+(1/4)*e105+(-1/4)*e130+(1/4)*e256+(1/4)*e262+(1/2)*e274+(5/4)*hx)
  have a6 : a 6 = -(α*x^7) := pw_n x1 h.oa (by norm_num) (by norm_num) hα
    (by push_cast; linear_combination (3/4)*e47+(-1/2)*e57+(-1/4)*e82+(-1)*e94+(-1/2)*e208+(1/4)*e232+(1/4)*e238+(1/4)*e274+(-1/4)*e280+(1)*e304+(7/4)*hx)
  have b3 : b 3 = -(β*x^1) := pw_n x1 h.ob (by norm_num) (by norm_num) hβ
    (by push_cast; linear_combination (1/4)*e47+(-1/4)*e57+(-1/4)*e100+(1/4)*e124+(1/4)*e160+(-1/4)*e190+(-1/4)*e251+(1/4)*e268+(-1/2)*e299+(1/2)*e316+(1/4)*hx)
  have b4 : b 4 = -(β*x^3) := pw_n x1 h.ob (by norm_num) (by norm_num) hβ
    (by push_cast; linear_combination (3/4)*e41+(-1/4)*e76+(1/4)*e82+(-3/4)*e88+(-1/2)*e100+(-1/4)*e124+(3/4)*e130+(-1/2)*e251+(1/2)*e268+(3/4)*hx)
  have b6 : b 6 = -(β*x^7) := pw_n x1 h.ob (by norm_num) (by norm_num) hβ
    (by push_cast; linear_combination (3/4)*e41+(1)*e47+(-1/4)*e76+(-3/4)*e82+(-3/4)*e88+(-1/2)*e100+(-1/4)*e124+(3/4)*e130+(-1/2)*e251+(1/2)*e268+(7/4)*hx)
  have l0 : a 0*b 6+a 0*v+u = 0 := (k 47 (by decide +kernel)).2
  rw [a0,b6] at l0
  have l1 : a 5*b 3+a 5*v+u = 0 := (k 268 (by decide +kernel)).2
  rw [a5,b3] at l1
  have l2 : a 6*b 4+a 6*v+u = 0 := (k 322 (by decide +kernel)).2
  rw [a6,b4] at l2
  obtain ⟨y,hy,rfl⟩ : ∃ y : ℝ, 0 < y ∧ x = 1+y := ⟨x-1,by linarith,by ring⟩
  have d : α^2*β*(y^15 + 14*y^14 + 90*y^13 + 352*y^12 + 935*y^11 + 1783*y^10 + 2518*y^9 + 2685*y^8 + 2199*y^7 + 1419*y^6 + 752*y^5 + 339*y^4 + 125*y^3 + 32*y^2 + 4*y) = 0 := by linear_combination ((-(α*(1+y)^5))-(-(α*(1+y)^7)))*l0+((-(α*(1+y)^7))-(α*(1+y)^0))*l1+((α*(1+y)^0)-(-(α*(1+y)^5)))*l2
  have n : 0 < α^2*β*(y^15 + 14*y^14 + 90*y^13 + 352*y^12 + 935*y^11 + 1783*y^10 + 2518*y^9 + 2685*y^8 + 2199*y^7 + 1419*y^6 + 752*y^5 + 339*y^4 + 125*y^3 + 32*y^2 + 4*y) := by positivity
  linarith
/-- The cells 065 136 200 are not on a line. -/
theorem x333_S9 : ExclK d333 s333_S9 := by
  intro a b c h F g
  refine finB_sound d333_right p333_right h F (w := 0x4000010000000800000000000) (fun u v _ _ k => ?_) g.1.1 g.1.2.1 (by decide +kernel)
  replace h : Mix 3 3 3 a b c := h
  have e9 : Real.log (a 0)+Real.log (b 1)+Real.log (c 2) = 0 := sol_lg h (g.2 9 (by decide +kernel))
  have e41 : Real.log (a 0)+Real.log (b 5)+Real.log (c 6) = 0 := sol_lg h (g.2 41 (by decide +kernel))
  have e47 : Real.log (a 0)+Real.log (b 6)+Real.log (c 5) = 0 := sol_lg h (g.2 47 (by decide +kernel))
  have e56 : Real.log (a 1)+Real.log (b 1)+Real.log (c 0) = 0 := sol_lg h (g.2 56 (by decide +kernel))
  have e76 : Real.log (a 1)+Real.log (b 3)+Real.log (c 6) = 0 := sol_lg h (g.2 76 (by decide +kernel))
  have e82 : Real.log (a 1)+Real.log (b 4)+Real.log (c 5) = 0 := sol_lg h (g.2 82 (by decide +kernel))
  have e88 : Real.log (a 1)+Real.log (b 5)+Real.log (c 4) = 0 := sol_lg h (g.2 88 (by decide +kernel))
  have e94 : Real.log (a 1)+Real.log (b 6)+Real.log (c 3) = 0 := sol_lg h (g.2 94 (by decide +kernel))
  have e98 : Real.log (a 2)+Real.log (b 0)+Real.log (c 0) = 0 := sol_lg h (g.2 98 (by decide +kernel))
  have e124 : Real.log (a 2)+Real.log (b 3)+Real.log (c 5) = 0 := sol_lg h (g.2 124 (by decide +kernel))
  have e130 : Real.log (a 2)+Real.log (b 4)+Real.log (c 4) = 0 := sol_lg h (g.2 130 (by decide +kernel))
  have e136 : Real.log (a 2)+Real.log (b 5)+Real.log (c 3) = 0 := sol_lg h (g.2 136 (by decide +kernel))
  have e226 : Real.log (a 4)+Real.log (b 4)+Real.log (c 2) = 0 := sol_lg h (g.2 226 (by decide +kernel))
  have e238 : Real.log (a 4)+Real.log (b 6)+Real.log (c 0) = 0 := sol_lg h (g.2 238 (by decide +kernel))
  have e250 : Real.log (a 5)+Real.log (b 0)+Real.log (c 5) = 0 := sol_lg h (g.2 250 (by decide +kernel))
  have e280 : Real.log (a 5)+Real.log (b 5)+Real.log (c 0) = 0 := sol_lg h (g.2 280 (by decide +kernel))
  obtain ⟨x,x1,hx⟩ := ratio_ex h 2 (by norm_num) (by norm_num)
  obtain ⟨α,ha,hα⟩ : ∃ α, 0 < α ∧ α = |a 0| := ⟨_,abs_pos.mpr (h.oa.ne (by norm_num)),rfl⟩
  obtain ⟨β,hb,hβ⟩ : ∃ β, 0 < β ∧ β = |b 3| := ⟨_,abs_pos.mpr (h.ob.ne (by norm_num)),rfl⟩
  have a0 : a 0 = α*x^0 := pw_p x1 h.oa (by norm_num) (by norm_num) hα
    (by push_cast; linear_combination (0/2)*hx)
  have a1 : a 1 = α*x^2 := pw_p x1 h.oa (by norm_num) (by norm_num) hα
    (by push_cast; linear_combination (2/2)*hx)
  have a2 : a 2 = α*x^3 := pw_p x1 h.oa (by norm_num) (by norm_num) hα
    (by push_cast; linear_combination (1/2)*e47+(-1/2)*e82+(-1/2)*e88+(-1/2)*e94+(1/2)*e130+(1/2)*e136+(3/2)*hx)
  have b0 : b 0 = β*x^1 := pw_p x1 h.ob (by norm_num) (by norm_num) hβ
    (by push_cast; linear_combination (1/2)*e41+(-1/2)*e76+(1/2)*e98+(-1/2)*e124+(1/2)*e250+(-1/2)*e280+(1/2)*hx)
  have b3 : b 3 = -(β*x^0) := pw_n x1 h.ob (by norm_num) (by norm_num) hβ
    (by push_cast; linear_combination (0/2)*hx)
  have b6 : b 6 = -(β*x^3) := pw_n x1 h.ob (by norm_num) (by norm_num) hβ
    (by push_cast; linear_combination (1/2)*e9+(1/2)*e41+(1/2)*e47+(-1/2)*e56+(-1/2)*e76+(-1/2)*e88+(-1/2)*e124+(1/2)*e130+(-1/2)*e226+(1/2)*e238+(3/2)*hx)
  have l0 : a 0*b 6+a 0*v+u = 0 := (k 47 (by decide +kernel)).2
  rw [a0,b6] at l0
  have l1 : a 1*b 3+a 1*v+u = 0 := (k 76 (by decide +kernel)).2
  rw [a1,b3] at l1
  have l2 : a 2*b 0+a 2*v+u = 0 := (k 98 (by decide +kernel)).2
  rw [a2,b0] at l2
  obtain ⟨y,hy,rfl⟩ : ∃ y : ℝ, 0 < y ∧ x = 1+y := ⟨x-1,by linarith,by ring⟩
  have d : α^2*β*(2*y^5 + 9*y^4 + 16*y^3 + 13*y^2 + 4*y) = 0 := by linear_combination ((α*(1+y)^3)-(α*(1+y)^2))*l0+((α*(1+y)^0)-(α*(1+y)^3))*l1+((α*(1+y)^2)-(α*(1+y)^0))*l2
  have n : 0 < α^2*β*(2*y^5 + 9*y^4 + 16*y^3 + 13*y^2 + 4*y) := by positivity
  linarith
/-- The cells 022 136 244 are not on a line. -/
theorem x333_S10 : ExclK d333 s333_S10 := by
  intro a b c h F g
  refine finB_sound d333_right p333_right h F (w := 0x400000000000010000000000000010000) (fun u v _ _ k => ?_) g.1.1 g.1.2.1 (by decide +kernel)
  replace h : Mix 3 3 3 a b c := h
  have e16 : Real.log (a 0)+Real.log (b 2)+Real.log (c 2) = 0 := sol_lg h (g.2 16 (by decide +kernel))
  have e41 : Real.log (a 0)+Real.log (b 5)+Real.log (c 6) = 0 := sol_lg h (g.2 41 (by decide +kernel))
  have e47 : Real.log (a 0)+Real.log (b 6)+Real.log (c 5) = 0 := sol_lg h (g.2 47 (by decide +kernel))
  have e58 : Real.log (a 1)+Real.log (b 1)+Real.log (c 2) = 0 := sol_lg h (g.2 58 (by decide +kernel))
  have e76 : Real.log (a 1)+Real.log (b 3)+Real.log (c 6) = 0 := sol_lg h (g.2 76 (by decide +kernel))
  have e82 : Real.log (a 1)+Real.log (b 4)+Real.log (c 5) = 0 := sol_lg h (g.2 82 (by decide +kernel))
  have e88 : Real.log (a 1)+Real.log (b 5)+Real.log (c 4) = 0 := sol_lg h (g.2 88 (by decide +kernel))
  have e94 : Real.log (a 1)+Real.log (b 6)+Real.log (c 3) = 0 := sol_lg h (g.2 94 (by decide +kernel))
  have e100 : Real.log (a 2)+Real.log (b 0)+Real.log (c 2) = 0 := sol_lg h (g.2 100 (by decide +kernel))
  have e124 : Real.log (a 2)+Real.log (b 3)+Real.log (c 5) = 0 := sol_lg h (g.2 124 (by decide +kernel))
  have e130 : Real.log (a 2)+Real.log (b 4)+Real.log (c 4) = 0 := sol_lg h (g.2 130 (by decide +kernel))
  have e136 : Real.log (a 2)+Real.log (b 5)+Real.log (c 3) = 0 := sol_lg h (g.2 136 (by decide +kernel))
  have e160 : Real.log (a 3)+Real.log (b 1)+Real.log (c 6) = 0 := sol_lg h (g.2 160 (by decide +kernel))
  have e165 : Real.log (a 3)+Real.log (b 2)+Real.log (c 4) = 0 := sol_lg h (g.2 165 (by decide +kernel))
  have e202 : Real.log (a 4)+Real.log (b 0)+Real.log (c 6) = 0 := sol_lg h (g.2 202 (by decide +kernel))
  have e226 : Real.log (a 4)+Real.log (b 4)+Real.log (c 2) = 0 := sol_lg h (g.2 226 (by decide +kernel))
  have e250 : Real.log (a 5)+Real.log (b 0)+Real.log (c 5) = 0 := sol_lg h (g.2 250 (by decide +kernel))
  have e268 : Real.log (a 5)+Real.log (b 3)+Real.log (c 2) = 0 := sol_lg h (g.2 268 (by decide +kernel))
  obtain ⟨x,x1,hx⟩ := ratio_ex h 2 (by norm_num) (by norm_num)
  obtain ⟨α,ha,hα⟩ : ∃ α, 0 < α ∧ α = |a 0| := ⟨_,abs_pos.mpr (h.oa.ne (by norm_num)),rfl⟩
  obtain ⟨β,hb,hβ⟩ : ∃ β, 0 < β ∧ β = |b 0| := ⟨_,abs_pos.mpr (h.ob.ne (by norm_num)),rfl⟩
  have a0 : a 0 = α*x^0 := pw_p x1 h.oa (by norm_num) (by norm_num) hα
    (by push_cast; linear_combination (0/2)*hx)
  have a1 : a 1 = α*x^2 := pw_p x1 h.oa (by norm_num) (by norm_num) hα
    (by push_cast; linear_combination (2/2)*hx)
  have a2 : a 2 = α*x^3 := pw_p x1 h.oa (by norm_num) (by norm_num) hα
    (by push_cast; linear_combination (1/2)*e47+(-1/2)*e82+(-1/2)*e88+(-1/2)*e94+(1/2)*e130+(1/2)*e136+(3/2)*hx)
  have b2 : b 2 = β*x^3 := pw_p x1 h.ob (by norm_num) (by norm_num) hβ
    (by push_cast; linear_combination (3/2)*e16+(-1/2)*e58+(-1/2)*e76+(-1/2)*e82+(-1)*e100+(1/2)*e124+(1/2)*e130+(1/2)*e160+(-1/2)*e165+(3/2)*hx)
  have b3 : b 3 = -(β*x^0) := pw_n x1 h.ob (by norm_num) (by norm_num) hβ
    (by push_cast; linear_combination (-1/2)*e100+(1/2)*e124+(-1/2)*e250+(1/2)*e268+(0/2)*hx)
  have b4 : b 4 = -(β*x^1) := pw_n x1 h.ob (by norm_num) (by norm_num) hβ
    (by push_cast; linear_combination (1/2)*e41+(-1/2)*e88+(-1/2)*e100+(1/2)*e130+(-1/2)*e202+(1/2)*e226+(1/2)*hx)
  have l0 : a 0*b 2+a 0*v+u = 0 := (k 16 (by decide +kernel)).2
  rw [a0,b2] at l0
  have l1 : a 1*b 3+a 1*v+u = 0 := (k 76 (by decide +kernel)).2
  rw [a1,b3] at l1
  have l2 : a 2*b 4+a 2*v+u = 0 := (k 130 (by decide +kernel)).2
  rw [a2,b4] at l2
  obtain ⟨y,hy,rfl⟩ : ∃ y : ℝ, 0 < y ∧ x = 1+y := ⟨x-1,by linarith,by ring⟩
  have d : α^2*β*(y^4 + 4*y^3 + 5*y^2 + 2*y) = 0 := by linear_combination ((α*(1+y)^3)-(α*(1+y)^2))*l0+((α*(1+y)^0)-(α*(1+y)^3))*l1+((α*(1+y)^2)-(α*(1+y)^0))*l2
  have n : 0 < α^2*β*(y^4 + 4*y^3 + 5*y^2 + 2*y) := by positivity
  linarith
/-- The cells 361 442 613 are not on a line. -/
theorem x333_S11 : ExclK d333 s333_S11 := by
  intro a b c h F g
  refine finB_sound d333_right p333_right h F (w := 0x10000000000000000000400000000400000000000000000000000000000000000000000000000) (fun u v _ _ k => ?_) g.1.1 g.1.2.1 (by decide +kernel)
  replace h : Mix 3 3 3 a b c := h
  have e2 : Real.log (a 0)+Real.log (b 0)+Real.log (c 2) = 0 := sol_lg h (g.2 2 (by decide +kernel))
  have e8 : Real.log (a 0)+Real.log (b 1)+Real.log (c 1) = 0 := sol_lg h (g.2 8 (by decide +kernel))
  have e34 : Real.log (a 0)+Real.log (b 4)+Real.log (c 6) = 0 := sol_lg h (g.2 34 (by decide +kernel))
  have e40 : Real.log (a 0)+Real.log (b 5)+Real.log (c 5) = 0 := sol_lg h (g.2 40 (by decide +kernel))
  have e46 : Real.log (a 0)+Real.log (b 6)+Real.log (c 4) = 0 := sol_lg h (g.2 46 (by decide +kernel))
  have e50 : Real.log (a 1)+Real.log (b 0)+Real.log (c 1) = 0 := sol_lg h (g.2 50 (by decide +kernel))
  have e56 : Real.log (a 1)+Real.log (b 1)+Real.log (c 0) = 0 := sol_lg h (g.2 56 (by decide +kernel))
  have e76 : Real.log (a 1)+Real.log (b 3)+Real.log (c 6) = 0 := sol_lg h (g.2 76 (by decide +kernel))
  have e82 : Real.log (a 1)+Real.log (b 4)+Real.log (c 5) = 0 := sol_lg h (g.2 82 (by decide +kernel))
  have e88 : Real.log (a 1)+Real.log (b 5)+Real.log (c 4) = 0 := sol_lg h (g.2 88 (by decide +kernel))
  have e190 : Real.log (a 3)+Real.log (b 6)+Real.log (c 1) = 0 := sol_lg h (g.2 190 (by decide +kernel))
  have e202 : Real.log (a 4)+Real.log (b 0)+Real.log (c 6) = 0 := sol_lg h (g.2 202 (by decide +kernel))
  have e226 : Real.log (a 4)+Real.log (b 4)+Real.log (c 2) = 0 := sol_lg h (g.2 226 (by decide +kernel))
  have e232 : Real.log (a 4)+Real.log (b 5)+Real.log (c 1) = 0 := sol_lg h (g.2 232 (by decide +kernel))
  have e268 : Real.log (a 5)+Real.log (b 3)+Real.log (c 2) = 0 := sol_lg h (g.2 268 (by decide +kernel))
  have e280 : Real.log (a 5)+Real.log (b 5)+Real.log (c 0) = 0 := sol_lg h (g.2 280 (by decide +kernel))
  have e322 : Real.log (a 6)+Real.log (b 4)+Real.log (c 0) = 0 := sol_lg h (g.2 322 (by decide +kernel))
  obtain ⟨x,x1,hx⟩ := ratio_ex h 1 (by norm_num) (by norm_num)
  obtain ⟨α,ha,hα⟩ : ∃ α, 0 < α ∧ α = |a 3| := ⟨_,abs_pos.mpr (h.oa.ne (by norm_num)),rfl⟩
  obtain ⟨β,hb,hβ⟩ : ∃ β, 0 < β ∧ β = |b 3| := ⟨_,abs_pos.mpr (h.ob.ne (by norm_num)),rfl⟩
  have a3 : a 3 = -(α*x^0) := pw_n x1 h.oa (by norm_num) (by norm_num) hα
    (by push_cast; linear_combination (0/1)*hx)
  have a4 : a 4 = -(α*x^1) := pw_n x1 h.oa (by norm_num) (by norm_num) hα
    (by push_cast; linear_combination (1)*e46+(-1)*e88+(-1)*e190+(1)*e232+(1/1)*hx)
  have a6 : a 6 = -(α*x^3) := pw_n x1 h.oa (by norm_num) (by norm_num) hα
    (by push_cast; linear_combination (1)*e8+(1)*e40+(1)*e46+(-1)*e56+(-1)*e82+(-1)*e88+(-1)*e190+(1)*e322+(3/1)*hx)
  have b1 : b 1 = β*x^2 := pw_p x1 h.ob (by norm_num) (by norm_num) hβ
    (by push_cast; linear_combination (1/2)*e2+(1)*e8+(1/2)*e34+(-1)*e50+(-1)*e76+(1/2)*e202+(-1/2)*e226+(2/1)*hx)
  have b4 : b 4 = -(β*x^1) := pw_n x1 h.ob (by norm_num) (by norm_num) hβ
    (by push_cast; linear_combination (1)*e34+(-1)*e76+(1/1)*hx)
  have b6 : b 6 = -(β*x^3) := pw_n x1 h.ob (by norm_num) (by norm_num) hβ
    (by push_cast; linear_combination (1)*e2+(1)*e8+(1)*e46+(-1)*e50+(-1)*e56+(-1)*e88+(-1)*e268+(1)*e280+(3/1)*hx)
  have l0 : a 3*b 6+a 3*v+u = 0 := (k 190 (by decide +kernel)).2
  rw [a3,b6] at l0
  have l1 : a 4*b 4+a 4*v+u = 0 := (k 226 (by decide +kernel)).2
  rw [a4,b4] at l1
  have l2 : a 6*b 1+a 6*v+u = 0 := (k 304 (by decide +kernel)).2
  rw [a6,b1] at l2
  obtain ⟨y,hy,rfl⟩ : ∃ y : ℝ, 0 < y ∧ x = 1+y := ⟨x-1,by linarith,by ring⟩
  have d : α^2*β*(y^4 + 4*y^3 + 5*y^2 + 2*y) = 0 := by linear_combination ((-(α*(1+y)^3))-(-(α*(1+y)^1)))*l0+((-(α*(1+y)^0))-(-(α*(1+y)^3)))*l1+((-(α*(1+y)^1))-(-(α*(1+y)^0)))*l2
  have n : 0 < α^2*β*(y^4 + 4*y^3 + 5*y^2 + 2*y) := by positivity
  linarith
/-- The cells 012 136 244 361 are not on a line. -/
theorem x333_S12 : ExclK d333 s333_S12 := by
  intro a b c h F g
  refine finB_sound d333_right p333_right h F (w := 0x400000000000000400000000000010000000000000000200) (fun u v _ _ k => ?_) g.1.1 g.1.2.1 (by decide +kernel)
  replace h : Mix 3 3 3 a b c := h
  have e9 : Real.log (a 0)+Real.log (b 1)+Real.log (c 2) = 0 := sol_lg h (g.2 9 (by decide +kernel))
  have e15 : Real.log (a 0)+Real.log (b 2)+Real.log (c 1) = 0 := sol_lg h (g.2 15 (by decide +kernel))
  have e34 : Real.log (a 0)+Real.log (b 4)+Real.log (c 6) = 0 := sol_lg h (g.2 34 (by decide +kernel))
  have e40 : Real.log (a 0)+Real.log (b 5)+Real.log (c 5) = 0 := sol_lg h (g.2 40 (by decide +kernel))
  have e46 : Real.log (a 0)+Real.log (b 6)+Real.log (c 4) = 0 := sol_lg h (g.2 46 (by decide +kernel))
  have e51 : Real.log (a 1)+Real.log (b 0)+Real.log (c 2) = 0 := sol_lg h (g.2 51 (by decide +kernel))
  have e57 : Real.log (a 1)+Real.log (b 1)+Real.log (c 1) = 0 := sol_lg h (g.2 57 (by decide +kernel))
  have e63 : Real.log (a 1)+Real.log (b 2)+Real.log (c 0) = 0 := sol_lg h (g.2 63 (by decide +kernel))
  have e76 : Real.log (a 1)+Real.log (b 3)+Real.log (c 6) = 0 := sol_lg h (g.2 76 (by decide +kernel))
  have e88 : Real.log (a 1)+Real.log (b 5)+Real.log (c 4) = 0 := sol_lg h (g.2 88 (by decide +kernel))
  have e94 : Real.log (a 1)+Real.log (b 6)+Real.log (c 3) = 0 := sol_lg h (g.2 94 (by decide +kernel))
  have e136 : Real.log (a 2)+Real.log (b 5)+Real.log (c 3) = 0 := sol_lg h (g.2 136 (by decide +kernel))
  have e160 : Real.log (a 3)+Real.log (b 1)+Real.log (c 6) = 0 := sol_lg h (g.2 160 (by decide +kernel))
  have e166 : Real.log (a 3)+Real.log (b 2)+Real.log (c 5) = 0 := sol_lg h (g.2 166 (by decide +kernel))
  have e184 : Real.log (a 3)+Real.log (b 5)+Real.log (c 2) = 0 := sol_lg h (g.2 184 (by decide +kernel))
  have e190 : Real.log (a 3)+Real.log (b 6)+Real.log (c 1) = 0 := sol_lg h (g.2 190 (by decide +kernel))
  have e202 : Real.log (a 4)+Real.log (b 0)+Real.log (c 6) = 0 := sol_lg h (g.2 202 (by decide +kernel))
  have e208 : Real.log (a 4)+Real.log (b 1)+Real.log (c 5) = 0 := sol_lg h (g.2 208 (by decide +kernel))
  have e214 : Real.log (a 4)+Real.log (b 2)+Real.log (c 4) = 0 := sol_lg h (g.2 214 (by decide +kernel))
  have e226 : Real.log (a 4)+Real.log (b 4)+Real.log (c 2) = 0 := sol_lg h (g.2 226 (by decide +kernel))
  have e238 : Real.log (a 4)+Real.log (b 6)+Real.log (c 0) = 0 := sol_lg h (g.2 238 (by decide +kernel))
  obtain ⟨x,x1,hx⟩ := ratio_ex h 2 (by norm_num) (by norm_num)
  obtain ⟨α,ha,hα⟩ : ∃ α, 0 < α ∧ α = |a 3| := ⟨_,abs_pos.mpr (h.oa.ne (by norm_num)),rfl⟩
  obtain ⟨β,hb,hβ⟩ : ∃ β, 0 < β ∧ β = |b 3| := ⟨_,abs_pos.mpr (h.ob.ne (by norm_num)),rfl⟩
  have a0 : a 0 = α*x^1 := pw_p x1 h.oa (by norm_num) (by norm_num) hα
    (by push_cast; linear_combination (1/2)*e9+(1/2)*e15+(1/2)*e40+(-1/2)*e57+(-1/2)*e166+(-1/2)*e184+(1/2)*hx)
  have a1 : a 1 = α*x^3 := pw_p x1 h.oa (by norm_num) (by norm_num) hα
    (by push_cast; linear_combination (1)*e15+(1/2)*e46+(-1/2)*e63+(-1)*e190+(-1/2)*e214+(1/2)*e238+(3/2)*hx)
  have a2 : a 2 = α*x^5 := pw_p x1 h.oa (by norm_num) (by norm_num) hα
    (by push_cast; linear_combination (1/2)*e15+(1/2)*e40+(3/2)*e46+(-3/2)*e88+(-1)*e94+(1)*e136+(-1/2)*e166+(-1/2)*e190+(5/2)*hx)
  have a3 : a 3 = -(α*x^0) := pw_n x1 h.oa (by norm_num) (by norm_num) hα
    (by push_cast; linear_combination (0/2)*hx)
  have b1 : b 1 = β*x^3 := pw_p x1 h.ob (by norm_num) (by norm_num) hβ
    (by push_cast; linear_combination (1)*e9+(1/2)*e34+(-1/2)*e51+(-1)*e76+(1/2)*e202+(-1/2)*e226+(3/2)*hx)
  have b3 : b 3 = -(β*x^0) := pw_n x1 h.ob (by norm_num) (by norm_num) hβ
    (by push_cast; linear_combination (0/2)*hx)
  have b4 : b 4 = -(β*x^2) := pw_n x1 h.ob (by norm_num) (by norm_num) hβ
    (by push_cast; linear_combination (1)*e34+(-1)*e76+(2/2)*hx)
  have b6 : b 6 = -(β*x^6) := pw_n x1 h.ob (by norm_num) (by norm_num) hβ
    (by push_cast; linear_combination (2)*e40+(1)*e46+(-1)*e76+(-2)*e88+(1)*e160+(-1)*e166+(-1)*e208+(1)*e214+(6/2)*hx)
  have l0 : a 0*b 1+a 0*v+u = 0 := (k 9 (by decide +kernel)).2
  rw [a0,b1] at l0
  have l1 : a 1*b 3+a 1*v+u = 0 := (k 76 (by decide +kernel)).2
  rw [a1,b3] at l1
  have l2 : a 2*b 4+a 2*v+u = 0 := (k 130 (by decide +kernel)).2
  rw [a2,b4] at l2
  have l3 : a 3*b 6+a 3*v+u = 0 := (k 190 (by decide +kernel)).2
  rw [a3,b6] at l3
  obtain ⟨y,hy,rfl⟩ : ∃ y : ℝ, 0 < y ∧ x = 1+y := ⟨x-1,by linarith,by ring⟩
  have d0 : α^2*β*(y^7 + 8*y^6 + 27*y^5 + 51*y^4 + 60*y^3 + 45*y^2 + 20*y + 4)*(y^2 + y - 1) = 0 := by linear_combination ((-(α*(1+y)^0))-(α*(1+y)^3))*l0+((α*(1+y)^1)-(-(α*(1+y)^0)))*l1+((α*(1+y)^3)-(α*(1+y)^1))*l3
  have f0 := (mul_eq_zero.mp d0).resolve_left (by positivity)
  have d1 : α^2*β*(y^7 + 8*y^6 + 26*y^5 + 44*y^4 + 41*y^3 + 20*y^2 + 4*y)*(y^3 + y^2 - 1) = 0 := by linear_combination ((α*(1+y)^3)-(α*(1+y)^5))*l0+((α*(1+y)^5)-(α*(1+y)^1))*l1+((α*(1+y)^1)-(α*(1+y)^3))*l2
  have f1 := (mul_eq_zero.mp d1).resolve_left (by positivity)
  have : (1 : ℝ) = 0 := by linear_combination (y^2 + 2*y + 1)*f0+(-y - 2)*f1
  exact one_ne_zero this
end MixSeven
namespace MixSeven
open AddSeven
def q333 : ℕ := 0x13c9e46230d0501f0bc581108805429844a24ca5c1a4984c170a0500a6316194ca600d65f2f8f87c2914a793c7d3e9a0a641208bc5e01a9450d0a3118501f0f8631c842793c7d3e97082349a47e299525550cf224ee742810233048266118713897e631c8e436004a421653297ca63e160a4d0682e14082261005e0201024eaa8df4ee6b2e170391c8b618d0682f97c571989c1c1a426a16b3597ca044148a402713294ca641160722f08a1130be9c482348fc7e29a150a30d63e18c9839084f0e9a8a54e2711f0c6581683a78ee6b2210452198cc0084044e265298f8582c0b410d66b2f91052260a004084212194c3194be408e44e0f9e449aca0318cc5a2d06210d0d0a8506319305028984aa31183e148440f801d150d094ca6411305e08952f9407c291481c0e189d150b8994a653208bc586b3597ca044190a452351d150b414c7c2c1605a22803597c882913050288c9d150b59acbe50220a433713294ca641160722d109d150c31a03f198b81f00652f54ea7258e412095019351cc224d053144a22795401acb12b8e44221011d150cf225125c298be30a143200be5f164a60f1c1d150d0940692f1601e02982e0c63f1c8b8440e39de171340bc5e2c1601cee6b22110821d0bc0273886d65c264f82d14021a0be53220b04c01000e7089a0be32160a41b08389407c200e85c28039ce80b417aa6411603602652e1407c290b81c1239e819dc01a033198841f2a7d3a0963f048241673b02d05f204a2330d83dd0a73197896270482ce760a60b834948982ea1281407c2f160049931ea153221044c198bd407c31978b052080e4c7a8660ee53208b04c95461aca03e178a4fa31ea18c359407c2f149f4ee53221044c1c98cc7a85aca03e1c0bc52772994c884113072b731ea16b280f85229009f4e253208983917c80c7a8678e2410fc7e2fa1509ac7c2f0e4213031ea174280b05216841acbe441007428111c4c7a85f4d65f0fc50228fb294c582903c1e4031ea174208f83f1c8b9acbe3498cb0520da64c7a85d0ca5f188a24b77389407b190c8500931ea180384c64b1f8268518681ec723307d24c7a86552a833416239a14c200d65318c667031ea19e40200ee7112e850c86359a03917040c7a866100773894c7ba4c31acd0502045c2931ea19bc49ae621c00a570c68a04640e0706cc7a8656d73d95cae1b9bb29024b2589c4e2031ea19bb44c64b2589e57126b9ecae3a0dc4cc7a8656d7351445a1b9bb457c7b1988442b131ea1683417c510d86ddcca501ec962104188c7a86186931944a22d803b9027b200cc42d731ea19e3b94c812889e54e25f1ece05710990c7a8594a04092c962768298c8572886c361031ea17129c96401689da0be3815ca21b081a4c7a8684d050188ae519532970811c0e0420231ea1743414c812889dacd65c1a8ae2110840c7a8618391c8b44e2180af8ae510d83c12a731ea189280f657168863ea640a0472270d9c0c7a8663123d95c5a219bc057c812889c36a731ea1893414c331386e0cca5c1ec722110a04c7a85f6d05c1445a0f833b940641c89c426931ea17d3b970522602230e2501f0642f0098c20c61aca631025f4e2502087e3f1494ca7a8a00e84c9f0b02d7d3417c88260a024634c53b501c0c85816ca97c8835130200e319e25c265042d1403d7ca64416066220018c114a97c522602676ee71280b0321439ca7a89d0a03e1605a0e77359104c140200663102fa5f208e03a0dc61407c321005c0b319815ea9904520d82570a03e0fc5c280598cc1401acbe4106c04fb71298f82e04048c698994bd2c1481008712807032170a01e63403295c1f0702e0dd0940822f0a0040a31962953b9ac882900a60e2681c0b02e0398c813b94a7c2c0cc36ca5c208a43f17028c658a84822f0cc373771328f8521f8b9ae53d44ee74359408119b89a0ca5f1c0ae1231a61a13b8963f048267ae21c8e45e0f0718cf1cdddca73192c432b6baf8e0570d82cc660654be2b92c1c029ea9864321689c1c633c318682f8f63f0dc31dca73492c4e0f31a019ea98d251288b662bf3d95c7e210598cc0b2940834197c1cd053224c4531802cc6606850c8018cb20f9e449f6891f82426635030c7d3a0d23f8c419dc7c1c8085a5354342a14019402954aa30e23488912535432a83130100298431943217039dc53542e2501f0bc586b2f91052260241e53542fa71359402f8034194be290407253542e26b280f82f683417c82260407253542d644130742f71280f85e2c03d6053542e250220660f6aae0c652260249653542ee52a20a44c71280f8702f160d653543002f148201083358743a17889a2535431f501f0b0527d2e1044c1c0bc04535433c34978a429a14c0c658260be5453542d05c208982f77280f8582900862535433053208982f95280f85e29038625354300682f9100f833a140821c8bca653542fa7722104398c358d2632f1487e53542fa772081e098c358c83917888b453542d63498ca42f77299047c1c80954535431f683294c827d389aca0348bc12535431f6529904097d389aca0310bd9253542be441c074228c2810464200b5f2535432a771301e0f9e358c63f1688902535433c652810428953417c8826088bc535433c50208662d952f9105226024b2535432a7729910089e3594062168a0365354300772207e288c461ac7c1c8b61653542fa7735940888c34194a6410b442535430c501005c28983e97c580d84252535431865208bc097d38940881f8b94c53542ca5c299042d6b2f94088290087253542fa6b359408f8334194a6410b84253542e868298661b6b329707c1c8bd2053542ca5c29904086b2f94088108085a535433b7d3a1702295461c4be260a0be535430c68340660f7d3a1ac4b048244e535433d7d3a0d23395461c46325824405354300742f8e0108c3894c6a200b8a4535430c65298d43a803a14064258404e535430c6529872397fba1404b1983c4c53542ee530e4660f6b2f8c64b1f824f65354330803e9dc4b9546218d068179d253542ca5c12c7e2d77298f657198a512535430c651a4722e803b94063258253e535430c65298722e803b9404b1983c70535432a863b902399e3e9c4692b8b85053543126b2e0d2338638940631f89c3653543126b2e0700286389403213838365354312531445a27803597c5710885a053542fa5f1ecae2189298c84b1689c2053543188c3597c64893e9dcb83809c4253543006b2f896217d3b94c7b28820c45354312258e05a2780af8ae510d8394e53543007d3bd02279546626d03d8b67a53542ee502048027682f8e0572886c96535433089359ac4b95419c4d03d900c853542ca531a4962d7d3417e811f86e2653542ca501ec962168298c8510d86c2053542a71c8e45a2768af8ae5107825c4535430b538e45a217daf9024b07824c8535433c831a4a22195449024b070240453542a6409444e1b6b280f65710885a0535430768af8ae217db5d62391689c04535432a74a9872099eb4140331383c36535432a2b92c12099eb4072331689dde53542fa650fc720988b4140331983d6253542ca5c1ec7221682f8c8511386c5c53543006b1f0a422893414c822609d6e535431274358120986389a0391383c9653543126b23c963f833b94c7b288e53c53542fa6514472098934140331989d7053542e868144661b77329624b1c89d7a53542a0408fc4e02952c4d2570d83e7853542a54f98ca6304ca65065f0782404535432a803891e5998461ac832f8081c53543308935898099e41a00e21c8c24053543007d3a0bd309546224ee2950886a89dca62c08804ca5c1c0a42e0014a20c61047c0780a187031960a40029422501f0bc5808299104c1d0bc2452cc3308c298c422a13e940881f800a5086610c7710279186b1605a091390d514f254ee04d0a60e23d98c5a8121aa2652e1042d043417c88110082452cc33b6b1a4982d983b9043f11028a558a60be381483742501f0bc400014a10b894c622f0a1a0bf441481c0729501a135866280dcf59458290fc005284542712f8f8589e47d708229010a528677127d2f8b12a8fc3170520794b014f1c49f2b88a60e85c130500b29582a4be9ac81a1c01a0632b8fc7243544d05f204660f89298c65e04810a52860cbe1c08437125023c960e0014a20c491e3f04c19dcd0318cc42c921aa271328f62d073b9ac811986c0052842e2501885a0f652f9023f04800a508618be408fc4f1f711ecae0f0194a40c2d40331689df4be2b86c12122966177299023913b597c702b8841052a42e2682f84e0e7735970521c800a508a54be4194c1d425322464300594ac0d0a24992f02653185c0e4600b29582682f4f85207b854c69260c02652d04a0411780512802e110321846486a8a5512260a27918651485cee216a195430d2229e461948204ba085a86850c318a25518891f01300216a1984307e2e9e419dc5804ba085a85a0b8260b9dca03e1600462216a1861a4c6588c208f8390108485a8570521f8ba84a62f1600529216a1a1430642e9e449dc58013a085a8660fa1703a5506770a010e8216a1711607e2f8c358bc520841885a85c4d6310bddcca411482053216a18fb28f8527d388e04c1784085a863064200bdf4be3816020a5216a15f1c07422a1280c84017cac85a8594a629025f4e2500fc5f1f216a18c280f85e7d2f9104c1c0c885a8570a03e1797ca644130120f216a16b220982f651f0bc58078c885a85dca03e161acb8349305e10216a1683297c1071359406317a0885a8655128629a78fa7d35962c9216a1652f8a41071294c64c179ec85a8630e25f2220cee742e104d6216a1803b9100f8c35504391794885a85aca03e17a00ee532209918216a17d359407c8634194a64138885a8654a04414a60a6410cc5210216a17d3417c3f8c3294c39178a485a85c4d6500bda0ca5f2082063216a1a1359100998389043f1494c85a85c46a2c0b5acbe440e844a7216a1771a8a410a1340c84016ca485a8630d65f191f4ee5c2088052216a1711c0d42d77221040f0489c85a8570821683dacbe4408812d1216a177280660f6b2f8c44c049ec85a85a0be1c089dc99290201001216a19e280c458952f9104c1c17885a8618d0410fe30e26b1f072e8216a1713294c397435940520109c85a8678ee41042850c6b18c5af8216a1802f910527d2e104391680885a85f6e25316230d6501486638216a195388722d983597c331129c85a85dc99410e654e25f1a4993d216a1953b97022a4b8932581695c85a85327c1c8b5a0be4413004e9216a186280c8587d2e1043a0d88485a8630ca53179f4ee50220806a216a1651a8bc10983b8c8400dcec85a857ca64402570a03e1781e4c216a198329043fa1359408f19afc85a86607c1f8ba76a64117812b1216a195430d2529dcc1f48219ca485a85dc88410cdc46931978b039216a1953b91052a1328f85e2c13085a8594b83e179a0be440cc3608216a174358d25271340c6581f8cc85a85c4be2c03a84d65c0e45d31216a1442087e39831a4c658293e885a85947c1f8b9dca6410cc36b1216a1a1358721b9e329043f0499085a85aabe1c009c4a02f0c81c53216a1712807e2e6b2f8d23a111a885a85f4d65c08a30e2652985cee216a1682e1040f6b2f91021048b485a860cd032101f4d63515c2027216a1a13417c4c9ebb94c391104085a8624e22603a850c6b0e44531216a19e449c457a1431d0811c9a485a8678ca408fe84d63195c3627216a1863a14c22893597e4c1417c85a8618d0500ce00ca5c12c1227216a19ebe9d03895461c44b0408085a8618e8500b600e25f15c3651216a1833b89633863294c5e1fa9c85a8600ca5323e0cd0501885c07216a18038994be893b9aca0321c085a8600d05f191f4e2501a85c22216a1802f8961086359404017b6085a860cbe3492e30a63d8e45a27216a195418d24b9dc014c632f2f885a860c691c8ce00632b8fc1227216a18c358c609803b910330797885a8600ca5f025f4e2500e45c52216a198401c44b95431a0811c98c85a8653007729a84fa6b280bc53216a1983e9acbe95419dca61c8fc85a8630d03d8ce18ca349445022216a1803e8ae10954320c39144f085a8655007712e76fa6b0e45c0f216a1803297c4b7d3b94e7b1c9c085a8684d65c1aa78e2501c04e1b216a17d2f8ae1b89329704b16b8885a854e642589df4b8381443711216a19da9c662795ae0f63f0d9f085a86247b2b825feb8319443699216a19534170409e3294c3a1386c85a8624a03d83e0cbe35144365e216a174298a21b89359404b13c0085a8654ef2b8427aca200b44e1b216a1a1c01d2029ec4d94270406c85a8632ca3d885f4ef4089c362d216a15295c421b502049627079a885a854c381689e00be2b8841d12216a1803b970218c3417c51048e485a8600be4086e18a0351445a3a216a1681c0bc1b77281024b082c485a867900408ce530c5018ca299216a189280f627802e0c6510d8cc85a85c4d62589dd0d03d944206a216a17db417c51803b940321081c85a8660b82888684a6408e84e70216a189280f657832e0d4510d84085a8630d05f06e24ee5012c4e51216a17d3a1402d803297c571094485a85f4be2884224a53212c5a7a216a189b2532277cbe5d29f1140085a8679122b826610c741441ed6216a17118c722d68af9023307a9c85a8679121989e570c741441ed7216a15c204a21b71280f65710b4085a8624b8288b600e25f15c42d0216a195b897c4b9e3b94c331083885a860ee23d88618d7409444e57216a17db88722195c49a25104cc485a85de5719885f4e9288e45b00216a17795c36099eb28722d13ca885a85aca0318b600ca5f2041f12216a16b18cae096820466270788485a8600ef5012df6d05f9ec7264216a1803bd404b8fb414a390d83885a85404b1689e00be2b8843712216a1538e44e21682e0a21b07b6c85a85f4d65c17a0cd05f0cc4e08216a17d3b940578c3294c391683c85a85dcd65c149c4d05f0fc4e08216a17d3b94081893294c691683c85a85f4812583e18a63195c42b8216a1954014c1b9bbe9407b13a2085a8624ee5015e30ca5f2047263216a17118cae2189341023313c0085a8625002b8b63f06408e44e70216a1833b9023989340e057168a085a86610b2983e7706708e460ee216a19e418723098448fa5f07a0885a85dc7d1983e18e2318fc6113216a19e3451e59983a1067d2fa0885a8655007122261186b208040e216a18038910308c329045e048c485a86848f3e826610c4198860fa216a19e4494c30a13e97c4c078c485a85f4d65f02600e8530cc605a216a16a98cbe09803411e3307c0485a865506500266100530cc6060216a15c1f0bc0f9e2991033184b085a8624ca1703a18ee6b08802db216a1863297c287d3a1704c1716085a865512380ea6118321004026216a16b2f8d24c77281044005108b0b6d403f17bb94c4c1d00084085c4a6190bd94be290402642502822f022612a319485f2b196a28c328a42d7d3b8b0220890920be97c3f1147d40520781c8440684e23e0b67aee440a016423052a6a8e04530651601c0b211817d2e05a0e832f8500207108f0ca9707c1ccf54c632c0208448654b83d8e67aa03196024425027b1c8cc44632c130120b211819db586622953b8981005908d0c01327c293e94c82260208448600b80d84218a72c0e80042044e2530e85cd05f948201221261952e036099ea80b0330010811509acb83e4f5dca6410308468654e22c06e7aca290a024424c52a5c0c8373d5016010072110280188a41b7da08f8380010820d094a5e144dd7052170388480677127d1625518861481e42402ca5c14410e2500c852122128177298a20f6b2f87e220990940b89323f173597c331103884785f4692b83e00631f8a022424830c6515c7f0674130660e211e1952f896089e298642e0410890be9c23f04d09a0330781484305c4a71c09da2b82903824424c2fa5c1441f12538cc4e13212816b188ae21652047e270990940bb96257742f902621998c65a89a0b82006dd0a7258401042242e24f89c1ee85288812132128189280c6577daf9023906108d0cedf45104caa1839108388478655122b8fe9306288cc1e424033c6a8cc432b7115c1e0a2118195384f6399e340c6510910930c2da03f16c01dc4b078448490624be1f8263eb81c83c1642302fa682f87f1f652987213212819dbe85a279547cae4b00108114ee008f29cc2247d2f83884785dcca41025c4d0310c024424c2ca441781ed531960601121241891f0b13c8c208a542192a1984487f3c831a4a47c192a1801f0672a861a4a542192a189130513c8c1484542192a1a11301330860fc4506192a18c148454289130513c192a18c1305d0c7716044e2192a1980cc45426517812ee192a19e22013308618c50fa192a198448f93c80220a458192a16818c4512651f0130c192a19e400bd30891305c22192a18c1f0bcfa7722098ca192a19e3e9c52a89431a100192a1891605118741485cee192a18c1485d127716050e8192a17728110ca5c1a4bc33192a1892801d18530e44459192a1952e0a54253160040e192a19e400c52a8c1f07259192a1a1430c73c891a40408192a195388d33077208042d192a1952f845425018c5c69192a19e44805428618c1069192a198460c72a833a0d2d6192a1a1418c72a892207e58192a19e1a4a530891f07f06192a17d2207f1853188bcbd192a195130513c7d1604512192a1500c85d2a5f0e04542192a1952201130741885cee192a13e0e0050c311481112192a1981601d2a830e050fa192a1a13e9d12a893b8502e192a1a10c8513c8c148050c192a18c449a142803e9d12a192a19e188b12a8c1f064fa192a1a141971308c3894cd0192a1a141a01308c449ace8192a1954622542803e9d0d0192a1982e0c542502200422192a19e354533074130203a192a17d388b1186b190a470192a17428066ca5f160122e192a16b1481300710fc5f1f192a1772081f426b18c5f2b192a19e47c4549891305e59192a1953b84549652085e8a192a18618c7f183e0cc1e28192a195419c530893586639192a177280f8d05f1c09840192a16829898d6501f0a482192a165208212a711c05349192a18c190a4fa711c0b0d6192a1a122021305c1c044a0192a195461c54286328b04c192a195419d1308c3586438192a1742f8d2ee5c18c1002192a1712f8d2ee5c2081027192a177340b0e86b0e05e0f192a1651f0bcfa772209918192a1772209918651f0bcfa192a15c1305ebe3e0cc5263192a17734098db650e05e02192a16b2e05eee531600431192a1a4b58bd3077298b09f192a1952e0bd305f1600408192a1802f8531f501601038192a1410c81ca531148109f192a1742e0bce25f220b082192a12f14852812c1305e7b192a18c2806700652e07ed6192a17429812d65c0e45e5f192a1501f0a4d05320898d6192a1982e1052a7128110ca192a17734110e86a9a45e0f192a16822098d5501f0b0a5192a18c1781f12440fc5e83192a16b1885efa772081f12192a17729812db500fc5e4c192a183340c6fa6b2207258192a1981f0b12b8022098fb192a198208b12a80220a4fa192a189400990c7da087264192a17734104e26b1a45e10192a1a118c213c380cc444c192a17d2209918651f0bcee192a18c34194fa773a140be192a15020820d65c1a444e7192a1318fc5efa349781eff192a19e2087f426b18c98ca192a18338873126b178122e192a1652f910e8501905a09192a1651f0b0d6321305010192a19e298c92a5f1f0202e192a1953b845426b2645aa4192a1863b84518711305a57192a1711c0b1186b190a4fa192a19e329052a711a8983a192a1a1430d53c8c2081227192a17728104d65f1a4440f192a1772e01f186b2f81300192a1500cc1ea631930127c192a17d2e05b065f0cc5040192a1770cc44e24c8fc5aa4192a17d388b1186b148040e192a15f1a498ee501f064c9192a1a1298652a5f1481c2e192a1893b80518710c85a57192a17d3a05b06652f850a7192a15320864d65f188a4ee192a15f14804e2530c85ad5192a195388993d6b0cc4410192a17729872d65f1a4a482192a16b2f8a4ee532087269192a16b2f844ee502081e69192a17db887f186b0cc4427192a1770cc44e2650fc5ad5192a1983b81f3b6b0e45a4a192a15f0cc44e24c8e45ace192a1982f8993b4c8e45a00192a177280f8d05f1c0360f192a15320475305c1c0a549192a1501c05118531a8370b192a177280c8ca5f1c07440192a1650fc5cd65e8cc36aa192a15018c5cca5f20812e2192a19da80bd305f0fc360f192a16520812e25018c5cbe192a1a118c373c652081cd6192a18c3410500711a45009192a153208bcd65ea20a4e7192a18328051308c298373b192a16a8e050d02f1601c5f192a15f9481ce2530e05ccf192a17d2083712651f05cef192a150190b0ca5c20872e1192a15f16050e85c1485ce2192a1741485cee410e45069192a1712f850ee5c1481e3f192a1771601ed65f0fc50a6192a1500b81ed65f06c12db192a1712f8b0ee5c2087269192a183328f8fa6b2203627192a1a1298733c501487e4c192a1711a43742651f0132b192a1712991137682e10531192a171280c6ca5fa08725f192a17d3b83718651f05a88192a19e3e911308c1f0c669192a16b13012db501441eb0192a1711c0bcee441442027192a16b2f874db501005c1b192a1500fc5118530e44512192a1893294cfa6b2f8442e192a183328a2fa6b178442f192a171298d2d05c2081c27192a171280c6ca5c2081027192a1863b91118711f0bc52192a183190990c651c0aee7192a1a13a0993c7715c442d192a18c3a05b127715c5052192a17d3881f126b1905089192a1863a04512711f45083192a1740cc44e26515c1ed5192a17408812e2688a01ed7192a16819080fa6b1a87500192a1680c81cfa6b0e01100192a17d358d3006818c7e39192a180388af0674144120f192a1803297d1f6b280643f192a1953a0973c7d358af06192a16a98c12d0408cc1e52192a18012c1d0c530e05cbf192a18634081007412c2027192a1772801eca5f0fc1233192a19e340c92a711a89651192a18c340c8fa741c07440192a1803888106741447457192a1682f902e2531a85a10192a18c190970c7d1c0af06192a1863405d007712c203f192a18c3294cfa74280e06a192a1530e45cd65f12c12db192a18635472ff7112c1e21192a18632872ff740cc3626192a1983294d2a833414100192a1530e45d005f12c1f0b192a19dc01952a8c3403628192a1953b94142803297d12192a189328f7007118c3609192a17d14473128012c670c192a17d9ec73005018c969f192a1980fc5d426b17812e2192a17d1787f067712c66db192a1803b81f186b2f812b8192a18634073007412c1227192a1832f8970c530e45a09192a1953b94149803297d19192a17d3597f2a863b94d3b192a1803b89718681ecbc88192a17d388d318682046657192a13495c44a0408fc50a6192a171298f6d65c2049657192a1a1359712a8c3894cfa192a17d2f8f70c5318c5c10192a1531a444a0408fc5057192a18c2f866fa772e072d0192a1801c09718531ec72b7192a1863405d007712c0431192a1803b94d186b2805e29192a195430d3308c1ec6657192a18cb581300772e01ebd192a18635873007112c1e21192a16b18c5d2a779ec1f3c192a1833405d006b1785058192a16892c4f01741443712192a13210036ca3512c20d0192a1833b8370c650fc5a33192a17d2e0a312530cc4e0f192a15c14436e25012c4ed0192a16da9cd2d15c1ec7e58192a15c1005b375f0cc4f2a192a1a112c4f2b8c14436fb192a18c204970c3815c4210192a16512c42fa681443700192a1952e0113c5009c041b192a1951a8373c501904eb8192a15f2043712501ec5b00192a15c1005b065f0e84f00192a18c2f821125c1c05a81192a1652e0e1186b280c900192a1501f020d05c1c036e7192a17728096d05f0e03608192a1803591106681ec4e1a192a18fb40f700779a49639192a18032896fa681443621192a1683297efa773894111192a15c18c5abe408cc4e51192a195340373c803284312192a18fa9903065f9c04210192a1802985b06682fc4ee9192a170a98d2d05f2047e5e192a13d900746a2892c2021192a189298130c500841e1b192a1742985ad05f15c1c38192a1500c81ca631130107c192a1a12984f2a5c1c04264192a1742805ad05f15c364b192a189359710c74298a24b192a1891905afa5f20420a6192a15c1a8bce85f20474e1192a174280c4ca5f220705e192a1501ec42a6351443640192a1890e037427d92c112b192a1891a45b005f2041ca5192a18c3405b007715c4251192a1408e04f003115c42fa192a1501ec4300532043706192a1682e036e85012c1239192a17d3b8751868190bc88192a174190373c652202137192a15f8e436ef5012c12d0192a18018c42fa408e44e57192a1803a45b1f6b15c123f192a1500cc1eca530e412d0192a17d14437006512c42d0192a18018c7efa6b1a472d0192a16da801ed65f8e4365f192a180afc1f13530e45a50192a18fa804f49802fc4544192a18933d70ff712f84e2d192a19e4604542891304e51192a194c619f427fb244e21192a13195c12811c8cc4e51192a17429cd2d15c18c7e33192a195c1c1337808cc4e57192a183b4571017129c4e21192a168ae01ee2538e44e51192a1982f8672b5c0e45a28192a198b5c3737689ec4281192a19e3441330710e43650192a19540097307d1eca281192a1538cc4efb5c1441f12192a16a8cc4f2a7115c1f43192a15314436d65012c42d0192a18928097015f144362e192a1952985b377d2f84f19192a16b2f84312772984f18192a189280f7005f204362d192a183b4442fb6b9441233192a1688841f126b86c130c192a1772041f426b98c5b2b192a1741a4373b6898c4f2a192a19e1441d426b0e436d1192a15f2043712539ec5b07192a1952e0733c500cc4e1b192a1772801ed05f0fc364b192a18c3285afa7715c364b192a1530e45b065f1481313192a18018c4f2a8ca081344192a19ebbd4143682fc9852192a1680e44f007412c130c192a16818caefa742047312192a1682f8a2ee528e4420e192a189340990c650e44202192a1408fc1337348cc452c192a1892207f18832087300192a1803b9111868208bc52192a18c3587312680fc4e21192a189340aefa742047263192a1a13e97d29893b94cd5192a1743894d126ab4170ff192a18c3297cf9773a140cf192a198ae01f3c5309c121a192a17fb8873126815c1228192a1953403730651ec4281192a17118c9712681ec6700192a1682801eca530e41233192a1830e443125315c12b8192a1863287312680cc3621192a1893405b06770e4423f192a17d2fc370c652985ad5192a1892985afa5fa041e64192a17d3b90312681885a08192a17420473126818caefa192a18928096fa588e43602192a18312c04fa6d95c1ee8192a18c3597d127729c4e22192a194b88373d65204126b192a1893285afa77a04367c192a183340a3006b178422e192a15c0b41f065f09c1300192a183328f6f96b2043620192a17715c4318681445b00192a1a10e461307714c1ed5192a17417c12e2448e46084192a198c49af2b83b887233192a1959781337808cc6109192a170a98d2d05ea0c1e2f192a1530e460a02f1481e50192a16b0e460d02f94c1e52192a17429860ca5f1641c31192a1a1298b12a5c1481c02192a1893597100743894cd0192a1863a14112682e0fa83192a18023c1d06448e0605a192a1893587100741481c28192a1891781d42830c8612c192a18038861126517c1232192a19e419073089298faa0192a18320c60fa4794c1e32192a18932813007118c6090192a18929813005f9481e5f192a17728002d05f1884483192a16aaf8c4ee52a200227192a18fb585119680b81c08192a1682e0990c74280a512192a19544911308c2080207192a18c2f8a1125c0fc5a10192a16814020d61d0b4422e192a183188b12a440fc0a31982e829041c4401783063686545e044c0642f090c730bb8f809861a45e0418ca19818ca52b410e42231c832a711327aca4100463105a0b80db894028050c6b0ac4c42e5f208040e18de1830cc50fa2f0401831b42ee2883dd03f1702c63605a057083587428088c720be8ae1083190500118c419e33c672a710e41431ac3298c12e84fa2b82863585a2b107c494e09020c650be9c4708935cc80e18de16b0c842fa2883c0831943423d8ce7a692881c6340594bf34c7d4064020c650ac4c62d5f204660018c216a98c36ca3d83c2231c830c64a0652e23e01463305d0a604c05700f020c650be9c41b86344420718d01a112c133d1f8841031a42ff7788626d01683c6380618a016c197e1b040c690a94721b501441e0a18d61892945b065f09c1631b03182983e243f1803063685328207a94c630058c6d0cf1945f953bcfa0118c4183188bf00478fc0e31a02ee53805f6be0701063286300f890fc505210ea13194a247c19c3043a84a409680cc44ca10ea1890ce1863291f043a84bc09980cc5d2a10ea1890fe3052078a043a86182289130123910ea18c20a24692c0e443a85ac39681601e2810ea1a118e55123841c43a86007c8634104e210ea19e1a6847c1c94843a86850095448d26310ea1741a5dc88040b443a85702e5f160043210ea18c17a0cee2c35843a860c627d2207e5910ea11908a244c0143043a849802860c8451210ea12f03a0c381740043a8464287d160110010ea1800a230d0173b843a8624287d3a044ca10ea18003a30d6043a043a86182289130043210ea15f0e1dca01932843a860cb886299107c10ea1860a6304c048e043a85b62f771f0207010ea1710bddc52080fc43a8600527d208746410ea177299a0be1f8e443a8654d5983294aa010ea12c026003314bec43a85f62f95c7c534910ea1800cdf658048a443a8656e2a1340663810ea1954327900198e443a8570405f160202e10ea153131407c201a843a854c826b2c4f8db10ea1861c2307b0809c43a86550c9e400c86a10ea18918a30821916043a86544c9e328b0e810ea16818d947c0406c43a85f43880188a48210ea11c08a844c04cf443a8630a07dae0703310ea1310bddc7c0136c43a84c62f5f1f004aa10ea13e00a186217c7c43a85040e52988449910ea1a1432791f713bc43a85a063651f0724c10ea18003e24a504ac443a857c52588e45e0910ea1771f1b6691782443a86302f7d3b852ca10ea1770a630ca17be843a8624698c208725810ea19544a78fb411f443a86785e982f898a010ea11c8bd7c5204ac443a85040e6b18844ca10ea17d02600331797c43a84e02d7722020e910ea18c20a24702c10043a8624708c208805810ea15f025706a16a2043a8504098019044fb10ea13188994820433c43a86188183388f8d710ea19e20661123e40443a85dc02711885a8110ea1711f218d04140043a85dc0f740fc5a5710ea18fae2930c5f4f043a8678b8a4c317d1f10ea1951f27afa4144c43a85dc298c3285af810ea1260267a391150c43a8660be9e280bc4c10ea19506e78ca173bc43a85ac6465208202210ea15399194b83839c43a84b0105c1005cbe10ea11983cc63f049a443a86541b9db285cee10ea1a12226f184141c43a85a03365148122210ea15e82570691722443a85a01b651f0126410ea19b94a84a62f2f443a86845e9847ca50110ea1a135a6eee4123c43a851e0e831885cf910ea177009c4621720843a860c627d2201c2810ea17d83a0c620d9e843a854033652c472e110ea1198ba545e04cc043a85ac8f833b9051110ea19e22260e83e34043a8624d6833a0a25710ea1380a2307c0843043a84c8217d208210710ea17d20a00621081c43a857a885c188bc3310ea17d2e230a6198fc43a8684fa95460422710ea16da99acb83e22443a85a0bf77298120e10ea15c0e57c57048b443a867822a11301e3f10ea17103e24d604c0043a85704c86264aef810ea17d2e230a60103843a8600637d1ec724b10ea19e41e550c0780843a85ac32651441e2210ea16b15e0ce828c4843a8660eea13405a2110ea1770c994be1fa9c43a860c698023c7e5f10ea18935a00e2200e843a85f47b80190963a10ea165041ac641120843a8594707729cc8bf10ea14092cf6571089c43a860c69802041c2010ea1803a224d02c14843a86003f8fb5872ef10ea16b02600e207c4843a86243f8c1441e2710ea19e34260e82595c43a8594a67d35540ff10ea11c8b57c5704ae043a865506983e9acd010ea1348b9dc7b04b6c43a85402e802f8451210ea1408b8f65e1113043a86001b862805cbf10ea1832c618a6409f043a86302e803b852d110ea1833ba30d647a2443a86003f8c35872e810ea16883dac390d92843a85a03f6b1a4967b10ea16803ddea604afc43a854c5e832fc970c10ea16b0e600ef1fc7c43a85a00f6b0e4425110ea18fb5a00ef1f8e443a85f6e289344663910ea19e146551225be843a85f4e28935c664010ea128841ac3a10b4043a86847b9e1a4a23910ea1689f1ae690d83843a85f6b88c29cc87010ea11d06da24b0835c43a863021a14044f3110ea11d09e6257084dc43a8654e99eb284e1b10ea18309e0088071a443a85023f9b9a4a33110ea1531a5407c1f93043a861851889ec666210ea177a99a0bf200e843a863ea67d2fce06410ea125842184010c4843a85dc81709c05a0f10ea13d95d024b1388443a860021893404ee810ea1803a224d01388443a85d0a6682e01e0910ea18309e0057078e443a8618a0802e0985810ea18038a18d02892c43a84c8217d204210610ea1380b5dc810838843a854c647d2e0e11810ea17d38a18ca1086c43a84f6388018896fa10ea180085f451040c843a863021a13e84f2a10ea17714684d62f4dc43a85f451800cc420910ea1350b57c8104ac443a85ac1b651ec206410ea12b826603313ca843a863e81891a45a0810ea13d825b66913b9c43a85622d5f204126a10ea13d8267a6913d2443a84d221682041cd510ea18c14624381382043a84f6088018c36fb10ea17d1ee0062258e043a857c1b9e2805b3010ea18003a30a5042dc43a85946a74280c8b810ea17d2c624a6321c443a854c6a682f8e0ee10ea15c12e18a62bc1843a85c42774144123910ea1952066064288e843a854c1b5012c203a10ea15c1a9d0a03232843a863e10861c05a7a10ea17d0ea0064259ec43a84741b5012c20a610ea17d1aa24d03238843a85a05180388970c10ea1a18267a391092c43a84a20fa18fc4f4910ea1a109e5518113ec43a857022712644ec810ea17fb8a18cf409ec43a85d00967ae01ea510ea1710e624cf19be443a86789994af8985e10ea1860e6244c0488843a85d022893284ef910ea19e0ce54db1cb3c43a85020f8318c42fa10ea183ba224d71388443a86563fa4b5c66e910ea19e0ce56db1cb4043a8624a77dac41e0210ea18635a0ce23da0443a854e2d9baf8373c10ea19b9ee790740c4843a854c2d832f8431210ea194c3279061990043a860e218935c4ee810ea18608602e20db4443a85a2be7729c723f10ea1838e663121fd0843a85402767ae036db10ea17fafa24a02f14c43a86541b9eb284ee910ea168145ac391083c43a86621b9e2804eb710ea18003e0c391395c43a85943977a8066bf10ea1803a626d01388443a86003f831a4a28110ea11c89e005707c1843a861827802e036a010ea17406e78ca13ca843a8600e88c358723f10ea17d3a230d0319a443a85dc57740fc5a0f10ea17729d94be1f8c843a85c4276b2e044a710ea18309e0088081ac43a85f41b8632842e210ea1650b652ee0dcec43a860c217d2041e6310ea17cba224ca1388843a85d051710e44e0910ea1890cdf6e21cb4443a85a0816a9a4420e10ea16a9a5a0811f94843a85940968190367c10ea16aae1c4a72b94c43a867a27952e0369910ea18629a0cb82595c43a85dc21a13405b3010ea1980ce545e048b843a857c025c18c608b10ea18934200e841a2443a86188280388f8d010ea183189f48f1f98043a863083891c0b24010ea1801f618d144ba443a84b02241130507c10ea17414a24d02c40043a857c5289298bd0610ea1980ba545e038c443a85ac28681601c3810ea153005f4be0747c43a84f8019e188514910ea153189327c0706c43a8570a6411305e085f280f85829038043131ea1652f902701d0e9dca035190ae510809cc7a86250c6b23ca60283401c4e23e8c860d131ea144a0c7e39198c0c4622f964a60f04800c7a85c4e25018c7eee6b2f90433110245c53d44d65f188a41b04389407c190b81c0f31a0198431f43f174f20d00770cc50e829aa1411f07e33149a4c65829130203929aa1a14a8f85e084f260821f8cc5e3929aa177299108226389407c38178b03a29aa150208662d144a97c8829088134329aa1682f910581132970821c8b4500229aa18c280c840173e97c702c0e8364b29aa16b1a4c652173b94c82410cc10b129aa16b2f9407c293b94ca6410e4360e29aa18c298d45e114197ca03814450a529aa177281024b13b417c692b944363929aa15398c962d04b417c811986c1ee129aa18c190a2400dc49f670258e84f0129aa189358c65704c3194811c89c1e1b29aa18c208f80801430d2632c1480052844e2501f0bc0e77299104c0482ca5605c4a6319305ad65f1f066220894b20be9c4a0190b60cca5f148040829521682f904330db29707c1c8b81652b0342863a104019e449c46217030a568654882908a84ca4117850ee216a1651f0bc58953b910522650885a85f4d63493230ca531ec72b7216a171298982f77280f852081a485a85acbe44149c4a631978b033216a1a13e87210984487e331797885a8654e21f8be84fa6b17812ff216a1a1430d42d98449dc7c0835c85a85acbe3e0fddca6411301e22216a1a1328f858953b910522617885a85c4a019039acbe1c088042e216a171298b01b8635940521440485a8618e22c03e24d65c0cc3699216a18c389acbe863b9d0a62892c85a8594811c8a1f4e83495c4518216a1863e8e03a8c400c84b0809c85a8661006b12e5506681ec7263216a15c100421b8928096270840085a8600be4086e18a0319445a33216a1803b9704b8c431a0be28c4885a85404b168420cbe1d0843712216a18929cd22d802f9023f0d92885a86244b1683e0cbe1c88436a0216a1689ecae216ba0472270d83c85a8624d65c02618e25009c1e1b216a15315ca21b50204963f139a485a8661125309e55065c0e44233216a171220643074208bc4c0112885a85b6a02c03dacbe2602418423433c410a684702c1301e3f196a26b2f8742171340802e0190840c01dc4b07cf1a03f1701484304c64c049f072331114864a86791804d0a18391414864a860ca0144c230a61150864a865512864f200fa7134064a85f4d65f4aa24ee5350864a8684632c4f2308219c3064a86844c174f1dc58113a064a86845e144c230521740064a868500744aa3112683e864a86305204c01c43f1435864a8684a6264f14070291a864a867869014c218630741864a86247c1fc30d2520782464a86850c144f23052010c864a86850631caa24880709c64a861863044f224690150864a8678690150a18630444864a868463044f224690143064a854c5811281043f141a464a868432044f224380143064a8624ee14509f4e8174a864a8660e8314a9dc88040b864a8655186850a00fa7444864a867906804c2250c6b38864a85f48826419947c2c35864a85a07017bb94c7c04aa864a85948204ca9c46914d2464a85aca0193294c58040a064a86568207d09ac6317bb864a8624ee04c61c4391796464a85a0be04b8940391794c64a86783f11525044c07a2464a85ac6317be9dc8207c4464a8678fa04cc2186317a3c64a8660ee41509ac6a1683c64a85dcb811461c4a016bfc64a85dc8119b88c63f1683c64a8654e216cc1dc82011a464a85dc82014a9c46916cc064a8630e253419dcb82917864a8654e2264f1ac331103c64a85c4ca073b9ac331117c64a85c4a019b297e52048bc64a85c4a0193297c52048bc64a85aca031b294c820408464a8600d647c19a0821708464a8600ca143e9a0580d92c64a85c4a6173597c52010c864a867aee41509c47c1708464a86550c774edf4e21708464a860ce23e431ac8f2917c64a866063144f1f48804c3064a85acbd04b89403f1714c64a8594a64135940631082064a860cd041401ac881089c64a8618e811449c44c1414864a8630a626431403f1402464a85dcb831ba17c701990064a8630ca5f3e9dce85034064a86004b084314c3a172fc64a8502391998cae510489c64a86006925c7da07b1cbbc64a8600ee5c461c4a01708864a8618a014401704b1114464a857c692bbb970811cb8864a857c3f0dbb9404b07b4064a8654b810d094c64139c064a86245e084197c3a10a7c64a8600bf0dcf63ea013d2464a860c7010c7d4c81082fc64a8660be13ca9706a1699064a85dc8113ba0c451168c864a857c81074494c6916c0464a857c8107c494e6316bec64a84c65104a0472331395c64a85dc5704c61a03316be864a8600a616c19a0be13ba064a8624d65c401d0e253b4464a85c4a02bb417081261f064a86243f04c61c43907ba064a8630a640d0a0cb83e4f464a8594b804b8940331394464a857e2107c494c2d04bfc64a8594a61cb4140631f9a464a85705107b894e3913b4464a8660be13ca97039168cc64a85407c10b414c810db5464a85aca010b414c510d92c64a8624a016bed7c810499064a8624ee50509f6d05f4ac64a857c810dc49407c16c0464a84703218188bc4c041e864a850633183e91e5304bfc64a85a058113a14052172f864a8660b8318e05c22a1280f85e2c020044b31ea17414404e2190a02431cc34283401dc2898461f4e21f8b8665354312682984e1b833a1407b108850253542a02929872220788750c301f3c8300a5221d432a8c509f4582908750d08652a890e20021d4300014aa18089e08750a0804e2310b9dc21d431871449dcb85f0875098851183e00a1821d42ca043a140025c087508e852a02c0414a21d42ee293887e2f0808750cc2193c830241e21d42d614b28b0101988750caa31427d960a621d4342834c224703508750b28f6d6321308221d4342324a9c4706b08750c60210c380a4fa21d42d619328b00f1488750b28b0d6190a41e21d423217af8a4025888750d0a0d30890381021d426311329040f6b08750b58c4ca410fca621d423f14c60980f8588750c48b118410e4d221d4342444c230828008750c60a5427d1625421d42e2383b904101708750b58c92a711c28421d42d619ca9c440a188750b88d2ee410245c21d431816c19dc286b88750a641ea6318890621d42ca3e340c84c1d08750ba0c4ee440c8bc21d431f01430c42d3d08750d09f72a8c0884e21d42be1fbb94a396788750bb820e21f8b4a021d42d611329040f3188750b58052a7103e8621d42d611329040e3108750b5844ca41040c821d42e253b5970221388750cf5052a711f19221d432a384edac646d88750a2066b8319797c21d427c19cf4c652a188750ceda130771f11e21d4306313e9020e1088750c30c5183d8084e21d42bd012e0c42e4488750b281cd63106cf621d42d031328f8382608750b28f8d03106c0e21d431801430c4283e08750b5898ca3d8fcc421d43422f4c1dc5167887509005cbe288416221d42a6173597a287388750c487f42830e66021d42ca28b5866220808750c614cfa5c0380421d4318533e970703208750be81f06318a11021d42a6173597c287408750bb971186dafa1621d42a032329706a7408750b88c4ee408085a21d42d631328f60e0d88750b297cee538c87e21d433c534dd7c4b2f08750c30d53c801925421d4342804c230824408750bb8c6ca5f1c14e21d42d019b2896090d88750bb84542650ba5421d42d03db58d24b1f88750c001f061c8b8bc21d42d007b5872282c0875092c5c7b2f0a11021d42f95c43132270d88750c60c8fb5c1c14e21d42e90dcf594279508750a9866fa5f8fe3e21d43001144940275b88750a8004ca5c021d021d42ca07b58c61b3d88750b894cd65f8845c21d42d05f3b94c080708750a8096a61c06c1c21d428119448c4578c08750b405b30770868421d42be13ba14a2d6a88750be9711853190e021d42d028b5874210808750c01c5126b0e88021d42a62bc19704b8608750c184f002b8407421d424b139ecae214088750c18d50047900be21d43075c4314e270d88750af845124c8b5f021d432a744f194270d88750c6103123815c8021d42ca3db3cc61b0408750ae0370c5389e0e21d428119b88c65e778875098c5abe408096221d42a713c1d701b86087509441f121f89e3021d42d019be9c4398908750be81f06318850221d423310be8a20980087508e45aef2b825d221d42d013c01d2218988750c30733c800ce5421d42d61cb40a20f1088750a9c66ca5c0fdce21d42e81fc61ac398008750c4932fa5f0885e21d42fa71449a0643508750a0473123495e3021d42ee503297e693208750ba043126809e0021d42ef503297e391988750ba140ca5c0e46621d427d19c30c4538888750a3c1f06318c1f621d43423ecf0c4531908750d0a012a890e06421d430c293e9c44c6508750cf1a130741f11021d42e8173597c285308750b2820d61986c9421d43308c50a00572888750d0a1869174f230ee41025d042d42ee5316044ca5c1487e2e1990b50cf230d00150a18ca1c8a0a642d433c7d208212a89430e02f8f90b50b894c2f043417c52070086242d42a03e178b0a544130722f0790b50d08c64c17cf1f4692f089fe42d42e25318cb0d65f220a4332f10b50c19a0ca5f3e9d0d6500b44e42d42ca5c1f05ad05f22098021c90b50b294c8216be9acbe4408a3242d430c6b1881100741ec1c021390b50c0080210dc49404b138417042d43007d3b9712a8c431a0be9e10b50c49404b16c7d4c811c86ce042d42a53193012a03e0cc1e12212616b2f8a40971280802f0910940b88c63f16bb9043307844849057a82198a17063290b81c423c30c6b15c45067113050122126177280960f682fc7e1b0790900b41403307bed4c390481084286854283328b002984aa30e21f8880e632034253208bc33144dd7069291485c07319018017851308c1485d42192a189130133c800cc452a192a19e1784530891305d00192a1a10cc512a8c1481300192a1a1328f93c681884408192a19e0e00530860c81d06192a19e4480542860c81038192a19e3e85d2a862f850b8192a1a1401d130893b8b05e192a1861005efa5f1302099192a1711c0b1186b20866f9192a1a11f01f3c410fc5e5f192a1652f910e8501885a07192a19e3b905426b2f8f8a6192a1860c85b065f13004a7192a1982f8b12a5c0e45a02192a15316044d64c94850c9192a1652e012e2500cc5052192a1500cc1eca5f0fc12ee192a17729904d65f1a4a439192a16514812fa710e4370b192a1833285cfa6b178364b192a12c1481e821f8e45069192a16b08412e2680b81eef192a17429904d65f220422d192a1712801ed65f088122e192a1652f812e25018c5a81192a1863294cfa6b2e03627192a17d2044f003195c4239192a19baf84f2a5c0b41e02192a1683297cfa773a14118192a17414437126512c4efa192a17d359710c652984e1b192a1773894d426b3417f31192a1740e443126815c1f06192a13197c12891c8cc605a192a13497c1e891f8e4605a192a19e4620c52014aa250c1f8a02252c8318651eca4337d388c65826038a5785ac6310b41040f038c680cf0c63f04d08f8391983ca442d433c38148454241130802f2f90b50b88c63f17b597c69290093c42d432a682e0bd3077298b0020710b50c31acd02f41a00ee7112e2242d42ca4092c4ed03195ca21b1c90b50c49407b25c314c6a2886c2042d42e81fbb8b00f1708750cc0c72a440204e21d42580440064287d087509781130190ba5421d423817400bc0e8308750d085d2a770899421d433071509aa090708750be8990c65149c421d42fa07418c42f4788750be9dd18650bc5221d43302c4a910393188750a0866e231161ce21d431238461040f13887509781330198be5621d430c31c48f8332908750a805b305f08a8621d43186b419dc582f08750c317d3c8fae29221d42d634b41043f2908750b2904d6320882021d42ee31b297c695008750b2904d6310881c21d42be0dcf1402e9888750cf141305f06c5a21d42a60da80f8103588750d08672a710fdac21d4232172f8a2025888750b5842e2530b97e21d42ca5fbb940020388750be8af06198a02021d4300653e9aca05308750c1875002b8404e21d432a38509ac647108750cc0672a2b8244e21d42ca5fbb940643488750c4804fa71021a021d43120843080212588750a80af305c1327a21d432a444c0c4270388750ba012d05c03d4c21d42330db2896106b88750b88f70c6b2060c21d424b04b40661b6508750c6103123495c7221d42ee40b88c42d0108750b2896d01906c1021d42ee353417c705308750b40bd307712e7621d42ee533417c703508750c18d300408fca221d42e804b8872272888750b885aee40824d221d4281139ecae212588750a80f6a53486c1c21d424b04c3072218908750cedf52a8c12cb021d43000dc2d40275b88750c6066fa5c0fd4c21d42a619be9703f8c087508e442d02883dac21d431816c19dc276b08750cc1952a6aa814a21d434919ca9703f5288750be87312680cdc421d42a007a98721b25887508fc5aee2b83dd021d42ca1cba140335c08750bb84f186b0b60c21d42b80db6d40276788750c197d12538b44421d425304b8872307788750af804b8190c0b421d430641c494c8f5f08750c19a1307d35a5421d4342260a279182908a243254312500a1f4b81c88866325432a861a685003e0084232543308635a79068038a2432542b819021d0be1c009dc32543427d02255121c0bcbe32542fa5f1a630a0318bc5232542fa7703e30d6318bd1232543308935a79068038a1832542a0410b600be4408a3232542fa7420a24ca3e16098325430c680ca00e8258084e32542ca5f1c1dca0321007432542d02b86dd0a0258b57c325433c410ce54e2319319432543122b82618811c89cf63254318740b624ee2b89ca232542e2501f1a0b841130b032542d0500cd94a61c8241e3254318682f9f4ee5c0e46632542572882502391989cc632542831c0c8c4592982052325433c8c3e85d2a89431dc287110b50cf23106014c218fa74039a042d42a03e0b81ebe5320836095890b50cdd7052175094c5e2c0247042d432a2b82260321404863985f4d65017a0d00652f8970b216a17d3b9041ba1328f82e0290860c601112348a10621d43307d4aa0cd06b08750c1811308903a8421d423814460a4088908750cc01d42830222421d4318013e9700e5308750ba105126b2220c21d42ca08358c8294488750be82106320bd1e21d426917bb8f8086d08750bb8a4e21c0bc1221d42fa074614c025c08750af812b81c8bcb221d425807b58722968887508fc5318260421821d42be1fbb94c326488750c30c5183e0085021d42fa41400c6521c88750ae0370c500a20221d432a894f1f4512588750ae0bcbe440ccc621d4318533e9703f1988750af8973c5317a6e21d42a00829874222908750be873003192cf621d42fa1144994287408750c01dd18680b85021d430c28c01c44b6808750ae0370c5009e0021d42d65040194a67d08750be9ad2a833426021d43000841874272b88750b4080e8530e97021d42b8384614c647d08750b2970e850190d421d423910c4896098608750bfd7d12500b44421d423f13c60a20f8908750c0096fa3d8e4c621d431807c487e272888750ae07f18530cdf421d42b810b894c276b0875095c1f061c89e0021d433c16ca57c1b4c88750ae0373d5009e6221d42fa7143194522608750b2970e8538cc8021d4330264f1405e5f08750b88b0d65c1494c21d432a890a284fa740b9dc32543308618e7906348081c32542be440a1d0b83e0b5b6325432a8022260fb41160a6325432a7118e78ca410cc9832542fa6b2e255187129a8432543187129a84fa6b2e254325432a833ba84fa6b0b44232542d05f06dd0a0258b4ae32542d02b86daaa02589d4a32542ca2589df4d62b86e0c3254312500b600be4086cf632543006b12e0cd03d9450232542a0290394c381482c636057063290b57c82198a02242482fa07418c4284408750c61c542863a27821d430c044f200029508750c605d00770a1a021d42d05f3a1402f1488750a0820d6320899421d434207cf0e0223e88750d09ad2a711c0c821d432a07509ac027108750b2904d6318881e21d433b654a9dc4c2f88750ae0a4e253161ac21d42e819b88c6584108750ca87f426b0cdc421d43184150a00889808750b88990c65145f221d42be143a14c2d6a887508fc5118290422621d43186b401d03f1c88750cc17d3c500b43621d43002f418722e0788750a9872a02583c3621d43065c4314c572588750ae05abe2b8086421d42b816af8ae102008750b2872d031930f821d43000dc3140275c08750a8042d05886db621d432a0dced94277388750d0a005e98460a42e140c950cf20c0298430c60e348c950b28a40971280662f5f8c950d0a0ce89846224d6800c950caa2469984610463440c950ca9c40fa1358c609348c950c61a082803b910522f0c950cf23052a13e9d04c650c950be9dce88c34194be500c950a0470323115ca208138c950c31dc818c388f62d138c950b294c6968280c63f1c8c950be9d0a08934194b8710c9509ec66213194496091c8c950a0466273195ca2091c8c950be9d01b893289627288c950c19dcb88c3894c5e290c950b28f82e043417c820d8096242d42fa712801f06652f8a4092f10b50c60a409a14006628950c950c614c08892807e28298c950a08662831960a4091c8c950b294c096b2806621288c95099080287d1a8ae107f8c950d08133071039aa21d42e217bb8a4021888750c4866fa710e5a021d42d6014a9c40ea108750a98d4a03e03c3621d42b816af910093508750b58c4ca410384421d43062c461ac5e7708750af8b0b81c8b81221d425107b5872226888750a2004b8310b57a21d4299143e970228988750c61a100770a05c21d43061cc00ae0f1388750af820b8200b4ae21d430c68401c44b2888750c485b1f4083ce021d43120143064212588750b88e1426b1925421d431277461c4be5c08750cf013308603e0c21d425107b5872216808750b881d426b0266221d42632f2f902335888750b4036ca258246621d42d013c01d0218908750af812b81c8b4ae21d42ee04b88d22d4088750b4036db500856221d43122bc61023934887508cc4f2a2b8266021d42a025a98721b0788750c49ad06742091021d42ee503297c381908750ca8bc5204cc10464178048410a0033144aa305204d0864a8654b8264f140580102064a8684fa174aa24ee143a064a86543f14d09945807b8464a86850c31cf230821996064a85f48207c49ac6317bbc64a8678fa04caa18391797c64a857c88113a1408216b3c64a857052172f904331418c64a85dc5108461c4401746464a8594a604b414033078e464a86245e832f8a4a610ea1500394c691120c43a866118a1401108210ea19502279000143043a8594586b0cc521010ea18c042183f1493043a867852a11f0726910ea1a103e783f1113043a85c46277208665f10ea17d20a55123e4f043a854c2d832f8511910ea19538a84d6321c043a8594106b190367b10ea1952066063288e443a85f4708c298c8b810ea1652fddca0198e043a8600b8862804e1b10ea17115dd0811998c43a854e276b2e036db10ea17728194be3498c43a860cbe892985a2110ea1652e1d0a00102043a85dc01741885c8910ea18912c5a27802f8ae210da8085a85407c173417c820db8464a86847c9e1c0a44010ea171189dc82010b843a85ac69682081c2110ea1a100a54e20735843a84a202710c85cef10ea17103a84d6014a843a8654eea13285c2210ea1652f9dca0190e043a86242d832f842a610ea1500394c381818043a85c4a0682e0442810ea174280f8d05f220985e192a183026610c07cf043a847e288c1481f1210ea1860a2307c0118843a868408984481d0610ea1198bdf45e04bfc43a8684e89e461c50c10ea14103dac631132843a847e22a1130213d10ea168209ac6a1083c43a857c3f7729872d010ea18c191f4b83829843a854c1b5012c1e3910ea1772e230e25f44843a854033652e072e810ea165299f4d65040043a86785e084c2184017c0464a8684a6264f140521f8e464a85103819188bc58040b864a85f4d61141994511415c64a86004b07c314c39172fc64a86845e983b8a4d010ea1200bd7c52082c443a86547c9e3e9051210ea16803dac391797c43a85040e6b18842c910ea1198a1f45704bfc43a860c4b86298bcbf10ea15c0b57c57048e443a85f47b8018c963910ea189341f4e21c8cc43a85acb8712984e2110ea1500b660be0dcf043a85f4e22c461ac52198fc64a8600337d160122810ea16b2e05eee531601238192a1770a230d016bfc43a85c4a03e34170820d89c64a8678fa95448f88210ea18628200b80d89c43a8654e2a1358663f10ea1863a279187150843a85f43f8c29866b810ea16814436e25012c4eb8192a1652f9dca0319a443a859409680cc606010ea17d3410500651f0a44c192a153131407c1f9a443a861863891f0042110ea16b2e1c4a72c14c43a85c4a66b2e0422710ea11986d944b04b4043a85d04b9e340af3010ea1712fa24ee5c46043a868458014a9703f1129c64a857c025c18c5c8910ea1980ba545e040c843a84f85e441305e2910ea16b18d94820788843a8630be893b970e210ea1770e5a0be1fa9843a86600f9e418130c10ea1502085a0f6b2f9102204ba485a86780295430110010ea1a118e551234c0043a854c69501f01c1b10ea16b2fdc4a61708443a84a20e6b0e044d110ea128841ac3a1134443a85f41b8632850e910ea18913218391102443a84f6214092c4e5710ea1a1298993c501481c08192a1a11625518293e843a85407c531a8360f10ea1652e1d0a0198e443a854027802e0370c10ea1682f9dca61c8fc43a84d252082087e3a1797c64a8661188950a0d007435864a865422a13285cee10ea1a10e661121fc1843a854c1b501f01c6910ea16b0ce54e21fd0843a8655129e3e9047c10ea1710fe84d619ca843a857c21892985b0610ea1351782088200e85e59192a17d28200ca5335843a857c575c0e45a0910ea16b0899451078c843a85704c86280aeff10ea13106d947c0735c43a857c885c1a85a0910ea1a13ea55182916043a86550c9e400040810ea19e41a610c0782443a85dc8811461948216be464a85d0b8413897c882c17864a847e2f771481ee110ea15c18d7c881997843a85947c68190360910ea18c358a4fa711607e33192a19e462850c7438843a867822a1130103810ea1a11f27869290e443a8466226514412cf10ea1833ba30d61689c43a85a0a641359407c2913064a86783fa11301e2210ea1a14327918713a043a868506984487e3910ea17429904d65f220a45e192a129009c43217bbc43a859409680cc364b10ea17708a84ca16ca443a8684d6953887e3310ea15306d407c079a843a8618ca7d388362110ea129025c43917bbc43a84f822411305e5f10ea1
def t333 : ℕ := 0x29c4829b7729aaf299f02993a29884297d72972a2967d295d0295232947f293db2933729293291ef2914b290a72900328f6828ecd28e3228d9728cfc28c6128bc628b3428aa228a102897e288ec2885a287c828736286a42861228580284ee2845c283ca28338282a62821428182280f02805e27fcc27f3a27ea827e1627d8427cf227c6027bce27b3c27aaa27a182798f279062787d277f42776b276e227659275d027547274be27435273ac273232729a2721127188270ff2707626fed26f6426edb26e5226dc926d4926cc926c4926bc926b4926ac926a49269c926949268c926849267c926749266c926649265c926549264c926449263c926349262c926249261c926149260c92604925fc925f4925ec925e4925dc925d4925cc925c4925bc925b4925ac925a49259c925949258c925849257c925749256c925649255c925549254c925449253c925349252c925249251c925149250c92504924fc924f4924ec924e4924dc924d4924cc924c4924bc924b4924ac924a49249c924949248c924849247d22475b246e42466d245f62457f24508244912441a243a32432c242b52423e241c724150240d92406223feb23f7423efd23e8623e0f23d9823d2123caa23c3323bbc23b4523ace23a60239f22398423916238a82383a237cc2375e236f02368223614235a623538234ca2345c233ee2338023312232a423236231c82315a230ec2307e2301022fa222f3422ec622e5822dea22d7c22d0e22ca022c3222bc422b5622ae822a7a22a0c2299e22930228c222854227e6227782270a2269c2262e225c022552224e422476224082239a2232c222be22250221e22217422106220982202a21fbc21f4e21ee021e7221e0421d9621d2821cba21c4c21bde21b7021b0221a9421a26219b82194a218dc2186e218002179221724216b621648215da2156c214fe2149021422213b421346212d82126a211fc2118e21120210b22104420fd620f6820efa20e8c20e1e20db020d4220cd420c6620bf820b8a20b1c20aae20a40209d220964208f6208882081a207ac2073e206d020662205f42058620518204aa2043c203ce20360202f22028420216201a82013a200cc2005e1fff01ff821ff141fea61fe381fdca1fd5c1fcee1fc801fc121fba41fb361fac81fa5a1f9ec1f97e1f9101f8a21f8341f7c61f7581f6ea1f67c1f6171f5b21f54d1f4e81f4831f41e1f3b91f3541f2ef1f28a1f2251f1c01f15b1f0f61f0911f02c1efc71ef621eefd1ee981ee331edce1ed691ed041ec9f1ec3a1ebd51eb701eb0b1eaa61ea411e9dc1e9771e9121e8ad1e8481e7e31e77e1e7191e6b41e64f1e5ea1e5851e5201e4bb1e4561e3f11e38c1e3301e2d41e2781e21c1e1c01e1641e1081e0ac1e0501dff41df981df3c1dee01de841de281ddcc1dd701dd141dcb81dc5c1dc001dba41db481daec1da901da341d9d81d97c1d9201d8c41d8681d80c1d7b01d7541d6f81d69c1d6401d5e41d5881d52c1d4d01d4741d4181d3bc1d3601d3041d2a81d24c1d1f01d1941d1381d0dc1d0801d0241cfc81cf6c1cf101ceb41ce581cdfc1cda01cd441cce81cc8c1cc301cbd41cb781cb1c1cac01ca641ca081c9ac1c9501c8f41c8981c83c1c7e01c7841c7281c6cc1c6701c6141c5b81c55c1c5001c4a41c4481c3ec1c3901c3341c2d81c27c1c2201c1c41c1681c10c1c0b01c0541bff81bf9c1bf401bee41be881be2c1bdd01bd741bd181bcbc1bc601bc041bba81bb4c1baf01ba941ba381b9dc1b9801b9241b8c81b86c1b8101b7b41b7581b6fc1b6a01b6441b5e81b58c1b5301b4d41b4781b41c1b3c01b3641b3081b2ac1b2501b1f41b1981b13c1b0e01b0841b0281afcc1af701af141aeb81ae5c1ae001ada41ad481acec1ac901ac341abd81ab7c1ab201aac41aa681aa0c1a9b01a9541a8f81a89c1a8401a7e41a7881a72c1a6d01a6741a6181a5bc1a5601a5041a4a81a44c1a3f01a3941a3381a2dc1a2801a2241a1c81a16c1a1101a0b41a05819ffc19fa019f4419ee819e8c19e3019dd419d7819d1c19cc019c6419c0819bac19b5019af419a9819a3c199e01998419928198cc1987019814197b81975c19700196a419648195ec1959019534194d81947c19420193c4193681930c192b019254191f81919c19140190e4190881902c18fd018f7418f1818ebc18e6018e0418da818d4c18cf018c9418c3818bdc18b8018b2418ac818a6c18a10189b418958188fc188a018844187e81878c18730186d4186781861c185c01856418508184ac18450183f4183981833c182e01828418228181cc1817018114180b81805c1800017fa417f4817eec17e9017e3417dd817d7c17d2017cc417c6817c0c17bb017b5417af817a9c17a40179e4179881792c178d01787417818177bc1776017704176a81764c175f01759417538174dc1748017424173c81736c17310172b417258171fc171a017144170e81708c1703016fd416f7816f1c16ec016e6416e0816dac16d5016cf416c9816c3c16be016b8416b2816acc16a7016a14169b81695c16900168a416848167ec1679016734166d81667c16620165c4165681650c164b016454163f81639c16340162e4162881622c161d01617d1612a160d7160841603115fde15f8b15f3815ee515e9215e3f15dec15d9915d4615cf315ca015c4d15bfa15ba715b5415b0115aae15a5b15a08159b5159621590f158bc1586915816157c3157701571d156ca1568015636155ec155a2155581550e154c41547a15430153e61539c1535215308152be152741522a151e0151961514c15102150b81506e1502414fda14f9014f4614efc14eb214e6814e1e14dd414d8a14d4014cf614cac14c6214c1814bce14b8414b3a14af014aa614a5c14a12149c81497e14934148ea148a0148561480c147c2147781472e146e41469a1465014606145bc1457214528144de144941444a14400143b61436c14322142d81428e14244141fa141b0141661411c140d2140881403e13ff413faa13f6013f1613ecc13e8213e3813dee13da413d5a13d1013cc613c7c13c3213be813b9e13b5413b0a13ac013a7613a2c139e2139981394e13904138ba1387013826137dc1379213748136fe136b41366a13620135d61358c13542134f8134ae134641341a133d0133861333c132f2132a81325e13214131ca1318013136130ec130a2130581300e12fc412f7a12f3012ee612e9c12e5212e0812dbe12d7412d2a12ce012c9612c4c12c0212bb812b6e12b2412ada12a9012a46129fc129b2129681291e128d41288a12840127f6127ac1276212718126ce126841263a125f0125a61255c12512124c81247e12434123ea123a0123561230c122c2122781222e121e41219a1215012106120bc120721202811fde11f9411f4a11f0011eb611e6c11e2211dd811d8e11d4411cfa11cb011c6611c1c11bd211b8811b3e11af411aaa11a6011a16119cc1198211938118ee118a41185a11810117c61177c11732116e81169e116541160a115c0115761152c114e2114981144e11404113ba1137011326112dc1129211248111fe111b41116a11120110d61108c1104210ff810fae10f6410f1a10ed010e8610e3c10df210da810d5e10d1410cca10c8010c3610bec10ba210b5810b0e10ac410a7a10a30109e61099c1095210908108be108741082a107e0107961074c10702106b81066e10624105da1059010546104fc104b2104681041e1038c102fa10268101d61014d100c4100440ffc40ff440fec40fe440fdc40fd440fcc40fc440fbc40fb440fac40fa440f9c40f94d0f8d60f85f0f7e80f7710f6fa0f68c0f61e0f5b00f5420f4d40f4660f3f80f38a0f31c0f2ae0f2400f1d20f1640f0f60f0880f01a0efac0ef3e0eed00ee620edf40ed860ed180ecaa0ec3c0ebce0eb600eaf20ea8d0ea280e9c30e95e0e9020e8a60e84a0e7ee0e7920e7360e6da0e67e0e6220e5c60e56a0e50e0e4b20e4560e3fa0e39e0e3420e2e60e28a0e22e0e1d20e1760e11a0e0be0e0620e0060dfaa0df4e0def20de960de3a0ddde0dd820dd260dcca0dc6e0dc120dbb60db5a0dafe0daa20da460d9ea0d98e0d9320d8d60d87a0d81e0d7c20d7660d70a0d6ae0d6520d5f60d59a0d53e0d4e20d4860d42a0d3ce0d3720d3160d2ba0d25e0d2020d1a60d14a0d0ee0d0920d0360cfda0cf7e0cf220cec60ce6a0ce0e0cdb20cd560ccfa0cc9e0cc420cbe60cb8a0cb2e0cad20ca760ca1a0c9be0c9620c9060c8aa0c84e0c7f20c7960c7040c6b10c6310c5b10c5670c51d0c4d30c4890c43f0c3f50c3ab0c3610c3170c2cd0c2830c2390c1ef0c1a50c15b0c1110c0c70c07d0c0330bfe90bf9f0bf550bf0b0bec10be770be2d0bde30bd990bd4f0bd050bcbb0bc710bc270bbdd0bb930bb490baff0bab50ba6b0ba210b9d70b98d0b9430b8f90b8af0b8650b81b0b7d10b7870b73d0b6f30b6a90b65f0b6150b5cb0b5810b5370b4ed0b4a30b4590b40f0b3c50b37b0b3310b2e70b29d0b2530b2090b1bf0b1750b12b0b0e10b0970b04d0b0030afb90af6f0af250aedb0ae910ae470adfd0adb30ad690ad1f0acd50ac8b0ac410abf70abad0ab630ab190aacf0aa850aa3b0a9f10a9a70a95d0a9130a8c90a87f0a8350a7eb0a7a10a7570a70d0a6c30a6790a62f0a5e50a59b0a5510a5070a4bd0a4730a4290a3df0a3950a34b0a3010a2b70a26d0a2230a1d90a18f0a1450a0fb0a0b10a0670a01d09fd309f8909f3f09ef509eab09e6109e1709da909d3b09ccd09c5f09bf109b8309b1509aa709a39099cb0995d098ef0988109813097a509740096db0967609611095ac09547094e209459093d00937409318092bc0926009204091a80914c090f0090940903808fdc08f8008f2408ec808e6c08e1008db408d5808cfc08ca008c4408be808b8c08b3008ad408a7808a1c089c00896408908088ac08850087f4087980873c086e0086840860d0859608543084d508467083f90838b0831d082af08241081f7081ad0816308119080cf080850803b07ff107fa707f5d07f1307ec907e7f07e3507deb07da107d5707d0d07cc307c7907c2f07be507b9b07b5107b0707abd07a7307a29079df079950794b07901078b70786d07823077d90778f07745076fb076b1076670761d075d3075890753f074f5074ab0746107417073cd0738307339072ef072a50725b07211071c70717d07133070e90709f070550700b06fc106f7706f2d06ee306e9906e4f06e0506dbb06d7106d2706cdd06c8106c2506bc906b6d06b1106ab506a59069fd069a106945068e90688d06831067d5067790671d066c10666506609065ad06551064f50648706419063ab0633d062ea0627c06217061cd0618306139060ef060a50605b0601105fc705f7d05f3305ee905e9f05e5505e0b05dc105d7705d2d05ce305c9905c4f05c0505bbb05b7105b2705add05a9305a49059ff059b50596b05921058d70588d05843057f9057af057650571b056d1056870563d055f3055a90555f05515054cb0548105437053ed0539105335052d90527d05221051c5051690510d050b10505504ff904f9d04f4104eee04e8904e3f04df504dab04d6104d1704ccd04c8304c3904bef04ba504b5b04b1104ac704a7d04a33049e90499f049550490b048c1048770482d047e3047990474f04705046bb0467104627045cb0456f04513044b70445b043ff043a304347042eb0428f04233041d70417b0411f040c3040670400b03f9d03f2f03ed303e7703e1b03dbf03d6303d1903ccf03c8503c3b03bf103ba703b5d03b1303ac903a7f03a35039eb039a1039570390d038c3038790382f037e50379b0375103707036bd0367303629035df035950354b03501034b70346d03423033d90338f0332a032ce0327203216031ba0315e03102030a60304a02fee02f9202f3602eec02ea202e5802e0e02dc402d7a02d3002ce602c9c02c5202c0802bbe02b7402b2a02ae002a9602a4c02a02029b80296e02924028da0289002822027c60277c02732026e80269e026540260a025c0025760252c024e2024980243c023f2023a80235e02314022ca0228002236021ec021a2021580210e020c40207a0203001fe601f8a01f2e01ed201e7601e1a01dd001d8601d3c01cf201ca801c5e01c1401bca01b8001b3601aec01aa201a46019fc019a001956018fa018b0018660181c017d2017880172c016e2016980163c015f2015a80155e01514014ca0148001436013da0139001346012fc012b2012680121e011d4011660111c010d2010880103e00ff400faa00f6000f1600ecc00e7000e2600ddc00d9200d4800cfe00ca200c4600bfc00bb200b6800b1e00ad400a8a00a40009e40099a0095000906008bc0087200828007de007940074a006ee0069200648005fe005b4005580050e004c40047a00430003e60038a00340002f6002ac0025000206001bc0017200128000de000940004a00000
def s333_0 : St := ((0x70e1c3f8f1e03870e1fc78f01c3870fe3c780e1c387f1e3c0000000070e1c00000003870e00000101c387,
    0x78f1e00000003c78f00000001e3c780000001f1e3c78f1e3c070e1fc78f1e03870fe3c78f01c387,
    0x70e1c38000003870e1c000001c3870e000000e1c3870000478f1e3c070e1fc78f1e03870fe3c78f01c387),
    0x1000000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x333_0 : PLift (ExclK d333 s333_0) := ⟨runQ_sound d333_right p333_right q333 t333 exk0 1
  0x5 (by decide +kernel)⟩
def s333_1 : St := ((0x30e1c3b8f1e03870e1fc78f01c3870fe3c780e1c386f1e380810204070e1c40810203870e20408201c387,
    0x3b8f1e0000001fc78f0000000fe3c780000086f1e3838f1e3c070e1fc78f1e03870fe3c78e01c387,
    0x30e1c38000003870e1c000001c3870e000080e1c386f1e3838f1e3c070e1fc78f1e03870fe3c78e01c387),
    0x2000000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x333_1 : PLift (ExclK d333 s333_1) := ⟨runQ_sound d333_right p333_right q333 t333 exk0 16
  0x14be12f20aca2afca6529449f727a096b257094824088ee23682ef (by decide +kernel)⟩
def s333_2 : St := ((0x30e1c398f1e01870e1fc78f01c3870fe3c700e1c306f1e38000003c070e1c00001e03870e00008c01c387,
    0x18f1e00000003c78f00000003e3c700e1c306f1e383871e3c070e1fc78f1e03870fe3c78c01c387,
    0x30e1c38810201870e1c408101c3870e204000e1c306102083871e3c070e1fc78f1e03870fe3c78c01c387),
    0x80000000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x333_2 : PLift (ExclK d333 s333_2) := ⟨runQ_sound d333_right p333_right q333 t333 exk0 15
  0xa31f0bdd2f20b192b38a6529449fc27a09a224088ee0d242ef (by decide +kernel)⟩
def s333_3 : St := ((0x3061c398f1e01870e1dc78f01c3870de3c700e1c306f1e300000000070e1c00000203870fe3c70c01c387,
    0x10204098f1e00810205c78f00408101e3c700204002f1e301871e3c070e1fc78f1e03870fe3c70c01c387,
    0x3061c38001e01870e1c000f01c3870c000700e1c306002301871e3c070e1fc78f1e03870fe3c70c01c387),
    0x2000000000000000000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x333_3 : PLift (ExclK d333 s333_3) := ⟨runQ_sound d333_right p333_right q333 t333 exk0 13
  0x2b38abf2994a5127dc9e824088e90da03580bf82ef (by decide +kernel)⟩
def s333_4 : St := ((0x1061c39871e01870e1dc78f01c3870de3c700e1c304f1c301871e3c000001c78f1c000001e3c70c000001,
    0x1061c39871e01870e1dc78f01c3870de3c700e1c304f1c301871e3c000001c78f1c000001e3c70c000001,
    0x1061c39871e01870e1dc78f01c3870de3c700e1c304f1c301871e3c000001c78f1c000001e3c70c000001),
    0x1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x333_4 : PLift (ExclK d333 s333_4) := ⟨runQ_sound d333_right p333_right q333 t333 exk0 16
  0x150143dd0e983830d8a3380c8129a8a01268895714684b11198457 (by decide +kernel)⟩
def s333_5 : St := ((0x1061c39871e01870e1dc78f01c3870de3c700e1c304f1c300001e3c030e1c000f1c03870e00470c01c386,
    0x1871e00000005c78f01c3870de3c700e1c304f1c301871e3c030e1dc78f1c03870fe3c70c01c386,
    0x1061c39830601870e1cc18301c3870c60c100e1c304304101871e3c030e1dc78f1c03870fe3c70c01c386),
    0x4000000000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x333_5 : PLift (ExclK d333 s333_5) := ⟨runQ_sound d333_right p333_right q333 t333 exk0 51
  0xf043b20d9c3490bf82ef00280d800a51e24654000023401f3ab4e9830dcbc82674957171034e01f92f000284b1065d2f347a9195408cef23a6099d0d683d006440104d70f1f37e0d8f3268c402ca0b192ac0a6527f02e0 (by decide +kernel)⟩
def s333_6 : St := ((0x1060c39871e01870e19c78f01c3870ce3c700e1c304f1c20083060c030e1cc1830403870e60810401c386,
    0xc39871e00000e19c78f0000070ce3c700004304f1c200871e3c030e1dc78f1c03870fe3870c01c386,
    0x1060c38000001870e18000101c3870ce3c700e1c304f1c200871e3c030e1dc78f1c03870fe3870c01c386),
    0x4000000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x333_6 : PLift (ExclK d333 s333_6) := ⟨runQ_sound d333_right p333_right q333 t333 exk0 45
  0xf043b20d9c3490bf82ef001407e00952f04ec4000024901a3628ac427dc0dd020c0294788005115c24b07992f33dd13b147a90003e989f70d683d000411f92f84bd22cc89b6269c96b24082e0 (by decide +kernel)⟩
def s333_7 : St := ((0x1060c38871e01870e19c78e00c3870ce3c700e18304f1c20081023c030e1c40811c03870e20010801c386,
    0x38871e00000019c78e0000010ce3c700e18304f1c200870e3c030e1dc78f1c03870fe3870801c386,
    0x1060c38810201870e18408000c3870c204100e18304f1c200870e3c030e1dc78f1c03870fe3870801c386),
    0x100000000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x333_7 : PLift (ExclK d333 s333_7) := ⟨runQ_sound d333_right p333_right q333 t333 exk0 183
  0x22a3d70ea82f609bc26c49621e44737173c51b12c4467115c2ff0bbc2a5065c0e3036008901f8b623d70ea830c8bd81e44737170051b12c4467115c34a0bd42af06700de0084c273808da8326899d03c400a03600294bc000a0360029478800000a4fbb3d80cd63240c7c2b28a6527dc9b126740f1310800000a4fa800002ef0080ef40028df83514ce029949f726b499d0014ce03268c9531009f74a651ea3dd0b2526d052512d92e5477117241d10003e98f0c3bc92f3408c9bd0d68000007d0e3000001f3c85daa1a485de146c4b10f083b20da02fe0a9408d475d17d45b50744054fa63bc8e0234e8c40007d2f347a90e13c7c6390000ace29949f7258806c0000ace29949f725880120000ace29949f725883d2000096b1a880002b38a6527dc648000001f3324000007cc154d711f93e0cd8f2c64abf295895c2534902 (by decide +kernel)⟩
def s333_8 : St := ((0x1060c38871e01830e18c78e00c3860ce3c600e18304f1c20000003c030e1c00011c03870fe3860801c386,
    0x1020408871e00810200c78e00408004e3c600e18304f1c200830e3c030e1dc78f1c03870fe3860801c386,
    0x1060c38811e01830e18408e00c3860c204600e18304104200830e3c030e1dc78f1c03870fe3860801c386),
    0x100000000000000000000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x333_8 : PLift (ExclK d333 s333_8) := ⟨runQ_sound d333_right p333_right q333 t333 exk0 229
  0x50bf808d000008d309c902066002401f91e53dbcf150000c9a322cc7c3088fa84bcc000068008901e401f4bcd1ea408cef23a609ca38100053a9cd9a30892f33a60d35272800a1cc44613d6c966067000a1cc4461258819745e52f345b4c81309c9572c949a200287401cc50233c4047011841a023e800523f49f90000c9a322cc7c3088fa80d695b226e400411651683d709620d642ff03cd06f4054cdb3244bdd2ca4acf24083b80aa825007d819c4b9528b49ed18b4000fa63da8e020f0400a1cc44610d9d1e23a612f3408c0000bf8089007d2f34794fa60028731118400a1cc446156b4c8c31f0aca29949bc26c46380f083680a9424b07c40f2038808d177d2f3408cdf501f8fa647a8a01269c1981a4c0053358aca29949f718f03c13bd0c330014bc82b28a6527dc9ca255c3d20014c4530d8bcd259895703c42d30014bc82b28a6527dc9ca255c6a20014bc82b28a6527dc9571920000240875411d43bd034d0e300002fe305400a0ab825407e894500141a047c40000bf8f2100002fe332535c363cb192afc5bf01a8010 (by decide +kernel)⟩
def s333_9 : St := ((0x1020c38871e01830e18c38e00c38608e3c600e18304f18200810204030e1c40800403870fe3860801c386,
    0x1020438871e00810218c38e00408008e3c600200104f18200830e3c030e1cc78e1c03870fe3860801c386,
    0x1020c38001e01830e18000e00c38608004600e18304f18200830e3c030e1cc78e1c03870fe3860801c386),
    0x4000000000000000000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x333_9 : PLift (ExclK d333 s333_9) := ⟨runQ_sound d333_right p333_right q333 t333 exk0 190
  0x283b202480000248ce02c642a6037408300a529e420800036a0d3f34c0cd63bd11ea467c0000bf808901e401f4a511ea467d01e4000da831080003ed4d4034c0cd647a919f36a00051cb0fb52b4c2af001472c2b2824b4b8527647a919f3380a6a258ca0100147951cb10783dd051f093cb160000ad32afca6527dc2af267c00036a0d3f34c0cd63bd035a5ed41a107ec96c0954f0c37e4c9630f09c614942af41d0f1a3bc8c40001472c0f052f040011ea467cf74000035802252f847a8ef2020c0051cb00051cb02de3230c7c18e03c20da019703c80e2024869347a8f742f640833bc92f30a9919a177c00a31f099d25886410d9cfa8366c00a31f0bd82cc8ac426743d20028d8a3514ce03290a6a27f00f10b4c00a31f0bd82b1099d1a8800a31f0bd82cc8abf2674648001424f07d819c294c0000bf90e300002fe3054bd225709020d242ef01a8010 (by decide +kernel)⟩
def s333_10 : St := ((0x1020c38831e00830e18c38e00c38608e38600e18204f18200830e3c010204c38e18008103e38608004082,
    0x1020c38831e00830e18c38e00c38608e38600e18204f18200830e3c00001cc38e1800000fe38608000086,
    0x1020c38831e00830e18c38e00c38608e38600e18204f18200830e3c000000c38e18000003e3860801c386),
    0x2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x333_10 : PLift (ExclK d333 s333_10) := ⟨runQ_sound d333_right p333_right q333 t333 exk0 492
  0x263093d2f347a906e408d0003bc8e98363cc9a31000052f20aca2570000308895c14e91ea3dd0864002906e408cf743ac4b1e16485384000ef23a6090206600053a60c8b4bcd1e53dbcf150014eb13a60c7c309cbd2257052e131425e219000011d42004bcc4c01198c27093c9cc0000466093d2f347a8f74167053d2408198366c00a4b7d28549d91ea4208ef2147c24f00144c011982c2093c00a0ab825a093c1fa41e8ef20b44b34362800a0af42ae09501fa572cdf42c90b1425888f81d185c011d84660d282e008001f506800de60a0df42c90b1425888f8170051b13044670d502a5092c1971e48e0236282c245e48123bc8fb727485c5137c2e009792e54a2d27b38091e51300fbb093c75630cc0003ad8ea7308895c147cef23a600053ac4e983204bd22cb42a9366cc4000291684068f1a3c2c95c0d6cdf42f60bc82c90b14258895724083545718dfe2ca49b225608fe1ffc5c514bc2e501bcc7e38312f33c54d8f0ad51ea147cacb540c0d401a8f6b3d6ceb73a9cdf43500b242c5052a0b8020006592f31648c272b289cc0028dfd2cb451a47a8b1e3dc928b45f516841d0dfe1ea875017285340d5026457040d401a90d341e4fb53230c7c2f602e009682000658b3449d91ea2c782b54000ef227343544ba9280460901a3c30ef24be02ac37d07a0170052a0d282e009680d401bc2ac37d0746170052a0d282e008000d401bd5bc0ab0df41d185c014a834a0b8020003500740ab0dfe1d2c740171452f0b9420501bc2ac37d0746170052a0d282e008000d401d055e76d00d401a8df43230c7c2f602e00800eeb4b945c50b9420501bc9c83bad2e517142e5081406f0d6cdf40d282e0035006f09addaf3e409c3156421b18ac6df56dcf8100102e201b10743df0b8a3ddcf72001134a43505c10d2c0d52e280d418a89aa37d03b445e4f5d3c0c9bd1fec74714ac25b0804c8d2f64ea91e84b254a1d1d31615011258c4770ab0df41d185c014a84760d282e008000d401bd16a2b50c75258852a09682002cd0fc00ab0df41d185c014a84760d282e008000d401bd29631d49621d185c014a84760d282e008000d401bcb163db49bc26c474617004760d282e0035006f23e80cc26f09b125888f81e8074614a834a0b8025a035006f0660d4a4bcd0233bdc2b547a851f366cc331344fb03380ac429a8a012688727 (by decide +kernel)⟩
def s333_11 : St := ((0x1020438811e00810410410c00c38408e30600e18204f18200830e3c01061cc38e1800830d00000000c200,
    0x1000830831e00020c18c18e00830608610400c18204f1020083063c00021cc1841000860de38408018304,
    0x1020c38831000810e18c38000410408e38000e10204f18000810e3c010208410c18018309e3060801c304),
    0x400010000000000000000000000000000000000000000000000000001000000000200)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x333_11 : PLift (ExclK d333 s333_11) := ⟨runQ_sound d333_right p333_right q333 t333 exk0 497
  0xa163453313640002598952163800a46045881d58e023ae000014b847b38089ca0d2d5e4352859d14cc4d90be4000259895211d434b158cd9a2b28a65272c9b125989570c102ef038c0d8775d07435288041ea87400000966254834b11dc58500285830d24e042f6400a1634533136463900152e441b89ca36a800514b84d511ecd8c001447f036051c0028349130800a0d4c0de4ecc4700614c322f60b242c50aca299496223e05c50c102ef038c0d88ff92e54a2d27b3eeccdb2ca4acf166053e13904d40d380e3036013527704df0ecc2ff577c6e427704e40ee03040be5dd227480040bc4df42980539137cf9f0ed0ea94b84b25258c7b01d69508164c3b30bfc7473edcf663d648091ebc59314e44df0ecc3590bfcc7e4a2dcc41d54593137c3b349e11dc3d648091ebc59314e44df0ecc3590bfd16a038e2d230c8bd825888f820247af164c539137c0d5170473b21921560d8d29047711723d98d4a3258c3c2cb86410d242ef77352e54a2d27b3ab4b292b3c0e30361cbf37d0d403358c8c31f0c322f60b242c507a01d185c116144777720ead367cc912ca4acf0c10c7a3ab480e1ed07a4166053e13903043e690741ee474f150c0e31a4c4cf275e2cd4b9528b49ecfbb336ca6520387b41e9053e13904cf0c10eb8038c3b431e8eb2204c7b91d3c59d150c4e90c2516a3d99dc330f080e1ed07a4166053e13904cf0c100e30360c7e2191dbe47711823d98c8625b03090614c3c2f749021ffc7a51d2c52f13543040614c3c2f749021ffc7a51d2c4d50c100e30361db94a2d27b1ffc74b1354304038c0d806f096c20107aa1d405340c241bc1fe87a01d1863314d030906f07fa1e8074618cc5340c255d52f6517941acea93504acb57407fa1e8074614bc4d5038c0d82cd1cba2f607fa1e8074614bc4d5038c0d831f818530c8bd81d184d50c107920614c322f607fa1e8074614a84d00bfc34b16144770614f5c3230c7c30c8bd825888f816383091ce05d000144750c102ef363000a163453313643492f2800511d43040bbcdaa00280d311a000511d44660c102ef4ecc00a1d00470034c4c2147c6e40bfcf5c2f6096223e08631ebc64138109bd0028588146847f11983bd0d380d8267c00511fc4660c102f903609f9002858314683490c102ef465c00a03607293e54359202475518f0fb63668c42001452e13544c511ec4700360abc (by decide +kernel)⟩
def s333_12 : St := ((0x1020c38811e00830a18410c00c38608e30600e18204f18200830e3c01061cc38e1800830d00000000c304,
    0x1000830831e00020c18c38e00830608e28600c18204f1820083063c00021cc1841000870de3840801c304,
    0x1020c38831000810e18c38000410408e38000e10204f18000830e3c01020cc28e1801830de3860801c304),
    0x10000000000000000000000000000000000000000000000000001000000000000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x333_12 : PLift (ExclK d333 s333_12) := ⟨runQ_sound d333_right p333_right q333 t333 exk0 645
  0xbbc020001407e00947b03e985dd0000aba25ac0292988902001407e0094fa617880000bbc020001407e0094abc41f45e2298858500000294ecc00a162047f00a49540000029258895c2408e040014eb137f8da82c50a6a240864111ed29600280d800a40000bbc02036a8902178847b4bc000511fc02927e40003100bd72f20ace2afca6527dc5e2147000025ac95c240863317242f9037408311a000a37ccda83678d8a3358b1929a89f724084c20014fb53e98e083380a6a27f11970000c402f5cbc82cb4b1929a89f7036099f0000bd72f20abf0000abf254d278220c8131ee474f18cc5c9167454313a43bd038c0dd1bb880e13904cf11fc08900a529047711723f00da4363cd414a78864002879a1d00476147000a1d004c211c00002afc4751198c420000902160c51a267c00037cc90241e8000255c4751198daa0000902160c51a38100053ac4e0236a090211ec4704bc035a0000a6527dc90218f02ef020c7290000a6a0ef434903740835858d3b2c7c9c6204c7b918cc5c9167454313a42f9038c0dd020c1852f608091ebc59314e44df0bfc2ef022407e09c09bc26c496223e08091ebc59314e44df0d282f50378021363cd411d580000bbc020001407e00940000bbc0203ea0abc83284763eb0d3b2c7c9c6201079a1d4063317245340be40e303740830614bd81fe87a01d1852a11d82ff0bbc08901f827026f09b125888f81fe87a01d1852a11d834a0bd40de0084d8f35044d10028d8f351063916140000bbc02036a800a0374083000007e00280d800a48641d5864141e800a0360029001407e009458529a847b4a580000bbc02000002ef00804771774e04000007e000002911dca6a17753b300280dd020c1852f607fa1e80746161052a13402ff0bbc089020c02908307fa1e80746161052a134034a0bc00d401e80201704daa190447b4bc000501f802500280d800a44773380b1e2afca6a465c00a162047f00a49f900003b20d242fe0bbd2f32afc51c0000ad32ae8a6a27dc63317242f9037408311a00053ed4dfe36a05e23e98d8a3380b1e2afca6a28044c20000d493358b2d2c78abf29a80d8267d4d63eecd453244a651ffc7a51e5458914bc4d511ec0e303600052994d322afcfa658449bc26c496223e07fa1e80746162452f135447b038c0d849f10783664b16408c9d73d70c8c31f0bd8173c2ff038c0d3001447f0614c8c31f0bd8164c2ff038c0d3022401f49e052e2af0883204c633172459d150c4e90ef40e303755da13900e303611d245e0fac3d84ead368cb165830c91203859814f84e4038c0d835047b00000a6a27dc73836a00054b9128b49ec47f41e9244219000511d53b3543528b49d91783aa0cd62f609f71d545d9164c58311d4e04001452e13549e606140890c00bd825888f84d252ef434d079407ce0337ccd9e2cd0d8a34c047b4a580003808df33678d8a3358abf27dd1970000e0237ccd9e3628cd62afc9f7267c0053358a6527dc51c0000d493358b2d2c78abf29a84680000e0237ccd9e3628cd62afc9f7130835a0000ace2ae8a6527dc6410bbc0831ca4c33 (by decide +kernel)⟩
def s333_13 : St := ((0x1020438831e00810410c28e00c38408e38600e18204f18200830e3c01061cc38e1800830d00000000c304,
    0x1000830831e00020c18c18e00830608610400c18204f10200830e3c00021cc38a1800870de3860801c304,
    0x1020c38831000830e18c38000c28608e38000e18204f18000810e3c01020c410c1801830de3060801c304),
    0x400000000000000000000000000000000000000000000000000000001000000000000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x333_13 : PLift (ExclK d333 s333_13) := ⟨runQ_sound d333_right p333_right q333 t333 exk0 650
  0x2ef008000a03600292028ef23a605dd001490216200d8023807e26b800a03600294370ef22f4864100002ef008000a037408323e8f1a19049ae11dc00000a5197001452e135447b2af000001f8b242c64abf310800a37e0c9a3100b1926c45e2163923c00280d800a40000bbc0203108abf178858e478800511fc0d8267c00523f408e01f851c0000a6a27149b6267490219044680028c7c3100abf26c499d255c4c20028f603bc8eb13a60c812f489b126749574ecc0003100c313088bd72f20966255c02927e400a309cabb257000029a895345a888825608fe20387fe17505c4166053e14b8304022402477ac7b41ea4598038c0d84a2d27b475cf6130dcbd2323523f1e5475600147951cf052a11a00051e544c2147c00025705831468e040000902160c51a27e40002f5cabf3c4800029a89f7160c51a32700002afc4751198c420028df83268c402c6458e147d1e20d680002598952240863c0d242ef01f8729000095723f85d4171034e023807e545c80e13904cf0ef434e0c102f9038c08900a51dc46090743bc8e9883502f54b9517d45b4ef72ca4acf270496720387b41e9059814f84e413500d5255e16026c895823f880e1ed07a417505c4166053e13904d40d380e3036008e01f8c24219000a03740833bc864100002ef008000a037408323e8f1a19049ae00ec52a0ecc3490bfc2ef02240294b81286474917841d0fb63d70f1a3bc85e24640bd25448bce2b3c95823f87ff1e9479517505c414bc4d50d380e3023807e26b8f746a782f54b9517d45b4fbb3bdccdb2ca4acf2704967255c7ff1e9479514bc4d5035458511dc00501f802500280d800a447726c458e48f00000bbc02000002ef00805851774c420000029000007e16149b11775197001407e009484c37d07fa1e8074614a84d011d83b30d240e3036007e08307fa1e8074614a84d011d834a0bc00d401e80201704c9c178858e478800a0360029001407e00945853204bd226c53b3001452e135447b267c0000ec83490bf82ef47a890211a000523f408e01f851c0014ea732685e23a60bd226c495713080003100c313088bd72f20966255c02927e53873ed8c3c1d411823528c96271896c20107aa1d0058e022402900289b630909d42570ef23a620cf2c90b142b28a6a1fe863316fc58e02240294b8117341d0f1030c48fa47a8f743269de63ed8df43500cd6173c3b30bfc0e3034c089007c00a16206ee3500cd62f24b242c508f9137c2ff022401f45a84d925508881ed05d4171059814f84e40c100890091625167408900a4fbb3528c3623e86ee35287b9167454313a408900a4c8d2028000255c792326800a476d18145b45883c487560014475465dde14a191dc45a0fb631f099d218c8091ebc755164c58314e4529137c4cf11d4c4200285331365620586c0890c011e1461cf6b3c44eb73500cd6326cc8b30ec9cc308858e48f000a31f0c40308899d25713b30028c7c3100c22267495c27e40002f5cbc827149b6267490211a00003100c313088bd72f20966255c51c0028c7c3100c22267495c130835a0000966254890218f03490bbc07e1ca4d9b (by decide +kernel)⟩
def s333_14 : St := ((0x1020c38831e00830e18c28e00c38608e38600e18204f18200830e3c01061cc38e1800830d00000000c304,
    0x1000830831e00020c18c38e00830608e38600c18204f18200830e3c00021cc38a1800870de3860801c304,
    0x1020c38831000830e18c38000c28608e38000e18204f18000830e3c01020cc38e1801830de3860801c304),
    0x1000000000000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x333_14 : PLift (ExclK d333 s333_14) := ⟨runQ_sound d333_right p333_right q333 t333 (exk1 x333_13.down exk0) 684
  0x1407e009400a03600293aa4f740014ea7326800501f802537d47fb001407e009479200280dd020c7384a6400a37ccd442f74ace23f458e00a400a37ccd442f74ace23f458e0d5000514b84d502280d53380b1e29a800a0360029001407e00945853ac4b322730477001452e135447b002858811fcbd923f46390014fb537f8da800280dd020c4773380b1e3a6800501f80253630005299447f00a4005299400a14cc4d9008458534c80002b38966163847b00280d800a528729a89024ecc00500a40052f70aca2730a6a130800a163453313644c000a4bca002858811fc00514b84d511ecdf52c64a6a13280053ee8d4434c0cdb2b38a650354d8f309000a476d1913a9cc40308800a3d6cc7c2f849c526d80213ea000501f8025001447f00a4ea9002858811fc02948f0ea200140293090bd22af000a16200d800280dd020c4773380b1e2afca6a255000501f8025001407e0094e02001407e009529611dc5e20000d443358ace01f80003510ace163800514b84d50354ce019044772f2800501f8025273000000a4c9c2c64a651e5400011d42ff0bbc07e34c800001f8c422afcfa63bd000a3d80ef23ac4e983204c272f4895c00a49f9002916841d10234000d8f2afc0d8267c0003ad8e0834d495700148fd023807e2b2cdad4bcd0232afc51c0028c7c312cc2c29a80002b4caba29a863317242f9037408326f4ca447a8f7428049a725704680014d353380c272f489fc0bbc729001452e135447b001447534c8d8f2afc00534c0ce03268c40363cabf163923c001447f34d8c9a43490783808d993aa40052994ea7326962a18b859813904cf11fc3bd038c0dd4ba8d3a3258c404770f7430b08643bc8df5002858811fc9f92f4800a476d1813a9cc4000291db4604ea731000053a9cc9a77c04e4133c47f038c0dd3ec4f663654d3b3218c404770c2c2190abc2c580054014ea73268d412f2000511fd07a3bc8e9849e000534d4ce03268c404208a0113080052f70966255c8fd163847b4bc000a163453313640003a9cc323088bdd23e058e11ed2963a60da32f48740001452e13544c011ed06b4014fb034e89ca2cd00002b38902163800514b84d511ecdf547a90053380a6a001527b380907d4d352f347a90234014756002858811fcd32001452e135447b368d07d408cd442c5800511fc9f90028b142b38abf29949f7240874013080002b38abf29949f7310800031f0ace2afca6527dd19700291db4605023363cf1226b80003664cd62f84b2429a89c526c40053ed4f663a9ccd631f0c2225888f82cd0bd227dc95c4ecc0002b4caba27149b647a900000289b62988a0124084680000eb63820d3532692f32afc51c001447541d10234000fa6363cabf11c099f000101e3ed4d9933580053bdcd3011d4df53808d8a002858811fd0693808da8000101e3ed4dfe36a0b14222080e1ff87b41ea45d4171059814f852e1390304022402438084d94a2c7951d58c24362800a162047f30d8c9529888fa0000ace2ae8a65147000029a890211a00002f5cbd22c90b142afc4c20000a65310800a162051a11fc4663c4800a162051a11fc4663db000a160c51a3270000240858314689f90014ef73808d302afceb849d90003e9916a00290233bc8d8f2afc0002f5cbc82afc9cc1ca435a0025011 (by decide +kernel)⟩
def s333_15 : St := ((0x1020c38831e00830e18c38e00c38608e38600e18204f18200830e3c01061cc38e1801870d00000001c304,
    0x1000830831e00020c18c38e00830608e38600c18204f18200830e3c01061cc38e1801870de3860801c304,
    0x1020c38831000830e18c38000c38608e38000e18204f18000830e3c01061cc38e1801870de3860801c304),
    0x1000000000000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x333_15 : PLift (ExclK d333 s333_15) := ⟨runQ_sound d333_right p333_right q333 t333 (exk1 x333_11.down (exk1 x333_12.down (exk1 x333_14.down exk0))) 455
  0x90024fae2c90b192b28abf29a88041e685d916380050bbc88320387b41e9062e166053e13903b80d782f9038c08321906962cc84d91d5874000803e23230c7c30c8bd82c90b1929a89c61ea85ca163835400002ef008027026f09b625888f81ebc593160c539137c3542028abf1d58740035400a0374bca00280dd327000001f8025147000a03753b300280dd465c00a034c083130800a036099f77711dc46090743528c9626d88041ea858e0ac4bd82b28a6525888f80d642ef856d1dc46090743528c9626d87b9167454321907561d00020581cbdd2ca4acf270496714f852e00285c958082b109c034a048462a01ec0214b9517d45b4bdd2b3c9c1259c7ff1e9474b1cec52f135458511dc7951ba4b242c50aca299402019c48131ee45ca167454313a4354021067120387b4171459814f84e40d5007f57cc81313a43543d78809137c02057f4f5e14f84e400955f83ea46e41ba44df00802700d2cb2520287b0258cc332b2cfbb3504f6632349bd09c0aca29949bc26c496223e059314e44df0d280201e8475a09c0aca29a89bc26d896223e059314e44df0d280201d1c67120247af170059314e44df0d2807a49e067120247af170059314e44df0d2807a45a88641cd86e93ed8c8c31f0b242c50aca29a834a00802703230c7c2c90b1426f09b6258852a134034a31fcc8c31f0b242c50962170052a134034a01ea0c52b3c9671ffc52f135402557b880414d04da0d50e5f1fe852a13400200d80e5f14a84d00080fa4397c4d500955e94b84c333edc7fb3d74d4132347a11d1cc7f1fe87a01d185c014a84d00d2807a23e8c7f1fe8746170034a01e853a31fc7fa1e80746170052a134034a01e927831fc7fa1e80746170052a134034a01e916a31fc7fa1e80746170052a134034a01e8b3431fc7fa1e80746170052a134034a01e89cc16144770bc400511fc5df035400011d43542f2800011d4354327000011d42f503793b3001447f18e400001f8025147000011d42f5037919700142ef03784c200280d8267cd9b11c000011d402000004750bd40d52cc8abf31080050bbc0de1ca400a162051a11fc4700d50954280400902290113c0c3c10d9c0f1 (by decide +kernel)⟩
def s333_16 : St := ((0x20438810e00810410c18e00c10408610400410000e1000000021801021c40860800820820820801c204,
    0x18030c00000208410c00018208410400218200e10200810e3801021c410418008208c3060801c204,
    0x20430000200810410418200438408208200e1820021820081061001021c410c10008208e3040001c204),
    0x400000000000000010000010000000000000200000000000000000200008008000000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x333_16 : PLift (ExclK d333 s333_16) := ⟨runQ_sound d333_right p333_right q333 t333 exk0 322
  0x3f8088d03a008a367cd4514804c607d85720aa838d173c4c10bfc5854a1964835004c10a94089007d2962f88fdb3500cd6119c2ff3ae0ca23500cd61304467038c0d3273116a02e09c60abc1fb48f01031cf046c07d9e093c30eb22718741132d23c02a436a4914c862718309327402c08801c622341f603a088d07d80e84b85287366c4680c011d3781018a04fddff0da8fd61c6c00426b80d532091d33c0c30407d813a02e01fb3f44c7e26f43b41bf4c8d350462a1740df941ac47d49e0fcc177cc841d1c5954a18ef42f88c8e229923b47584c1038c0d3177ceb802282aa14706f8336096c0b00d4a32587411494fc735287411494c7e2730fc24a591792ca4a1d258851b119c2a5022401f3811dfa3c3069b14949691a6c4710ad800473383b407c8b29590ce042f88ea925a469b11c518825a469b11c516a39911dc46081fb0084c98325852507ec7471be04cb07eccd873251783ab452011b127826f496c1bccb241d0452527302aa58f8f0c32589b6132c1fb16150d8040c73c11b01f603941031cf046c07d8c9332444c607d8365040c73c07d8fbd3edc0e411a06f811b030407d80293360ea90ed09bd25b02c03c30d4a3258741132c1fb27300a90010c8e8d005773224fb800111d34620f0318a92e513181f603a05df3ae05724a1916a15b529607191d249e1df51a4cc841d1c6f8336151c26b896c1bcc9cc02282aa1470b2937d56343258be226d8741132ce9a3d740183eecead3a60d452f744d115f01fb41d0dfe35289c614944cb0abcf6c (by decide +kernel)⟩
def s333_17 : St := ((0x20438830e00810410c18e00c30408610400c10200e1020081063801021c40861800820820860001c204,
    0x38830c00000218c10c00418608610400c18200e10200810e3801021c410c18008208e3060801c204,
    0x20438810400810410418200c38408608200e18200e18200810e3801021c410c10008208e3040001c204),
    0x400000000000000010000000000000000000000000000000000000200008000000000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x333_17 : PLift (ExclK d333 s333_17) := ⟨runQ_sound d333_right p333_right q333 t333 (exk1 x333_S0 exk0) 557
  0xf093ed8c8c31f0bd81e445cf146c2ff0a940e3034c089007c0054b900054b903b01e445cf146c3b30bfc0e3034c3b01e445cf0ecc2ff038c0d3022401f0ad80054b916c000287400084fb712001f23d740054b907fb00152e446200054b90cd800152e431f89bd00152e426b8bd90ec0791173c51b0ecc2ff038c0d323e800a13281fa1d58acb0aa88dd3500cd62f6096223e03b30bfc0e3034c089007c5854360b25218a17e1200f0c32589c61d404da08287a100284ca07e91e21a296a740350085ab00452f7490211ec47007c80e40ee062a17404c20aa85201e596ac13543bd1e852e54a2d27b41bcead367cc910360cc53c1cd9f3514c91272c96623e013a3ed8c8c2f603b31c4415d3c24fb63230bd81e445cf146c0e3022413a0ed106b350430004e8bd8272c9660ecc2ff022401f31f89ff3230c7c08001fa038c089007c8fa7888f5c3230c7c0bfc5853aa413a3528c9613683bd07e87a103941cb027c2aa148096c1e584c611ec47007c8fbb3514c91225cfb63230bd81ea42b6002874002a409f3eec0e8022851c25b048007c82aa0740d4032305850740d4a25b075012007a13d7471105746fd3ed8c8c25880e302240a91bf4fb63230962038c3791a0058619d848c027cfc007ec74717404c20390be225b0480072cc912f756bb48f02011e4862a022851c0aa8e6e3ed8c8c25880e302245851a1496c1d404801e848973eecc912f748973eecc912f756b610a05e53fe40f2072cc91022858603905d013445890ad868525b074b11ec1f20a98f031e847fb02a42b61a0058615f0220086c6761e4500d1230379027cfbb32d92e11e4874718a85d03c0cd9b32344c20390be225b048007c808a0aa851c3d7506b3504300072c0a919d900d123021b1bf436a00251d33d74f031d1c62a174030403a008a0aa852025b0796131847b11c01f24b9517d41bcd9f3514c912f7529627fc20a23e8e3245e0fbb367cc9149e16a24b8116a3aa569d367cd4531f83b426f41d002a478903a008a0aa85201e5813a1d2c47b0ef42051e843003ab4d9f35149ae0740ead35145df074243f0aa85201e5a0d913547a10c00fbb3ab4d4532440d504fd2e54a2d27b41bccd82b2c15d4a2cfbb367cd452b3d34a2ca48924b9528b49ecd9f3514c9126f09b12cd01d078604d513283bd07e80a985e40e802282aa14703003eecead367cd453244b292b3c0d81d581cb3514c912b3c9c6135486471d0089007d28645e0fb63aa0d403358bd826f096223e07a93db1698038c0d341a8d9a3230c7c2f60b2425888f81ea4e9a5a4d28b49ecacf270496703a008e4788dad37d4cb15a3851b0a944c23514bdd2b3c9670c1008e3808ef4 (by decide +kernel)⟩
def s333_18 : St := ((0x20c38810e00830a18410c00c30608610400c10200e1020081063801021c40861800820820860801c204,
    0x38830c00000218c30c00418608e28600e18200e1820081063801021c410410008208e3040801c204,
    0x20438810600810410418200410408608200e10200e18200830e3801021cc28e10008208e3840001c204),
    0x10000000000010000000000000000000000000000000000000200008000000000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x333_18 : PLift (ExclK d333 s333_18) := ⟨runQ_sound d333_right p333_right q333 t333 exk0 457
  0x529940003358cca0014a65366cf5d26f400033589cc0014a65177c00529940d50aa8000335858500284ca07e87560014a6541e8b292cdc8677900c8c31f0bd82c9096223e0791173c51b0bfc2a5038c0d33ea10355b782aa14700933d98c862cb89c613681fa03b47a10894df941bd2e54a2d27b4014b292b3cd4136b502378ec48c40c0a1d28600054b9128b4080daa2cd074711d847007c8c8c31f0bd825888f81e445cf146c2ff0a940e3034c089007d6d9024d182420c5d903b47a149ed0003e98e0440ad6d4258890211ec47007c92f44b910243820dae2cccb282b38a654a590263d98c8618cc5c9132c3bd03740041e4877a13044670bfc1f1022401f3ae07431d0463317243bd03749ae0010cf24360b332b384c64b85e363820b332b3873c178846c3ae1e314360e0811b00d826b92962874e0337cc51b13044670a941f1022401f33600054b9128b29880053ee8d443358ace299527800152e44a2d27b2b38d9b121cdf9367cd4511b0fbb3ab4cdb2f74b332b38a6541ac96278b02aa14812f44b9079611b01f6121c0054b9128b00152e44a2c0a900152e44a2c0054b9128b02b80054b9128b1a0002c08810210e0c1fb1ca83b43d74d9b11a00e40c00c8d2f88ea900152e44a2c0d526f408a0aa851c1e48acb3edc96c789caca132c1fb03b49cc00152e44a2ca6244e4093271874118cc5c914943bd0abc0ed336127b0e0cd9f07d81031cf046c07d8383367c1f602a4ccf0c1067b00b16cf367d01c088038307d8a13058858b1cdd6ca17411d345e5287366c9633edc4680c00be23aa56cf367c46c336008a2b2c2aa14707920e0cd9f1e5873c11b01f631f96c513181f626ba1832f74acf1cf04c607d85df4048d9f32440d51ce51783ab446c49e00053ee8daa37e506b2c9438337e4d9f3514b292b3c4c607d90020014a654084525132c2af03b5cdd4a411821d045d9132c1fb33282aa147000529940d53d740052994c7e26f4005299529604e8dfe14944cb0ef42af03b49cc2ca4b3734c80053ed4d443358ace29944d11cd096c7360df4146c4670ecc2a5038c0d32730fa80014fb53e98e083380a6a21900053efcfa63820ce029a87a12408198 (by decide +kernel)⟩
def s333_19 : St := ((0x20438830e00810410c18e00c30408610400c10200e1020081063801021c40861800820820860801c204,
    0x38830c00000218c10c00418608610400e18200e10200810e3801021c410c18008208e3060801c204,
    0x20438810600810410418200c38408608200e18200e18200810e3801021c410c10008208e3040001c204),
    0x400000000000000010000000000000000000000000000000000000200008000000000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x333_19 : PLift (ExclK d333 s333_19) := ⟨runQ_sound d333_right p333_right q333 t333 (exk1 x333_16.down (exk1 x333_17.down exk0)) 484
  0x2451811c4f663c30c9626d8741132c000160c51a132cef45a251dc45f51722f7473c07d80e53184f66367cc811cf01f68d14f663204bdd1cf030407d802905745810c101d0088000415b517d11b12962cad2e03d984cb45a8d9b0c00be23aa4e6447711823d981fb008457c477117d45c8bdd11b01f631f906b3504acb0ed09bd38c91783ab4c91270446c07d92782ca4a9f41bcd9f3514c9126f09b111b01f62cd096c0b004713528c962b28a6a1d041fb273071645f51722b3c9c6132c3bd0c101f603600294d281cb3514c912b3c9c613461743d98d453244acf271873c132c46c0ef40d82190ea25a10d45299473c17505c411b03040090ef436b4df53dd04873f012903c30b332cb567f038c0d3022616f3aa0b332cb44c10a9408959e81f102246761304089329c9f50014d445498fb73678b332ca02aa41ac62a17403b43d743005998ea82cccb2d13042a5038c0d3008470c13040e3034c74732b0f022cccb2d0a941f1038c0d3022401f462072513041f1038c0d331f83742cccb2d13042a507c4cd81470be22518f0213042ff07c40e3034c089007ceb826f152103b4b2d1d04525132c9ae040c73c11b01f6063cd45131846c063cd45131846c59acb332cb44cb11c41fb59d4ff4063cb332cb44cb11c5670329c5cf0ed0f5d35041f20c01e131c309f55998b3303945860aec70778381fb1c08300366c5d013083b42c9506b11a00e418a8ff413181f636a96611704fb711f517849e0fef4b8116a0740d4513185df0d944c611b00d53260c9107d87472f88ea9063d28b367cd45131846c07d934a149c4c611b01f631f837407d8cd826f018f367cd45131846c07d80d826b82aa1470df5258a40347711823c30c962718525132c1fb00a616a367cc912f744c611b03bd0c101f603600291c08d9f2f744c60c10029039436539a565c175062a0390d9f131846c324cc9113181f6595c3653fa8482594a16500112ea4a1cd9b336063317400e44608f6607ec02111a052711b030400a4c7e3aa44824b94d9f131846c07d92960ed09bd25b164d41d0c961d049cc1470b2937d4a6227acd9a3500cd62cccb2d29a89c614944cb0abc1fb3db00003678a651344fe53668bd829a87411494e9a27acd9f14801f63808da83bd00092b2c79258bc1fb41d0dfe14944cb0abd1e22408198 (by decide +kernel)⟩
def s333_20 : St := ((0x20438830e00810410c38e00430408e28400410200e1000000021801021c40860800820820820801c204,
    0x18010c00000208c10c00018208610400218200e10200830e3801021cc20e18008208c3060801c204,
    0x20c30000200830810418200c38608208200e18200218200810e1801021c410410008208e3040001c204),
    0x400000000000000000000400000000000000200000000000000000200008008000000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x333_20 : PLift (ExclK d333 s333_20) := ⟨runQ_sound d333_right p333_right q333 t333 (exk1 x333_S1 exk0) 532
  0x39e0f5c119c1f1038c15d02a451b0df836f39e0f5c119c1f1038c2a73c304cb11c43bd07ec2c011c41fb32349cb27147203d984710ef430907ec6fd09d44710ef430907ec23411c43bd0c249bd3d74c8d0a9c47107ecf033ae12e118a851c022906b2b28d41166851b13044670ecc1f1038c08933610f347491781304089177c676146c4c10ecc2ff038c08917061a14a191783d7062913044670bfc1f102240d516691783d7051b119c2ff07c40e3034c0894a5836a45e051b0bfc0e3034c08948f068f3ed851b13041f10224747739d1783d7051b13043b30bfc0894d28df928c451b13043b3038c0d343505724a18fb63d702ff038c0d345a97294a191783ed8d40335851b0bfc0e3034c08931f874d37d0d4033580e3022469328ecd9a3500cd6173c51b00842aa0e34df43500cd6173c3b30bfc0e3034c585798cd4a2b5074114944cb07ee19c271874114944cb07ed72427184cb11c41fb0010ea95c7c525132c4713c481c647492785c68eb24608f0c27184cb48f051d3c304cb07ec7475c551dc271874114941fb4d2915c3ac92e041d0f0c14941fb45a86f8271874114941fb33620de271874114941fb1a4cacb32751dc4608ad40084df98d3c9c61d0469b14941fb43502aa5c40f0c1d0458532349630028c9527151e27978f0c3528ad414944cb0abc1fb26b80a939cd70b19d90625c197014ba96fc0da8004474d17949e0fb7366c6331740300039008a3b04dfe3294c4b2b28a6a271474114944cb0abc1fb3db000a1d00962134634a49151eb3c6c74114944cb0abc1fb00291db3c2c2754a2d27b131846c0c101f603a008e0ad800a476cf0b02a400a476cf0b1d2059a00291db3c2c36f1c8013f79656f73379e4f00251e23c48eb731080d54b9528b49ecd9f17504c60c102340ed0d41323462a37e506b3edc4681ce008a2b2c1f226f42aa1470f5d13516f21d042c03528aca29a87411494c8d1bccf5d0aa838d2b28a6517505c41318304009058528d9e543528ca51d044cb07ec0a91a3ce7328c43bd0390ca5312c4cb07ec36f04fd05d3c6c1fb4161e4f3b044cb07ed05300112e147883b43108d4118a8df941ac73802282aa1470fb72b2a1973b04ca5312c5250abc1fb00a4a623db000a1d00f5b13449cc738928b49ecd452994520131846c0c101f603a008e31f800a476cf0b26b91883a8800a26d904e00289b63360acb00289b648f000a26d858525b09d430905950aa9049119c1f1161496c00291723a88c232730c403bd0487022401f4a191783ed8f023ab4e98309cbdd2588daa (by decide +kernel)⟩
def s333_21 : St := ((0x20c38830e00830e18c38e00430608e28600410200e1820081063801021c408e1800820820860001c204,
    0x38010c00000218c30c00c18608e38600c18200e18200830e3801021cc28e18008208e3860801c204,
    0x20c38830400830a18418200c38608608200e18200e18200830e1801021cc38610008208e3840001c204),
    0x400000000000000000000000000000000200008000000000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x333_21 : PLift (ExclK d333 s333_21) := ⟨runQ_sound d333_right p333_right q333 t333 exk0 661
  0x14682a50000bd725887a9000051a0a949cc3c049ac48f0c222f2107d0014bdc25980052994d323a74c27255d34a000051a0a9534d41f4c7e0000bc81ea534d47a8d4400284ca351095441f400534d4c9541a50003e9916a408c1fa23e800a3c40ef23aecd44326907d408c4e00014d350014d353a607a93d7523f3c550bc351420507e902334d4bce26c895823f80e802382ca3eecd4534d4967255d0233c1ce983234f15273cacb001495723f8daa001495723f907a00284ca07e8f6c000051a0a9507d31080052994a5e3eecf703514d352b289cb27009660014d35298923c23f502326c495746200053114bcd259895713812e15da875242dd0b242b400a11c01fb3a689ae1ce079613082a63eecef8367cd4530a0acf0c100e80238a5926b48f91e445cf146c2ff0a940e3034c1080000df342a000a132858545a400a1329179240c9545d9553f45ccd4a1e6c75013092e041ac08a3edd28629649ad23e4791173c51b0bfc2a5038c0d34a5848000284ca1d597604b8117341d0efd30b44da1e8420a2f28f061d49e721480796130928b49ecfbb367cd4529940e802391d348fca544a2d27b45f516d367cbdd259c95702a451b0df8e6e3ed8d4025888fd038cffe35149c108141fa3ff8d4508141fa03a02200e5c4c107c40e3428cfb7120109e0804d9b2f649630c0051c022a0ed3500bd82f2096223f47910ecc0e302245c13378ea826f079118a42ff02240d522991780bfc0e3034d23c3ff8d4511ec47008141fa03a008e2550072173c2ff1fec71645e0bd82f20967255c3b30bfc0894d2a4264a18fb62f60bc8259c9571e445cf146c2ff038c0d345a90994a191780bfc0e3034ccd80dbd06a1e4451b038c6932b2c0a92b28a6518a45cf146c3b3038c0d300843b01e445cf146c3b30bfc0e3034c089007d0d43364d403358bd82f20791173c51b0bfc0e3034c089007c9cc73c49621e445cf146c2ff3ae02aa6bb8f5c37d0d9a3500cd60ecc0e3034c089007c58500284ca07e87563a60862072cd4a2b509c625704da07e87a13234e37022401f4a191d245e0fb63d70f023aa0d403358bd81ea4c9c479553a367cd452b3c9c1259c0e80238f1200284ca07e8f6c5d6c68f79b4cd90028f653c2cc9511c474809d4f5c3dd046807c8eb827307381308fb63500cd61e445cf146c2ff0a940e3034c089007c6943514a6517505c411ec304023928b49ed17d3dd07a145b4c8131080052f349bc26c4966255cdaa1d4868f79a108f002847007c8f7032707381480796130928b49ecfbb367cd45299430403a008e001007248ecf6b3d6cd40326cc90173c2ff038c0d302247fb4228c9b3240c412f5c3b30bfc0e3034d34a4215286326cc900bfc0e3034ccd80dbd06a1e4451b038c6935d58d9a3104bd718a45cf0ecc02100284ca07e8756734c791173c51b0ecc2ff038c0d3022401f4350aca4200ebc2f7030403a008e298975148ecf6b3d6cf113668c412f5c2ff038c0d3022401f161574c3dd4f1b3528c95312caca29a84da07e87a13c1886c5d1d7420a944c23514c462b28a650c100e802391d32730ef73204c2746200053114bcd259895713810110014c452f34966255d2f0 (by decide +kernel)⟩
def s333_22 : St := ((0x20c38830e00830e18c38e00c30608e28600810200e1820081063801021c408e1800820820860801c204,
    0x38820c00000218c30c00c18608e38600e18200e18200830e3801021cc28e18008208e3860801c204,
    0x20c38830600830a18418200c38608608200e18200e18200830e3801021cc38e00008208e3840001c204),
    0x200008000000000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x333_22 : PLift (ExclK d333 s333_22) := ⟨runQ_sound d333_right p333_right q333 t333 exk0 450
  0x2918100291813c480003ad8c2740800002f5cef4912479617505c40c1019c023928b49ed1d74054df9367cd45309cb332b38a6541ad7973820b332b38a6511b019c02392f02928c231cdc5cf119c2ff065d544065cd44321cad31d045d914940ed4bc0cd62f889b63a6800a26d80054b90d9b2b3800a26d8ef2381000a26d802100289b649e00054b910200b3c304023901537e4d9f3514b332b38a6541ac16711b0304067008e4bc021b5e202ff038c0d3022401f289cf6617505c407d80e8023979217505c407d90cb4a68fba3510ace07d808e0d945225e350d336a4d490a94089007c1670bfc1f1022401f1d5d0c60e5c1f65df85d04d284c218a83b40880e080c102aa0090acb3d740e40684468059c629119c2ff07c4197022401f035451c1e492f03358a6a0e5c08940684cb0ef41fb03b40290b3c3b30bfc0e3034cdaa27c062e175008e0d94397132c3bd07ec093148839713043b307c40890b3c3003d7451c03901a111a1779065c0e333602cf0ecc2ff038c5c10b3c629173c2ff02240d51f003b3038c0d3008501e41acb332b38a6537d4f0326f0c8d0000d493358f6c2f88ea95dd10244050fbf3c6cdb32cccad326f09b614944cb0abc0ed40e85250abc19c023928b41d10232cccace37d528029a91e2002874000001963c48ef24bcd1ea408c4d1001518145a1074408cef22190005460516841d10233bc875600289b64641181408c7a12f48962257090200284ca408c0004348f0b1ea50230000df3002928f1e84bca45a80002f208f91ea4c8d0000df30000c7c309000a4a3c7a1000051a0a94ef4258de774090e9e36b8bce2b3895823f8304023976f2cccace259c957023934e4360f073a6000a1328d9b3234a654bc000a1328ef21ea4cd80014e98322c7a949e1cf6367cd4526c895823f830403a008e4304bdd259c95703a008e4b9517d45b4f073a60c8d2b38a6541ac00014682a53db000014682a50014d442b38df54bcca653c4800a13280053510ace37d502329951e20804000322cc81309cbce2b390020028c812f38ace2994d32002879a1d410233c544e00000c2225707a947a8ef23ea0c9a31009ca (by decide +kernel)⟩
def s333_23 : St := ((0x20c38830e00830e18c18e00c30608610400c10200e10200810e3801021c408e1800820820860801c204,
    0x38830c00000218c30c00c38608e38600e18200e18200810e3801021c410c18008208e3060801c204,
    0x20438830600810410c18200c38408608200e18200e18200830e3801021cc38e10008208e3840001c204),
    0x10000000000000000000000000000000000000200008000000000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x333_23 : PLift (ExclK d333 s333_23) := ⟨runQ_sound d333_right p333_right q333 t333 (exk1 x333_19.down (exk1 x333_18.down exk0)) 437
  0x16ed2b3d2e54a2d27b45f516d3bdc9670c100240000ea72f607a93bc8e98864917d45b4ef736b89bc26c496223f430403a008e4a5906e3678b3440140052994d320000ea72f607a93bc8e983ea05773d98c8626d852503b4590024c525132c3bd0abc0ed1640f6632045d417104c60ef430407d80e80238cd417505c41318304023813a0ef40e5333c3040239e1d1c307070e2008928b0300366c4680390be23aa43b426f42aa147079203949bc26c40d51640629173c51b13043b30a940e3034c02115c92860bfc2a5022401f45a859013043b30bfc1f1038c0d33a68a2c45e0ea83a60bd80bfc089007d2785ba05cf0ecc2ff038c0d3022401f1d1ca2c45e0ea83a60bd80bfc1f1022401f4bc0b29252c4670ecc0e3034c089007cb3425b0ca22b284c1119c0e3034c9cc3504df936a106b16f4acf3eecda8336ca65259c79617505c413183040238ef486342aa148117d45b4ef71e5846c0c1008e4a58a223aa0e982f604c10bfc1f1022401f289cf663ab45d417101f603a008e33505d417104c60c1008e2888ea813042ff07c4089007d0442799e4a3ac84cb0abc1fb40fcc96132c1fb15dc0e43d743002cccdaa45e451c1e49e45146c4c10a941f1022401f4620be21de8f5c323051b119c2ff0a94089007ceb81c9451b13042a507c40e3034cc7e1c944c611b01f603a008e26b85773d7051b0bfc2a5038c0d3022401f3a69530119c3b307c40e3034c089007d2e11c309bc26c45cf0bfc0e3034c089007c74754ad01f0a941f1022401f3bd12962588e048620ea83a60bd82b28a6525884c10ecc2ff038c0d3022401f40085bd2b3d28b41d0fbb259c08e8b5d29a4a3cfbf2cccb2d2b4c9c61d046331724525132c3bd0abc1fb03750d44a00ce029951e21c1cdfe14944cb0ef42af03b40052994ef434c80003a9ce983510cd62f74ace29944d10028df33510cd63204ace29948642888ea82f60b24258851b13042ff0a941f1022401f47711683bc8e983ea000a3bdcdf83380a6a1e8490206600093c0c00940440053e98e024a651ea36b44e00028df83514ce029947b0 (by decide +kernel)⟩
def s333_24 : St := ((0x20438810e00810410410c00410408610400c10200e1000000020801060840820801850c20820801c304,
    0x18810c00000208410c00008208610400208200e1020081063801061c41041001850cc3040800c300,
    0x20430000200810410008200410408208200e1020021820081063800061c41041001850ce30400018304),
    0x400010000010000010000000000000000000200000000000008000000008208000000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x333_24 : PLift (ExclK d333 s333_24) := ⟨runQ_sound d333_right p333_right q333 t333 exk0 408
  0x14b051d33a06420b645d047711822b504cb1a297c4454914d12080043360a62022830916a43690f0c64207545d03ac918232189c604fc0ea33a06420b645d0477118215f00b80b651dc46085d97a680f3076808a2144a6d4520bdd0da40f318e4f5d32349bd3edcd412b2c4c237e506b03a91dc2b5129602e1290271923c07191d23d98dfe32189b649e01624a40eb2132d16a12591dc4608ad4008422a2f609bc26d83b203b42f12a68dfe270407b83c82ff37d0d403358c8c31f0bd80d9c2ef035473814702aa040c7411614b291a64d4a14944cb0abcb3414b051d00283bc03b00831dd506b03a80043ac92804608f660ef44910b651dc46089c617644cb0f0c0f31dd506b3edcacb149cc7e1d0c9ae1ce051c0aa81031cdc1031d040211614b291a64d4a14944cb0abc6993500cd6146c4c10a940f32cd052c147400a460477a0029181450c2d917644cb45e51d32f643001dd506b0e2042d3c60df944f90d413083002f88ea90dd0cd844d0a62149cc7e1d0c9ae058928645a912f28c517d45b44c60ee030403a134a4a5873814702aa040c737040c73c08a89bd03901031cdc2f11614b291a645d414804c60c1022a13180e886d4be23aa43b408a84c10ecc0e30bc49bc4fac4c60ee00e826b82aa252cdf413043b3038c5852cd008a44a88562f605cf14804c131f80d518a81031a649cd4b9517d45b44c62a540b84494e8c44817bf00111883ae030001ed06f4b94fbb336ca6513181d53aa4f5d03549bd2c942aa1470737173c34b25b02a73230c7c146c4c10a9cc8c31f051b1304e7d18a83b439f463313183bd00857ba18a44c103542a73230c7c146c4c10d2c2a73244520131807b55245d40c1002929882aa8f6c5cf13043b30d242ff0bbc0e3036008901f80291614f13173c4c10ecc3490bfc2ef0a940e3036008901f802948f0f13173c4c10ecc3490bfc2ef0a940e3036008901f802945a82a73230c7c146c4c10a943c32c909cc (by decide +kernel)⟩
def s333_25 : St := ((0x20438810e00810410410c00410408610400c10200e1000081060801060c40820801850c20820801c304,
    0x38810c00000218410c00008608610400208200e1020081063801061c41041001850cc3040800c304,
    0x20430000200810410008200410408608200e10200e1820081063800061c41041001850ce3040001c304),
    0x400010000010000010000000000000000000000000000000008000000008208000000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x333_25 : PLift (ExclK d333 s333_25) := ⟨runQ_sound d333_right p333_right q333 t333 (exk1 x333_24.down exk0) 403
  0xc613d98c8627188041cdc4cb3184f6632189c62010737132c3001e391d745f516d1ffd16610b478e475d17d45b4a9502b878e475d17d45b42b145857c910f06c603a815d3184f5c4571157001123c45e52e141acfb737d4d4116142f101ecb292b2cc8d03549bd1fea0fc3d70b2403508641308be23aa473707a4c8c31f02f0036407f1e84021170034b1469e9f2b50741132c4371cf04c6023807e03a80ef2f749c11e2408e08a89bd0390fb72b2c30010dc73c1318304023807e48f10674a18fbb3d84cdb299430403a002945a8874324430403a008e01f87a18f811783ab43b80c100e8023807e49e20f73d70df40ecc3490bfc08901f8029219094b37f873c132c3b80c100e800a4b34174096c1e24aca29940e8023807e1460f5c3230c7c1fe8737161051a13045c127307842f7473c18b84cb0ee03040be40f31104bdd2b3c9c1259c62e17505c40ee036934a4dfe2ca4acf175030403b407e00a469308a89c1259c73c132c0ed18e61ba47711823d98d4a32589b61d043c300241031a640ef37d0aca13042ff446c42d338cdf903bcaca0bfd0d4130834b3aa40b826f04c131f8be2338cdf42b284c10bfceb81209d0037d02ff3360a622a1877037d0d4033582ff31f89ae1dc0df43500cd60bfd23c1dc0df43500cd60bfd16a03a8df42b28a6013042ff4a5877037d0d4033582ff49e0a901a2813f2b50770063c0ea25b91783aa0bd805881991dac27a459915c00111793aa434b01ecbe27a54eb84b851d34a1cfb72b2c02135040b826f0c7e120876b30d002a01ecbd83360a622a187701dac27a44440d90d2c07b0084d403358bd831f89ae02e11783aa0bd826f09ac48f00ea45e0ea82f60aca298129605892863ed8bd845a84c237e506b0bc477037d0d403358c8c31f0bd813040f303bcbd82b28a6a26f09b60bfc3c3338cdf42f60aca29944c10da4b2525b02a73230c7c2c904c127302aa14707371704792 (by decide +kernel)⟩
def s333_26 : St := ((0x20438810e00810410410c00410408610400c10200e1000081063801061c40821001850c20820801c304,
    0x38810c00000218410c00008608610400e10200e1020081063801061c41041001850cc3040801c304,
    0x20430810200810410400200410408608200e10200e1820081063801061c41041001850ce3040001c304),
    0x400010000010000010000000000000000000000000000000000000000008200000000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x333_26 : PLift (ExclK d333 s333_26) := ⟨runQ_sound d333_right p333_right q333 t333 (exk1 x333_S2 (exk1 x333_S3 exk0)) 519
  0x31f2f749c1259c30403a008e01f83ab3eeccdb29942f5009400501f80250ed05c10db000a1d003c31e60fbb336ca650f1c0f7177c43217505201318304023807e02e049b3eeccdb2b3c52046245204639189148109402b843c062815d03bc3040b2851d03bc2ff14d85b307180ef0bfd7dd1471287474d1794b847380660fb741ac62a37e43b04350d413234be23aa45d00228acb0390f5d26f48ab45e0fbb3ab4cdb29945d414803b80c100e8023807e49e02aa84049c117504c60c100e8023807e161635e4b9517d2f74acf14804c60d3dd053244bdd270452013183b4002874000287401258a901a2813f0ac427a2a689c10d2c07b2f880000658eb835044c237e506b0bc4acb0aa851c0eacfbb336ca650bd43ab3eeccdb29942f55fb17b07a040ae02e05ea4a2d17d0ac449610f06c60574b4e0eacfb632d92e111dc7461d2073841acdf535042f101ecacb3d74c8d1308be23aa434b26f42aa14700d533000091d1c34a035007a4b811d245e106a3d70ea837d0d403230c7c2f60aca29809bc26c451b13044760ec82f00a941964a583ab3ed851b11d82f00a9419648f03ab3ed851b11d82f00a9419649e00211705ea44a18fbb336ca6517504c60c1008e01f82ca3ed8aca29944760ec8196170516a2ca4cac0aa89bc26c452003a008e01f8a9f3500cd63230c7c26f09b1146c3b20a941961704b3425b05632f74aca299430403a008e01f8cc53aa0d403358c8c31f0bd82b28a6513043b206585c127304412f74acf270496718b85d4171052013183b803cc4412f74acf270496718b85d4171052013183b80da57e202392e545f516d3244bdd2b3c9c1259c5200db007e1a4c0ef2f74acf259c5201318304009063945fcfb63500cd62c90962146c4c111d82a55f74b24258851b0a941980f0d7f13ed89bc26c4962146c4c10a940e3036008901f83ab3ed89bc26c4962146c4c10d282f50abc0de00847565f60fbb336cc912b3c9c1259c4c68d64c912b3c9c1259c63d14804c61e60fbb336ca650f1d7d302b80b81d7110c10f015d14d92e016cc53b3300cb600252961d1c4765f7419814804c60f1c36d0b2851d07185ae0da17dd14712871ce01983edd2e1474d17941acd412b2c63937e4ced4350b7645e0fbb336ca650db52783d74c8d26f4be23aa47983ed851b13043c21d58b2916a49bc26c45200f1c36d2cd096c4d54bdd2b28a6514804c60f1c9cc0aa97ce2ca4acf18f44c60db458503cc693177c792001436c0bd008d01f8864 (by decide +kernel)⟩
def s333_27 : St := ((0x20c38810e00830a18410c00c30608610400c10200e1020081061801061c40860801850c20820801c304,
    0x38830c00000218c30c00018608e28600218200e1820081063801061c41041001850ce3040801c304,
    0x20438000200810410418200410408608200e10200e18200830e3801061cc28e1001850ce3840001c304),
    0x10000000000010000000000000000000000000000000000000000008008000000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x333_27 : PLift (ExclK d333 s333_27) := ⟨runQ_sound d333_right p333_right q333 t333 exk0 712
  0x1407e009443717504c611b030407d808e01f91c53d70dfe1ffc4c611b034f07d80de00280d80c0051a170400501f80254a587380db000a036002910dc5d9132c4710c241fb024d8233d70c8c31f07fa161051a119c5c11ce05e703ec6410f2ce0400283bc0d240ec03740833ea051811c4f6632589b61d044cb1a4c00a0ef03490c202f903b00dd020cd3260790d3380cdf31cdc62917744670d9d8197b080040a981f241e4ea8380cda934fcc8c31f0bd81cdc4c1119c8562f749bc26c4520131846c0c7c304023831f0c1008e0c7c3040238aa416e08ab07ecab822ace0307c4ab333c831f02261064bc134a435030045e4b3336a8ea91ce0c8d14703b42f8822a13044670bfc1f1022401f3ae09bc7af452011b030407d808e26b80e417411c036a4d3f18a44c1119c3b30d2523c2ae0da934fcbd814802ef45a82cf2f60b332b3862914804c10bfc2ef37d51bb26f09b118a43b30d24747554cbd81cdc62913044670bfc2ef4b847842f60629146c4c1119c3b30d242ff0bbc2a503cc8562f609bc26d85cf146c4c1119c2a50f0c856380cdf32f60b332b385cf146c4c1119c2a50da554e4360bdd2cccace18b84c60d241f6177ce694360e0826f09b114804c611b03bd07d80d818e529600283bc0d240ec0374083366c0050c0c2f403dc0ec00a4a6200280d8022407e00a52786050ea837d0d403358bd82cccace29944c141ad00025884321764525132c309024c0004078dfe00280dd020c30017044320aa917d45b49c117505c414804c611b034e0c100e8023807e00292e98b842aa45f516d27045c514804c611b002503542f14a5800a0360029001407e00952962730005336ca6503cc00a4ba528f0f0c005336ca65177c005336ca6518e400a036002949e100010c85d914944cb0c2409300152e44a2deb827185250abc1fb037802149ec34b121ce8713044673a304c1603deb307c408901f8e8711a04c20c008a645e0ea82f602ff038c0d8007d23c0aa838d13042ff00a458525b91783aa0bd80bfc1f1022407e007d2f025b91783aa0bd80bfc08901f801f49e05d02b2c96c8b7073718a45cf14804c1119c3b30d242ff0bbc9cc37e506b46d8bd81cdc62913044670bfc2ef40087842f7462e14804c611b03b80c102f903ce37237f89c61d046331764525132c3090abc1fb0f0c3882f74520131846c023807e177deae259c4c60abc08e18e400037ccdaa3edd80a4b9528b49ed17d45b50003eeccdb2f74a65270496714804c611b01f60da4b25001407e0094e02001407e00952961344ced43600fc60151b146b180028621c400112e94a5902036a85df0da43cc03cd0dd420ce0d2cd0eb24608f6632189c61d042af07ee36d3528b2e271874114944cb07ed2904608da88da0bdd270496714804c611b117586fc51b13043c243404c10ed418f469c3c70db41f6606517a3a083684458a8b3a0836d3a1d06b4b851d34a1cf5d07c8be23aa4acb1308fb711a096c8d8c51b13044670f083682730b29063c962146c4c1119cb3435042aa7aa4aca2994962130446716140f3177ca8b47711723258b2e27184cb0abc1fb4bc0df50028df33524cd62b4ca65008400a1d004d10000d493358ad329942f10028df33510cd62b38a6501ec6935fecb2e27186330ef42af0014a654688dfe0f302af03b06930da40dd020c00033585c134c87342c90962146c2a51cd0b24258851b0a940921a4c01f0bbcfa81e48902 (by decide +kernel)⟩
def s333_28 : St := ((0x20438810e00810410410c00c30408610400c10200e1020081063801061c408e1801850c20860801c304,
    0x38830c00000218c10c00c18608610400e18200e1020081063801061c41041001850ce3040801c304,
    0x20438830600810410418200410408608200e10200e18200810e3801061c410c1001850ce3040001c304),
    0x400010000000000010000000000000000000000000000000000000000008000000000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x333_28 : PLift (ExclK d333 s333_28) := ⟨runQ_sound d333_right p333_right q333 t333 (exk1 x333_25.down (exk1 x333_26.down exk0)) 466
  0x2ef008000014682a50000583146835400847a1001407e009400a036002911a0a620014d44299447018e400014682a5000051a0a94a650000cd62984738177c0f30014303023519d1e44737146c2a55fd873718e04c10f083b20da00f2039c08d177c468009007e2ab808e3514c912f749c1259c304000051a0a94aae259c3c7177c0f3009007e0804005066c089007c864000051a0a942f12ab89670bd42050094aa92f6096223e007a0080005066c62a1ce05e20354acb00142ef038c0d301f84e046601f2464c0090025e900db57a602292e5475cacf2704796131842d14b08a143549c118f49fa063c0ea0010a8126f4fb72b2c63935042bb18a91072704a6241acdf929f0a7727e86330f0c0f33500cd63230c7c0da10d414702aa194cf5c3230c7c161438802284c22f88ea903a917d2f74acf4a597ab45f4bdd27047961cf123c1ce517841bcead49e10174a18fbb336cbdd29947961cf116a2ca46990aa852035147961318b3425b02c03514c912b28a6527321b02f749c11cf04c603a8851270473c18f44c610b459f435476637f873c02b910222848511d04522214474116cc96e06648511cdc089293c7921a783c329f03694b85287474d1793d7451c41acdf532349bd35046391308be23aa4fb72b2cb291a64bdd18f45250abcb3425b02a73244b2414944c60abc9cc16b8f6632189b60dc9e8622717a15e7000448f07fb4a40ce029a89b60dc876116b8f5c0da1278474cea92f88f0e0f083683ae05ae3d7036845a858914b02a61308df941acb2925ccdfe19083cc0dc8b341a650da0db50ee02e09730f1c49103a875c43a489c13045a441acbd918e4df943910d43edc3c32b2cf5d0da49bd07191d718f436d49e01624a18fbb336ca6518f516a10b49730f30a6d437ca6843680ae25cc3cc0b5106b32349bd1e487380da4f5d124459f43540ea0010fb735046390f0cacb149cc7e79f09ae11f517849e04c22f88ea92c942aa147096c73ecaca29a83cc0dc82a70aa851c2c909cc03cc69308e4c9118f462d0f1c7a133f12e545f516d2b3c9c1259c73c13180d5298cf5c2c9096218e03c20ec808d21903882f6073713040890d2c59f2f74acf259c73c131807b177c1a111a090207c8d9b (by decide +kernel)⟩
def s333_29 : St := ((0x20438830e00810410c38e00c30408e28400c10200e1000081061801061c40860801850c20820801c304,
    0x38830c00000218c10c00018608610400218200e10200830e3801061cc20e1801850cc3060801c304,
    0x20c30000200830810418200c38608608200e18200e18200810e3801061c410c1001850ce3040001c304),
    0x400000000000000000000000000000000000000000000000000000000008008000000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x333_29 : PLift (ExclK d333 s333_29) := ⟨runQ_sound d333_right p333_right q333 t333 exk0 706
  0x2fe02241672f60737173c4c1119c3b30bfc1f1038c0891e88bd81a4836803c80e702345df2ccca6537d4079034c01f0d242ef00002fe02240050bf808d37d407e007c2ef31f80050db02f4023407e1e8400a0edc3490c202f403f00d800a51e225880003358a6110dc73c17504c611b030407d808e01f80003358a61170436c0f2c963001407e0095562367cc4613180e8023807e0000cd61704a61273069618f036c462000501f8025134400501f802521900050db02f4023407e31f800501f80251e84973259c3c703dcf073ab4e9d309cbdd11b01f6177cb2547f02ff3adcd403358c412f5c3670bbc2d9475d17d45b479617504c600143030234693009007e0000bd717049633a611f735145e3131846c0c0c08d009128b49ed1d745f516d3a8863900283b70d243080bbc0ec036002926d8c2400289b60b651d745f516d1e585d413191f23500cd60bfc0e30224c9c0ed00052f7096600289b161e0bdd18f446c0f1d55d3500cd618e036832700f31a4c5df00289b1035400a26c402100289b101ec00a26c45c100289b60bc479d01fc0253514c9a0d2e1dd3c309c614944cb0abc1fb076851b0a94089340430907ec0ed7bbc52205741da022401861cc275086d86913041da0228f0326f430007c8fb741acf5d35042aa14704683404737119c0e318e4df9059c4670bfc0e302250d42f8896c74284c1119c2ff038c08927303b40b8d2e545f516d35161d8271873c149446c0abc1f60b783ba0f0849147b44cb0dc81fb874c69e5b8ca6808bdeef086c52203a986913041c661a44c16ff12e14a1d1d33edcf5d3c0cd4126f479211a036907c8df941ac3c314702aa33dcf5c0f0836807c45851ce0be225b1eea18e04c1119c36827300f31a4c5df61b89bc18a45cf13042ff02240d50768df426f051b13042a507c40890d2c4961cdc5cf146c4c1119c3b30d242a507c40e3036002155609621cdc629146c4c1119c3b30d242a507c40e303742f18738f0737f89c61cf04c611b01f601ed8693500cd625884c1119c5c1323400a0ec834903b00dd020cf6c00142fe0bbc0ec03600294788ea947a12e54a2d27b1cf062e17504c60000bd725883c3009034e01f80002f5c96217041da14942af036008e01fa1c93c58525131846c0d502af03782f10db03cb00102c0310473718a43b30d24c8d6190c411cdc6290ecc3493361ee51e4473714944c1119c3b30d242ff0bbd2788e18c9b322c7911cdc52513044670d24bd9478cc9b322cc412f5c6290ecc3491d1c491146c4c10bfc2ef0a941f103cd85f13042ff0a941f10f0e381326cc8b3104bd71cdc5cf146c4670a943698b98dfe32945d414944c611b01f600a46938df0ca5311873c13183040abc1f60090639273000003b00d8023407e3c0d23c00143030bd00fc036008d26b985a47789cb27009666154a4f2af51d93c38a4547511cf001123c4788f6c3c48c9c31189cc0f0c36d03cc6933ae106f14812e53eeccdb26c4796131846c07d85df001436c0bd008d01f8c2446200000bbc020001407e0095188309c69618f04d12ca40050db02f4023407e00283b20d240ec03600293aa4e982588e047b809621cdc5cf146c4c1119c3b30bfc2a5038c0893a44962146c4670f083b20a941f103c80e702345df034c07e007c3490bbcef4001407e0094f74001407e00951881a5863c0db07a1001407e0094f663bc8c811a5863c2190acb (by decide +kernel)⟩
def s333_30 : St := ((0x20c38830e00830e18c38e00c30608e28600c10200e18200810e3801061c408e1801850c20860801c304,
    0x38830c00000218c30c00c38608e38600e18200e18200830e3801061cc28e1801850ce3860801c304,
    0x20c38830600830a18c18200c38608608200e18200e18200830e3801061cc38e1001850ce3840001c304),
    0x8000000000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x333_30 : PLift (ExclK d333 s333_30) := ⟨runQ_sound d333_right p333_right q333 t333 (exk1 x333_29.down exk0) 854
  0x1430303dc0050c0c0f7001430303dc9bd23e85c40d3800a13281fa00002fe0224963007c2ef1ea40050bf808d00142fe02340000bf80893a687a923e82f400905c40d3807e31f80052b389531ea4cd800143030bd008d01f802429880050bf82ef023402441ac0050bf82ef023402449e10052728e04001430302340050bf808d3a607a93d7402448fc5c40d3807e34c80053ee8d4434d4cdb2b38a65035400041e0fbb3808d3033587a91904f6c0014c9a2b38a650f2d1e2001407e009400501f802534c80053ee8d44336cace299496223f469618f0e043c4800501f8025001407e0094d322c90c420014fba3510d35336cace29944e000003c10ec83490bf82ef00003c10ec83490bf82ef30900002f5cbc825888f81ea464147880003ad8ea73100c220da400a0edc3490c202f403f00d800a49540000eb63a9cc40308895c3810ef23a60fa800283b70d243080bbc0ec036002900140243504dad4a651ea408cf742f4895c1ec00050c0c08d001430302340050bf808d322ce9a23e8024171034e01f800030887a93bc80054b9106e3a607a900a49543810000024801f3db00053678d4529940d53268005255c8fe0014e98322c7a90f0c9cf171034e00280d800a4f6c001495723f85df2c94005475917d45b4a611a5863c310800501f80250014d44299496238108fd255c69618f118800148fd1a5863c171034e138000523f469618f05c40d387b0879cfb63500cd63230c2226f09b125888fd18a45cf0ecc3490bfc2ef8788fb63500cd63230c2226f09b125888fd0d282f500940d500002ef00809cc3a60cb13514bdd2f48967240875013684800c2420a024c1cb3514c91270496713540d53dd05e703ec7a1000051a0a943c3001407e0094f7423f40f11d580050234e98273c7a918e5ef43514c91259c69718f462d4b9528b49ecf6f3c54e980da40050c0c08d00005831468304000051a0a940f345a8024171034e01f8c7e001407e009400001f8ea923f47a917883cb0db11e2000008d007cf613a602ef01f92443dd086400143030234ac23eeccdb23f847b000051a0a94ac23eeccdb23f847b177c3c33a6802417104700d3807e255000014682a501f800014682a517045e2310800501f8025001407e0094a5e3eecf70336e38b3ed8c9b322cc412f5c791170051b0d282a50350020743cd45311874b135447b0d5020503787a10bc49cc48f069618f118800142fe02340053a60c8b1ea48fa009118b3da8ebb171034e01f8c9a381000523f469618f05c40d384e000148fd1a5863c171034e1ec0acb404400549ed0053dd0d441a5863c0db000501f8025000058314682ff0bbc46841f534d18f036c2b2cdad408c00a03b00dd020d0233dd03cb3aa400a03b00dd020d0230f2d1e2001407e00952f0001407e0094000160c51a0bfc2ef11a036c17883cb47a8fb02588e043a8800a03b00dd020d0230f2cc2400283bc0d240ec03740830028c9029a89b10d242ef03c4c424000da800283b70c200050c0c08d49e00d801f80290028c9029a808900283bc03b11e2037408300a50002730000023407e0090c7e408c00a03600290000d9933589cc4000da817040050db02f4023407e26b918800002ef00811ea4000da803c44d100283b70d243080bbc0ec03600294000da830910f8022407e007cd9a3500cd625884c10bbc00a0edc3490c202ef03b00d800a587d3c44d9a3358c412f5c63316fc52513044670d240f127311e236a000529942ef03c4c2441ac0003ad8ea73100c223ea000529940002f5c96203cd1ea41f4f743ac4c2c5e0cf073ab4c272f744c611b01f63504dad408cea218e400501f8025001407e009400a03600293db0b24273069618f036c4bc1201434cf023230c7c30b09b60ef40dd020c0002f5c3bd0360f1247a80003ad8ea730885c1000009201e401f3ea0c9a2588e041e480050db02ef023407e4bccb24000008d007cfbb34c0cd61e9007e00142fe02340000bf80892cd001f0bbc07e34c07a9435000041e0fbb3808d3033585c1258cfa63bd0009404400a3678d453358c7c309ca651a5863c0db07b02f4895c2408198 (by decide +kernel)⟩
def s333_31 : St := ((0x20c38830e00830e18c38e00c30608e38600c10200e18200810e3801061c408e1801850c20860801c304,
    0x38830c00000218c30c00c38608e38600e18200e18200830e3801061cc38e1801850ce3860801c304,
    0x20c38830600830e18c18200c38608608200e18200e18200830e3801061cc38e1001850ce3840001c304),
    0x8000000000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x333_31 : PLift (ExclK d333 s333_31) := ⟨runQ_sound d333_right p333_right q333 t333 (exk1 x333_28.down (exk1 x333_27.down (exk1 x333_30.down exk0))) 775
  0x9001436c0bd008d01f80003a9cbd81ea4ef23a600050db02f4023407e4a58e04001436c0bd008d01f8d320014fba3510d35336cace29940d50000ea72f607a9190400a13003b20d240f33bc8e983ea000a036002910c879b1764525132c309024c0003a9cbd81704e982cd05e703ec6410f2c00501f80253c60b24258879118a452513044670d242ff0bbcfb7335800501f8025478836c37d400501f8025134400041e0fbb3808cd63bd000a03600293bc836c34c800a32189b6000008d3eecd3033580241d998503aa0e982f604c1119c1f100002fe02240e426f4b292cdcda84bcc02418e407e37d51ea1a4c00a37ccd443358c812b38a6517883cb21900000248079007d1dc45a0ef20d24fa800280ec0374083408c3cb1e8490206600050db02f4023407e0000ea72f607a93bc8e98002851a13002f50354e04295128b49ed17d45b4ef7367cbdd23f5edb4a2d27b45f516d3bdcbdd27049670f1c36d000051a0a9430003cc00014682a50bc584b4a2d27b45f516d3bdc96701fc02503540050db02f4023407e47880050db02ef023407e3810acb10dc73c17504c611b030407d808e01f80003358a61170400501f8025478836c0000a6a47711683bc83c3611928b49ed17d45b4ef7259c63d18b408d01f85df000009201e401f47711683bc834938100050db02f4023407e1e841da14942af024c0b827185250d502af07ec0de00280dd020c30017040fb0f2c5bd038c0d3007cfb63668bd8258879617505bf119c3490bbc0f131f8e91259c46c0f1c1f603dc00545f00b84a409c61d04642132c3cc0dc82af07ec0fc1a4d23c177d8411e6c7410abc27511b02af07d80ed08a8467038c5bd3edc9bd15b51783aa0e982f602ff022529658e45cf0bfc2a507c40e302247477b5873713044670a940e318e43b433f12e545f516d27041f67a2c73c18f4525131983c0f3037260dc72004fd8322f88abd0da0eb83504c8d1e48df941ac09518e03681fec56d45e0ea83a60bd80da01f14a582aa33dc4670da01f1161582d18e03c20a941f11d1c0f31a4c5df25b0275119c2a507c4275119c2a507c408d177c9cc076896218a45cf146c4670bfc2a507c408903541da37d0962146c4670a940890d2c4961cdc5cf146c4c1119c3b30d242a507c40e303600211dacbd81cdc62913044670ecc34907c40e303742f18ddcdfe2f749671cf04c611b01f601eded13668c8c26f09ac25884c1119c5c13d7459525884670a941f11654962119c2a507c408d177c07e0bbcef4001436c0bbc08d01f84d1001436c0bbc08d01f88642ca40000248079007d1dc45a0ef20d24e04001436c0bd008d01f87a12b2c90206600050db02ef023407e13810110028d9e3514ce029945e20f2c7b00b28acf4b950053eeccdb29949670b28acf4b950053eeccdb2994967001430302345d01a4c0050c0c08d4bc002401f800014682a500002fe1ea408a007d1ca45f516d36b8bdd2b388fd00000e27b311783aa0bd8146c3c20a940f2038808d177c7a91a4c07e4a5800014682a5170400014682a50d2c00014683bd0d242af1d580000bf8089007c86400002fe022401f33600050c0c08d01f80242988000023401f41ac000023401f49e100038100003664b241ea40003ed4d401ea4da83358df50bc42ca2b3d2e54a2d27b3eeccdb259dec74a692f44b9102436b8bdd23f407f009400014682a500002ef008062a3edcd9e336cb344014a6517880d50000cd61ea400529940d50014a65177cd3200003c10ec83670d242fe0bbc0000bbc02000280dd022408300a47a100000e21ea401f1a4cb253ea000a034c08901e402900003c10ec83670d242fe0bbcdf54a644e00024198002501100140294054fb03830d3a0f2c7b03c0cc33 (by decide +kernel)⟩
def s333_32 : St := ((0x20c38830e00830e18c38e00c38608e38600e18200e18200810e3801061c408e1801870c20860801c304,
    0x38830e00000218c38e00c38608e38600e18200e18200830e3801061cc38e1801870ce3860801c304,
    0x20c38830600830e18c18200c38608608200e18200e18200830e3801061cc38e1801870ce3860801c304),
    0x8000000000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x333_32 : PLift (ExclK d333 s333_32) := ⟨runQ_sound d333_right p333_right q333 t333 (exk1 x333_23.down (exk1 x333_20.down (exk1 x333_21.down (exk1 x333_22.down (exk1 x333_31.down exk0))))) 364
  0x24009002400a4604fac3dd0eb15cf52453d94ca5312c9c507ed1eb4604f060e71738311907b32449633d7528b49ecfbb3514a6513180e802391d345b49b15ccd1dc4608f0c26d84cb11c4ea9000051a0a951ea30b0fa81ce00052f709664bc0ea22928c282f7473c17505c43e98ef40000cd60000cd648f000033591ea435000a32549c526d8ea90014bdc34c129686ac093312c9cb2714525132c2af03b4a362b28a65272c9c003a008e47991d634c12963ac4f6c0000d9934c0cd645a8da80e5cc9626d84cb07ec0ed07182aa148008e475cead34c12960028f0b477102346209631cf8fbb11b01f6023a3543eecf1614804c60abc1f603a008e5cb8ebc2f704c611b030407d80e80238a4541d90711d0422537e506b4a1c2aa0e345d417104c60c100241614f6c3edcaca2730f0648f01672f7446c0c1008e0060167119c2ff022473e119c08941b09bd3d7416714804c611b030403a008e26b8676146c4c10ecc2ff038c089170416726f09b118a44670bfc08903541f22f895350bfc1f10224c4228ec962173c51b13041f10085cec45e04c10ecc1f1038c0d3022401f49e073e119c3b307c40e3034c089007d0020da91783c0851b0bfc0e3034c089007d23c0aa838d25885cf0bfc1f1022401f16160e82b5074114944cb0ef40ed4350fb73dd0ea935060e33aa0bd8258851b13042ff0a941f1022401f47aa1a63adcea7146c4c1119c2ff0a941f1038c0d3022401f2730fa80014a650014a6525891794bcd16d3e984d13a8800a26d81672f744c611b030407d808e35050233090167308cbd813044670bfc1f1022401f0000df341e92f33bd000940447922f4895c24081982c9400a4605172408cea22f487b00024c330d68d8f2c64abf (by decide +kernel)⟩
def s333_33 : St := ((0x20c18810e00030410410c00430600630400c18200e1000081060801021c418208008208e3060801c204,
    0x20438810400810418c38c0040860863840020820041020081063801021cc10410008208c3040801c204,
    0x20c30000e00810410008e00410408618400e10200e18200010c3801021cc30618008208e1040001c204),
    0x10010000400000000000000000000000000000000000000008000200000000000000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x333_33 : PLift (ExclK d333 s333_33) := ⟨runQ_sound d333_right p333_right q333 t333 (exk1 x333_S4 exk0) 557
  0x22003ac91dc46090743528c3c16382ae171c3b51460737130825b41d0f663528c9630f02be216d0743d98d4a3258c3c16380ae0010c8d2f88ea9216d0743d98d4a3258c3c16391881fec04f41d0f6632582a67c492e03d98eb23528c9616382be45a885b41d0f663528c9630f058e0ab8693216d0743d98d4a3258c3c16382ae00840ae2f88eb2460858e0af8c7e077cf66321858e0ab8a621d851dc45c8c3c16382ae4d285c741d0f663218c3c16382be09a89bd11190743528741111907435287411119074352874116e044641d0d4a1d050fd41d0ad463712517c3423400141f506707a70c00c330ed11d214c41a306841f24b84acb0228f5d14718d74d28b29634800507d419c49e0b343aa4be211191dc41d0d4a30f07411494eb845e55674b810743ac8d4a149516a013d0743d98c3c1d045252988c8d26f61fb2f74acf270473c14804c60ef4304036002909a82aa633507430f074116145c70ed458b7c218c8630c3b8147020118cc30917404c2096cbe23ac918241d0d4a30f074100141f5067020203b528141d0c9608080ed4a0507432591792b2c89241d101a3690d4a3258c3c2cccb2d22490744068da43528c9630f0b332cb51793440d0b62f80bd0ee030414704c2099020146450743528c961d058b941d0d4a32591792b2d2e102b92471cdc629038c0d30224702366a1f618a45cf02240d587c40e40c0058b1d045d1068c1a162d018a49098af0ecc25a341877f057453b45e05367c0c25a87b06d50678d0b08d12240588009474cd9b30cc4c20ed0300096d28745e52e141acf5d350451c404462a03ccb2948f4585080473817402020390acb162c7371705efe128020287c43b30bfcb3406600e445e12783234be23aa477f3ac91823528c961d0523c8e54a1318a45cf0bfc0f34b812863528c9630f116a62950741d046936280c3c008639047711723528c9630f07414d280ae2f88eb24608d4a30f0c7e48ccf663218a6248b9074325874109a89bd0ad479225b05c719ec3b57be47411308300096cbe23ac918241d0d4a30f0aca29a869b0af84462f88eb246090743528c962b28a6a1e6c74114942a62c909cc08091823528c962cb89c618cc5d90ef42be03b400507d419c14712f0626c3b53a58ad662587a7024c30103cc51c0ed06330c245d01d044c209a896c477118241d0f663528c9630f09c60b1122941d0f6632589b6219122441a8c8c31f03b3022401f36a98913230c7c2c90aca29803b3038c0d3022401f41e9d144b8117841a8ea830c8bd80ecc2ff038c0d3022401f34c81df477118241d0f663258c3c2718633176458e147c2be0aa4abc623121f065c1f23500c8c31f00e3034cc42 (by decide +kernel)⟩
def s333_34 : St := ((0x20c38810e00830418410c00438608630400e18200e1000081060801021c418208008208e3060801c204,
    0x20438810e00810418c38e00408608638400208200e1820081063801021cc10410008208c3040801c204,
    0x20c30000e00810410008e00410408618400e10200e18200810e3801021cc38618008208e3060801c204),
    0x10000000000000000000000000000000000000000000008000200000000000000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x333_34 : PLift (ExclK d333 s333_34) := ⟨runQ_sound d333_right p333_right q333 t333 (exk1 x333_33.down exk0) 645
  0x190e024cb2e03b529f47711723d98c8627182be00141f50670ce014942a62b819090f107391744ac71e58738161052b0ad425b066117841a8ea837d0d8a30c8bd8173c2ff022401f49e1f2b4a051823d98c862718633176458e147c2a92af0000403cd9a00141f50670abc34c0fa63108d1a1e445cf146c4c10bfc089007c3bf146c0e30efc51b038d9040efc51b038c18a174427f0efc5200ee025f03a07bb14943bd0c2426433602010ae5f2614943bd0c2409363fc3790efc5200c1025f03a059a14801f21e4808a068402703a020135042a61ce062a17418fa13042ff03cd01145e4ea92f898f526f0737173c0e33ae018a2f605cf038c6930aecbd818a43b302245df49d079118a44c103543bf146c0e3034c02104e8c321cdc5cf0ecc2ff022401f26b8f5d49bd0103d70d9a30c87911cdc0e3034c52b8e7d06a30c87911cdc5cf146c3b30bfc0e3034c089007cd32346906a1e44737173c51b13043b30bfc0e3034c089007cfa82ca42cf2f603b30bfc0e3034cb3425b10032f60b240ecc2ff022401f2730df92374c322f60b242588737173c3b30bfc0e3034c089007d0d47c8506a4040fa63d70df43230c7c30c85cf0ecc2ff038c0d3022401f1fec4a563c03bd024c0e447711723d98c9626d82be1d84dfe3690b1e0ef40ed4a7d1dc45c907430f02be7c70ea82f60b242c502b4022401f16e0c8c2c90b14038c08902b86532c90b14038c089194d2954a3cdf42c90b14038c08902f44a017448e2096816c07c87380660aca173c0e302258eb37d51790ed03003234ea92f889463230c320bfc0e30224eb81294629173c2ff0ad008903542b13668bd82b2802149a8c8c2f60b240ecc2ff022401f435126532300e3034c089007cfa83d749bd25b05633668bd82b282ff038c0d32730d4116144a088158e604fd90e16102b40a91260130451c3504acb1ce019841a90103e98df43230b242c509bc26b0962173c3b30bfc0e3034c089007d23c0000fa634c4d8c8bad2954a3cdf43500ce00ecc0e3034c089007c2c42b80c322f602ff022401f09a8ad13d705cf0bfc2b4038c0d3022401f219000037cd07a8e68a6b0c2529e47711823d98c9630f09c618cc5d9163851f0af82a92af00003628b153108da84b8525b2b51290477117241d101a3690d4a30f0b1f0af82022c7c3b30ad00e3034c089007c2022c7c3b3038c0d3022401f077cf5d0808b1f0ecc0e3034c089007d1880808b1f0ecc0e3034c089007cc7e6384d9a3628c32022401f2cd02b907b8c8c31f0c322c7c3b3038c0d3022401f0b104a03230c7c30c8aca038c0d309a8d410028b1e34c89bd25189bc3230c7c30c82ff038c0d3022401f3ae096c9020c322f60b1f0ecc2ff0ad00e3034c089007c9cc0808b1f26f09b60ecc2b4038c0d3022401f4d285890808b1f26f09b60ecc2b4038c0d3022401f21903b53a58d1518cc5d01d044c247711823d98d4a3258c3c26d90d47c5cd1518cc309174079b1d0452547711824360d4a30f0b190a981df4a411dc4608f663218b1f2718633176458e147c2be0aa4abc0000d302984c4236a000937d4fb7 (by decide +kernel)⟩
def s333_35 : St := ((0x20410810e00810410410c00410408610400e10200e1000081060801060c41820801850ce3060801c304,
    0x20438810e00810418410c0040860861040020820061000081063801061c41041001850cc3040800c304,
    0x20430000e00810410008e00410408618400e10200e1820001063800061c41041001850cc3040801c304),
    0x10000000000000010000010000000000000000000000000000000000000008000000000000000000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x333_35 : PLift (ExclK d333 s333_35) := ⟨runQ_sound d333_right p333_right q333 t333 exk0 691
  0x196d0224fb63aa0c8c31f0c322f60629173c3b30d246a33ed8c320bc000a0ab85d00084691112c4c10d282f001e844b130434a0bc007a25e00d401e80201dfe3a465a12a622e80040ad4201039008a13042f00968b038e904c10bc025a2bf9f4e17092a10588978096807a4a712e1474d01130cc4c206600d50a9802149e41f225e00d401e80204d284ff01e80204620df9658c2f003510d42f8897826f00d401e80203ae0f5d3504fb7323444b30c84c10d282f0035007a31f8af42f609bc26b02f001e923c0588c320bc007a45a844b2b28a6a130434a0bc007a00802c4112c9bc26c44c10d282f0035007a09a85c02b58c8c31f0c32035062a09e8df43230c7c30c8bd80bc03b42ca47c037d0bd80d280d40080b3425b0af937d0bd82c902f003509cc18dc2c53aa0d403358bd80c007911cdc00a0ab800a0ab800a0ab800a0ab800a0ab818a34900ae6578a7205881d51d042b907547410a991d33edcf5d3234c3318a8be23aa517900282ae48f000a0ab8cd800282ae31f8df941ac00a0ab916a001407e09a8acb26f4b2900282ae2cd096c00282ae27302cc0754ea82f607911cdc4c10bfc00507d419c00141f5067000507d419c29c858141a8eb71cdc2ff038c0ef0bfc0e32f64fb73d740002f5d0d42b2c9bd06281d51e4473713040e31ed81d51e4473713040e312bd06b26f4c8d18a8df907549bc26b07370bfd0d46564c321e444c10bfc0e331f8be23aa43b40754ea837d0bd81cdc2ff0d2caf42f609bc26b02ff48f016230c82ff45a80ef2f60aca29a87911cdc4c10bfc2c403bcbd82b28a6526f09b11e4473713042ff038c0d809a8b290754ea837d0bd81cdc6292cd096c0754ea837d0bd82c907370ecc3490bfc9cc02285d08bc00893aa0df43500cd63230c7c30c8bd82c909621e442ff0bbc6930754ea82f60737173c3b30d240f300141f5067007a1e8451c2c646534040fb63d70ea83500cd63230c7c2f60b242c509620ad0e4b41d101a3f00dfe3528c3c0ef42be03b4083392d18237f8c3c0ef43090af80ed024c5db3f00f662cb82be03b40937d24fb63d70df40ecc3490bfc2b403bcfb63d70b2418a43b30d242ff0ad00ae176cfb63d70b2418a42b403bcf5c0bfc2b40d2c4af0ed0c8d3aa4acb2f885813d70aca0ecc3490bfc2b43ae106b02b8ea82f602b431f8d4103bcf5c3230c7c2f60aca29a82ff038c0dd02240830b100ef2f60b242b28a6a0bfc0e30374089020d16a26f40ef3ed8bd82b28a6a26f09b60ecc3490bfc2b4038c0dd02240832c586533ed8f5c3aa0c8c31f0bd82c90b1418a43b30d242ff09a896c158cbd82b28a6a0bfc0e3037408327305d0176d01a3f00f663528c962cb89c60af85db4068fc03d98d4a3258b2e27182be1a8cfc037f8c3c2c783540be82be0211d194608b2e0d502fa0af80841a8cfb637d0c320d282f00ad007a6550fc00d502be176d9543ed834a0bc02b448f0b252b2cd4126f45c1035402103bcf5c2f60aca29a896218a45cf0ecc3490bfc2ef0ad00f334a4df42c90b142b28a6a173c2ff0bbc0e300a4693176d01a3f00f663528c962cb89c60af863916152923d706290ecc3490ad1f443d70c322f609bc26d896217283540af8021219196d4040ea83500cd63230c7c30c8bd818a45cf0ecc3694a3594f03c83694040fb63500cd63230c7c30c83c3 (by decide +kernel)⟩
def s333_36 : St := ((0x20c38830e00810418c38e00410408638400e10200e1000081060801061cc1820801850ce3060801c304,
    0x20c38810e00810418410c00408608630400208200e18200810e3801061cc30e1801850cc3060801c304,
    0x20c30000e00830410008e00c38608638400e18200e1820081063801061cc1841001850ce3040801c304),
    0x10000000000000000000000000000000000000008000000000000000000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x333_36 : PLift (ExclK d333 s333_36) := ⟨runQ_sound d333_right p333_right q333 t333 (exk1 x333_35.down exk0) 780
  0x282ae037408300280ec037408319045d8147d27600282ae1a4c00a0ab80213ae00000f043b20d9c3490bf82ef3bd00000f043b20d9c3490bf82ef3ea00000bbc02000002ef00812960028c2c147d2f000280dd020cf1247a800507d419c49d91ea3e9836900282ae0028c2c147c00a0ab830049d8cd603cd1903c6869326b800a0ef034903b00dd020c59400280dd020c00a03740830a980000bbc02000141f5067007a4bc0ef4002863217605c9147d2763bc836900282ae0374083478800a0ab80003ed400a0ab92f003ccf1a46411ea1a4c00a0ab80dd020cef23ea000a037459426f400a0ab802000280dd020d1e20000f5b32300003d6cc8c00282ae00845d031f05dd3ae00002f5c36900282ae00282ae0000f5b3230c4231f00f31a4c000007cef40028c2c147c00a308851f01e85c13bc80003bc8c7d0000ef231f40000d240d417400212f640002f5c5df0000bd70da400a30b051f18e40002f5c00031f000a0ab8f121a4cef203cc00a0ab80dd020d1e226b800a037408300280dd020c2a600002ef008000a0ab80203c48c7e002863217605c9147d1683a9cc7c0da400a0ab800a0ab800a0ab8c7e30880f31a4c00a476d1910000bd70d2c00507d419c1470e9800282ae00291db460400a476d1810a991723a605c1008400a0ab83c300280dd020c8640000bd70da400a0ab800a476d18100291db46042a645c8e9803cc6938878fb63230c320bfc0e3022400a0ab99773ed8c8c30c85de0f083b20da02fe03cc639034c01f0d242ef00282ae01ed9723ed8c8c30c834a0bc00d401e80201704ea93d740000f043b20d9c3490bf82ef3bd09bd00003c10ec83670d242fe0bbd1ea165128700003c10ec83670d242fe0bbc0000f043b20d9c3490bf82ef4bc000a0ab80dd020c00a0374089020c02900280dd022408300a42a600282ae1a4d06b2714c3300282ae00283bc03f000507d419c14712760da400a0ab800a037400507d419c147127602280fb0d2c00a0ab869312bc0893ed8c8c31f0c320ecc3491a8cfb630c82f000282ae17400210f0621902251783aa0d402f60629173c3b30d242ff0bbdf5345e0ea83500bd80d280d401e800a0ab85d000843c14a5800a037408321900003ed436900282ae8850d4a2cb89c619085d80f302be1ec4f6632189b614943720a980f31a4d06b00003c10ec83670d242fe0bbcfa8258c00a0ec834903b00dd020c5940025f3f4040df43500cd63230c7c2f60b242c509626528df42f60b242c509620ecc0e30229f3a6515288650193b001051c0f0c3691d044c20804eb225b118241d0f663528c8630f0b2e27186420af99363528c3c2cb89c61e6c6420a9800a460400a46042a60000bd700141f5067000507d419c1690acb26f451c176cfc02cb89c60f303720af85db2cb89c619083cc0dc82be45e458541acd1f3f00b2e27183cc0dc82be1ec4f6632189b614943720a98d243a6cfb60da01623d8c79118e04c10da193164b02b912a8e9b0dc81a32b2c1980a98f5d3edc76618e036826b8f631e44638130436831f91d31470c3337e4b293a6cfc02cb86420f303720af99270b500ae176d1782c903c20da02b42bbc1a306852833a6c3c20da025a018ce9b0da0aea342c2b409680c240447fb474cd414b847a108051793edcc8d2b2c63926f458541acbe23aa620f3ed8bd826f09ac18e036848f07a237d0bd80da0b342bbcfb63d706380da116a347cfb626f09b618e03c20da02b40aa4b167cd4fb63230c7c2c90b142b28a6a0f083680b106263ed8c8c31f0c322f606380f0836809a896c49f8df42f60b242c503c227300f3298cf5c18e03c20ad00922190693000008801e40d50d245df00003c10ec83670d242fe0bbcc4200003c10ec83670d242fe0bbc5944a1cf03 (by decide +kernel)⟩
def s333_37 : St := ((0x20c38830e00830418c38e00c38608638400e18200e1820081060801061cc1820801870ce3060801c304,
    0x20c38830e00810418c38e00408608638400208200e18200810e3801061cc38e1801870ce3060801c304,
    0x20c38000e00830418008e00c38608638400e18200e18200810e3801061cc38e1801870ce3060801c304),
    0x8000000000000000000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x333_37 : PLift (ExclK d333 s333_37) := ⟨runQ_sound d333_right p333_right q333 t333 (exk1 x333_34.down (exk1 x333_36.down exk0)) 668
  0x280dd022408300a400a0374089020c02900282ae008106b3628eb83bc800a3d6cef23b04c7c03c4cd80001078403cfb53c691903e991ea1a4c00a19045d817242f90aa4abc00002ef00800000bbc0204a5800a03740833c480003d6cf1a3bc8cd847a80002f5d29447a83690000f5b3bc8d3000000e23edcfa64640f1a00a4693002864117605c90be42a92af09ae00283bc0d243080be40ec0374083165000a0ef035303b00dd020c00a0ef035303b00dd020c2a60000da834c0cd63bd000a0ab80dd020cef2381000036a0d30335800a0ab80e43c6919047a80291a4c00a037408300280dd020c2a600002ef0080ef4002863217605bf147d2f33a9ce9831f036900282ae03740833bc8e0400000e200282ae4bc0f1a46411ea00a469300280d3022407900a4fa8350400a0374594002864117605c90be42a92af09bd00282ae0374083002864117605c90be42a92c589c50000fb537ccd8a0000fb537ccd8a00840000f043b20d9c3490bf82ef3360c4200280dd020c00a0374083362800a2c780213504b3c00280dd020cb190a9800037ccd8a3358369002864117605c90be42a92af000a0ab800a2b102a92c58693258c00a19045d817242f90aa400a0ab80dd020c0000f043b20d9c3490bf82ef3504b2527140000f043b20d9c3490bf82ef00003c10ec83670d242fe0bbcb163108b3200282ae36a000a0ab8da800282ae00282ae18a8da80da45df00282ae01ec00a0ab800a03740830c00da803c45c17d60fb630c8bd82b282ff022400a0ab8b083ed8c322f60aca17783c20ec80f318e401f0bbc00a0ab807b2aa4fb630c8bd82b282f001e80201704d4100280d3022407900a52f0002864117605c90be42a92af096341ac00a0ab808900282ae1a4c08300a400a0ab80201704962381000a0ef034903b00dd020c5943c0c009366c0003ed4f6631f0be10000fb53d98c7c2f842a63bc800031f000a0ab8f123bc800a30b051f4bc11ea26b800a3100c2c47a8ef2336000034fcd303358c87312cc2c0aa4abc6488c96024d2ea4a410743d98d4a3218c2c2cb83bd0af80ed7cc10743d98c8630b0b2e1d0463317245250a9800a0ab8d320000fb53358ef40028c8630b02a92af09bd00282ae3bc80003bc8c7d6475918065c1f23bccd4031f4aca29802ff038c0d30028c2c0028c2c0a991793edc0003bc8c7d4a58be20000ef231f4eb800282ae46200003bc8c7d1a4c0003bc8c7d008400a30b02c40000ef231f426a0028c2c219000a0ab8f1226b800a30b051f32552f047a8f7400291db461d18141d0f6632189b600291db461d18141d0f6632189b60a98ef2310800a0ab800037cc00a3218c2c147d2f03bd19132f8896c3ac8c3c47711823d98ea23218c2c013cc963d98df93218c2c0a9a20a3ed8bd825882ff038c0d33bd106b00282ae47889bd00291db46051683a9ce9831f0c403088fa8366c0093c0c00a32189c600289c5310919016504a02b4521a4855210482d8872b30ac700152e44054d451fec52b096920614600054b91014351079213081f24a1d0d43edcb341ce05850660c3c024d1823d98f0c32589bc26d863317643bd0af80ed0efcf663c30c8626d852503b42a63bc8962381035a2570902 (by decide +kernel)⟩
def s333_38 : St := ((0x20c38810e00830418c30e00430608638400c10200e18200000e3801061c00861001850ce3060801c304,
    0x20408810c00810008c30c00438608638400e10200e18200810e3801061cc3861001850ce3060801c304,
    0x20c38810e00830418c10e00438608608400e10200208200810e3801061cc3861001850ce3040001c304),
    0x8000000000000000000000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x333_38 : PLift (ExclK d333 s333_38) := ⟨runQ_sound d333_right p333_right q333 t333 exk0 640
  0x1407e0094f6a3ad80f1001436c0bd008d01f89ae001407e0094f6a03c5278001527b3da8f15177c0050db02f4023407e001436c0bbc08d01f8f6c3edc0050db02f4023407e1ec1d23475d17d45b4f073ab4e9818b85d417103b8097c20507d40e8023807e19611d745f516d3c1cead3a602f5097c20507d407f00145c40d380e4008469618f036c00008f80f0d576475d17d45b4c37255c63d18b43c70db425f08141f503dc5df00003c10ec83670d242fe0bbcfa832340000f043b20d9c3490bf82ef310800500912f0027d1d745f516d3eecead336cc912f74acf270447b097c20507d409f475d17d45b4fbb3ab4cdb3244bdd2b3c9c111ec25f08141f51424f5c3aa0bd80d282f009680d401e8658475d17d45b4c912f749c10bd425f081407f19611d745f516d3c1cead0bd425f081407f19611d745f4bdd27042f5097c20501fc5093d70ea82f6034a0bc025a035007a027cfb735045093d70ea82f6034a0bc025a035007a45a8c8d2b2c477112c791131834f0bd407f07c85093d70ea82f6034a0bc025a035007a1d5800037cd07a0014a6534c87c037d0bd80d28b3417040212540fb63d70f023500cd63230c7c30c8476096820006589503ed8f5c3c08d403358c8c31f0c3211d825a0801d1e3ed8f5c3aa0d9a3500cd630c8bd818a447608001e4475d17d3c1cead097c205027d28b49ed1d73eecf07336cc372b3c47b097c20503a01e4475d17d2f749c1097c205027cfb63d70c322f609bc11d81e4096c1e43d70c322f609bc09690d42b2cea9323408a0c001e43d70ea830c8bd826f09b10bfc25a022401f45a809f3ed8ea830c8bd82b28a6526f09b111d82ff09680f34ee4f5c3c08ea837d0d9a3230c7c30c8bd80bfc0e3022401f0b101e43d70ea830c8bd826f09b10bfc25a022401f066031f30dcbdd2704796131830403a008e01f81f20790f5c3aa0c322f609bc26c42ff0968089007c7560000df341e80052994d324b38df430c89bc26c4089007cb3417403b41d70df430c8b2426f09b1173c2ff0bbc08e01f86931e9d1d745f516d3244bdd2704304097c20507d408e18e44413d70ea83668cd630c8bd82b28a6526f09b118a45cf0ecc25a065836900002ef0080f6c001407e0094f12001407e0094c242540fb63d70f023500cd63230c7c30c8c2211d825a08001960f0c09f475d17d45b4fbb3c1cead336cacf11ec25f08141f555c4f5c3aa0c322f609bc26c436809681967dd8f5c3aa0c8c31f0c322f606380f0999a3ed8f5c3668bd818e03681e4d28b49ed1d72b3c3c710151d745f516d3244bdd270463d0f1c4053d706380f0836808bc4053d706380f083681014c912f7463d0f1c7931014c8c31f0bd818e03c24a591d345e49bd41acacb1014f5c18e03c20da10d43aa425b11dc4053d70ea82f606380f0836809687560000df341e80052994d321e88df42f603682cd06933da80f33c54c27177c0000f043b20d9c3490bf82ef36a80000f043b20d9c3490bf82ef3a680050db02ef023407e1ec00050db02f4023407e4bc00000f043b20d9c3490bf82ef3ea0963 (by decide +kernel)⟩
def s333_39 : St := ((0x20c38810e00830418c30e00438608638400e10200e18200000e3801061c00861001870ce3060801c304,
    0x20408810e00810008c30e00438608638400e10200e18200810e3801061cc3861001870ce3060801c304,
    0x20c38810e00830418c10e00438608608400e10200208200810e3801061cc3861001870ce3060801c304),
    0x8000000000000000000000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x333_39 : PLift (ExclK d333 s333_39) := ⟨runQ_sound d333_right p333_right q333 t333 (exk1 x333_S5 (exk1 x333_38.down exk0)) 492
  0x259956640455009c00a1e6874045a8bd913442a637e506f4b9528b49ed0153ab4d9f11ec25f08141f504201e40c1008a4054fbb3ab447b097c20504212c94b10d334afc0bd12e49c1002879a1d009cc45e4f0313443b40a9830403a008a4b9528b4054fbb367cd4511ec25f081400037cc00037cc005081049b3edcf5d26f400037cc8fa0000df31a4c00037cc0210000df30000df32c48ea02f7479618b82050094ea02f7479618b820500952e1366c7a90ae40a900152e402282a626f43b40000df30000df31ca89bd0ed07bb0000df30000df31ca89bd0ed00f33d7430000152e44a583c908288fa096c72f3ed8f5c2f604760ecc2ff022409f3ed896211d80e30224005081049b3edcf5d26f52ba3ed8f5c11d82ff038c08923e8b1c26f05cf022469317809bc0ecc0212b30f5c30c8bd826f0962038cb173d70629173c0e317809bd0ed18aa2b300e31cbc09f3ed896218a45cf11d81e402289bd0ed07bb126cfb62f609bc25884761cbcb12281049b3ed896211d900d126cfb6258847616cc49b3eec74b1d5cd0608940c7126cfb611d820017a92874b8501135044c21e484b413452b01ce11d345e462a1740f03366c2b902a42a626f43b403ccf5d1141f710f109b412300091d1c79113082b547491783d70f0218a45cf0ecc0f327049634b95015367cd452f7447b081529630cc3000f2420a23e825b37e506b3aa4c8d888d17841bcead367cd4511ec25f0815278042198b03a008a4054fbb3ab4d45324447b097c205177df6c4b950153eecd45324447b08140d504fcdf941bd2e5405447b0814cd80434fbb3ab4cdb2f74902097c19866190153eecd9f351425f081475645adf677d885d40ee062a06612e54a2d27b4054fbb3ab4d9f3514c912f749021e581f24aad28645e0fb63aa0bd80bfc0e3034cf6c027cfbb336c96711ec25f08141f53c48acb2ca5f5d32450153eecf6a3ab4d9f336c9bc26c447b097c20507d4b3455b128b49ed17d45b4d45299447b0c1020507d402430919813d70d9a3500cd63230c7c2f602ff0800196038c0d3022401f3a680052994d3236b40054b9107a842cd9f2b3d28b49ed1d74054d45299447b097c20507d408e25507b30790f5c3aa0bd80bfc25a06580e3034c089007c000308895323e8fa865f0d9a3500cd63230c7c096820006580e3034c089007cc424bcc35a363cb19 (by decide +kernel)⟩
def s333_40 : St := ((0x20438810e00830410c30e00438608618400e10200e1000081063801061c41021001850c60020801c304,
    0x438810e00000410c30e00008608618400e10200e10200810e3801061c43061001850cc3060801c304,
    0x20430810200830410400200438608618400e10200e10200810e3801061c43061001850ce3060801c304),
    0x200000000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x333_40 : PLift (ExclK d333 s333_40) := ⟨runQ_sound d333_right p333_right q333 t333 exk0 594
  0x2310d403358c8c31f0c323088bd82c90b1425882ff0ad02a4038c08900287403940d403358c8c31f0c323088bd82c90b1425885de0f083b20da02fe0ad02a403cc6390bbc0d32310d403358c8c31f0c323088bd82c90b1425882ff0ad02a4038c08900287403940d403358c8c31f0c323088bd82c90b1425885de0f083b20da02fe0ad02a403cc6390bbc0d306600000658e9a000019636a8000065834b22fcda43258b2e271880416382ae1f14d4a3258b2e27183cc0af82393244c3718f462d0f1c2393244c3718f462d0f1c2393244c3718f462d0f1d2ec3aa506b4b840952ca4acf1ffc63d18b436d0a982393244c3718f462d0f1d27808e4c9130dc63d18b43c72cd02393244c3718f462d0f1c86408e4c8c31f0c3218e03c21d582393244c3718f462d0f1c9cc177c0f37decc9130dcb292b3c7ff16240e8023840a3244bdd27047ff162452f0ae408e06f0f073ab47ff162452f0ae408e21d0c9630f00ed024c16c3244acf14bc1bc3c1c7ff162452f0ae408e34f4c8d2f88ea935049bd17403001104c372f749c11ffc62e175058914bc3040ae40f31028c912f749c11ffc58914bc3040ae408e4a5840a3244bdd27047ff162452f0c102b9023923c2dc4acf1ffc5d4162430403a008e2c5840a3244bdd27047ff162452f0c102b9023916a1794b292b3c7ff162430403a008e170416c3528c962b509c614d02f101c8b292b3c7ff17505c40c102f90a9840a3244bdd27047ff162452f0c102f90ae408e49e040a3244bdd26f09b11ffc58914bc3040be42b90238b3434f4c912f74b292b3c9c117505c414bc2b902388641028c8c31f0bd826f09b11fe858414a82ff0bbc2b40a900891d5896c21d0c9130dc5d417103040be40e802389cc05b0d453244acf270496714bc3690ed19a93514c372b3c9c1259c62e17505c414bc0d56690d452f74acf259c5d4171052f01ec000065809201f8e9a00143030bbc08d01f8c2400143030bbc08d01f8f120000196023407e36a816c3514c912b3c9c1259c52f0d2c7a100283bc0d240ec037408341e80000658000065808d1e8407e363000a0ef034903b00dd020cd3222fcda43258b2e27188041ea874016382ae88a0c912f74b292b3c9c1259c7ff1ea874016382ae02107c53528c962cb89c60be82be1f14d4a3258b2e27182fa0af92e73c1cead0d3c1e932347a11d1c1e93244c371ea87400be80844a581e93244c371ea87400be808448f12e22b3c7ff1e687401624b1607a4c9130dc7aa1d002fa021127807a4c9130dc7aa1d002fa021116a0f38b292b3c7ff1e687400d500840a981e93244c371e944c50bd407f21901e93230c7c30c87a00bc007a1d580051314f1207a4c9130dc7aa1d002fa02109cc07a4c912f749bc26c49621ea87400d50b34000019636300051314c2417040d54208d3a008400a0ef034903b00dd020cf6c (by decide +kernel)⟩
def s333_41 : St := ((0x20438810e00830410c30e00438608618400e10200e1020081063801061c41021001870c60020801c304,
    0x438810e00000410c30e00008608618400e10200e10200810e3801061c43061001870ce3060801c304,
    0x20438810200830410400200438608618400e10200e10200810e3801061c43061001870ce3060801c304),
    0x200000000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x333_41 : PLift (ExclK d333 s333_41) := ⟨runQ_sound d333_right p333_right q333 t333 (exk1 x333_40.down exk0) 170
  0x24d3814d0f663c30c9630f09b620107aa1d004a523103bd024c0e43d98f0c3528c9630f09b616382be12948c40ef40930390f663c30d4a3258c3c26d858e0af96b13c30df930f07ff162599f3eecdf935147ff162416c3514c9114bc16c3514c9114bc16c3514c9114bd2dd088016c3528c9614d12d845e4d9b0ed030005b0d4a325853400852562ca47ff16243040ae402931f8be23aa52e12b2c9bd1e8474705b052f3514c912b3c9c11e687400a992d33244acf27047ff1e6875016382be33608bf367cc912ca49c11ffc7aa1d0058e0ab8a6205b0d453244acf270452f219096c34e05343d98f0c3258c3c20107aa1d009cc05b0d453244acf271852f132875600144c536a906b00291813c48005299479a1d00d3200144c53630ea200289b63090f740d68902 (by decide +kernel)⟩
def s333_42 : St := ((0x20438810e00830410430c00410608610400e10200e10200810238010208400210008108e3040801c304,
    0x20438810e00810010430c00400208618400e10200e1020081063801021c43041000810ce3040800c200,
    0x20438810e00830410400c00410408208400e10200e1020081063800021c43061000800ce30408018304),
    0x8000200000000000000000000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x333_42 : PLift (ExclK d333 s333_42) := ⟨runQ_sound d333_right p333_right q333 t333 exk0 562
  0x28740002874000287400028740002874000287402c841533d70b24258862916102b4096820001e815330c8bd82c909620ad025a080007a0d2c02103545e01104f5c30c8bd82c9096218a45840ad025a08003000ed0ea945e400a1d01296002874048f000a1d00cd841ac00a1d00c7e00287402c58acb26f400a1d008fa002874049e000a1d0116a00287400a9800a1d0019800287402cd000a1d009cc0150d9a30c8bd82c909620bfc2b4096820000147950014795001479500147950000c7c00147950150d9f30dc3040ae40e80150c37259c5890c100e81e48ea937d4bd9096c20100147953360acb0150c322f609bc25882ff0801d2d37d0b242b289bc25882b408000e30150b242b289bc25882ff0ad0200038c0542b289bc25882ff0ad02000150aca26f09620bfc2b40800b3f1cdc476038cb3f1cdc476038c0a41cdc200038c0a41cdc200038c0a41cdc200038c5ea4045179474d2874b840a416102b408000e302905840ad0200038c0a416102b408000e3351c0540bfc2b408000e301502ff08000e317a901145e4fb7474d2874b847fb02904760ad0200038c0a411d82b408000e302902b408000e302902b408000e30290200038c5ea4045179474d2874b840a411d82b408000e302904760ad0200038c0a40ad0200038d9cc351c0a40ad0200038c0a408000e317a901145e4fb718a91d34a1d2e11fec74741acea937d4bd90150bd82c902ff0ad0200038ca62671cb2425884760ad00e3336025b0c7cd9a3500cd630c8bd826f09620bfc0e309a8c8d0ed00543668c322f60b2425882ff0ad025a080034b0150d9a30c8bd82c909620bfc2b409682004a580543230c322f609bc26b09620bfc20048f0d423500cd63230c7c25883b30d242b40800b1674a0d403358c8c31f0b242c506290ecc3490bfc2b408008fa0150d9a30c8bd82c90b1425888f80bfc2b4096820049e00543668c322f60b242c5096223e02ff0ad025a080116a0150d9a3500cd63230c7c30c8bd818a43b30d242ff09682000a9802c3668d403358c8c31f0c322f60b242c5096223e06290ecc3490bfc2b40a9025a06600543668c8c31f0c322f6096223e06290ecc3490bfc2b40a9025a08001962cd09be3668c8c31f0c322f60b242c502ff0ad02a409689cc02295803d70ea83668c322f60b242c5096223e05840bfc2b40a9025a080019603cc0543668c322f60b242c5096223e02ff0ad02a409682000658089007c6930150c322f60b242c50aca29949bc26c496223e02ff0ad025a0800196038c0d8023807e219005430c8bd82c90b142b28a6a26f09b625888f80bfc2b40a9025a08000e30374089020c0291d5800a1d0107a00147953c4800a1d00d32 (by decide +kernel)⟩
def s333_43 : St := ((0x20438810e00830410430c00410608618400e10200e10200810238010610400210018500e3040801c300,
    0x20438810e00810010430c00400208618400e10200e1020081063801061c43061001850ce30408010000,
    0x20438810e00830410400c00410608208400e10200e1020081063801041843061001040ce30408018304),
    0x10000200000000000000000000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x333_43 : PLift (ExclK d333 s333_43) := ⟨runQ_sound d333_right p333_right q333 t333 exk0 401
  0x2073d70ea83668cd63230c7c30c8bd82c90b1425888f816102b40a9025a080019655ecdf43668cd630c8b242c5096223e03b30ad02a4096820006580e30228c2700287400028740001479545c00051e540051e54f1d3d98c3c2f88b2e25b064216382be3c74f6630f0be22cb896c190858e0af8738096c201002874031f800a1d00cd841acea92b2c9bd002874048f000a1d00b16002874023e800a1d01278002874045a800a1d002a60028740066000a1d00b34002874027301123230c7c2f606380f0836808001123230c7c2f606380f0836808001123230c7c2f606380f0836808001123230c7c2c9096218e036808001123230b2425886380da02000c906380f083680ad032418e03c20da02b40c904760f082b40800b3a474d2874b852f10c906380f083680ad032418e03c20da02b4010032411d83c20ad02002ce91d3366d2874b84fb71d1d9c21fecd4166f4c8c2c9096211d83c20da02b433603243500cd618e03c20da02b426b83243500cd618e03c20da02b431f906b37d41123230c7c2f606380f0836808011880448d9a3230c7c30c8b2425883680ad02003ae025b1898d9a3500cd63230c7c2f606380f0836809a8b3530c8bd82c90aca29806380f082b409682004a581123230bd818e03c20da020048f01123230c7c2f606380f083680800b160448d403358c8c31f0b242c506380da02b408008fa0448c8c31f0bd818e03c20da020049e01123230c7c2f606380f08368080116a1614b353500cd62f60b242c5096223e06380f082b40a901980448c8c31f0bd818e03c20da02000658b340448c8c31f0bd818e03c20da020006589cc03ccb352c90b142b28a6526f09b125888f80f083680ad025a080019603c80e202348642cd4b242c50aca29a89bc26d896223e03c20da02b40a9025a08000f203880921d5800a1d0107a00147953c4800a1d00d320014795309069301e400002200790354349 (by decide +kernel)⟩
def s333_44 : St := ((0x20438810e00830410430c00410608618400e10200e1020081023801021c400210008208e3040801c204,
    0x20438810e00810010430c00400208618400e10200e1020081063801021c430610008208e3040801c204,
    0x20438810e00830410400c00410608208400e10200e1020081063801021c430610008208e3040801c204),
    0x200000200000000000000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x333_44 : PLift (ExclK d333 s333_44) := ⟨runQ_sound d333_right p333_right q333 t333 exk0 665
  0x51e540051e540051e5400a1d0000a26d800a26d87380c0000a26d800a26d873800289b600289b61ce04be3eecdf9367cd452ca447b0ae420512f8fbb37e4d9f3514b2911ec2b908147920c011792f6506b00147954d280051e55296096c0051e5426a001479546200051e54eb800147952c580051e552780014795177c0051e540d5001479533600051e542a60014795066005430c8c222f60b242c502ff0ad02a409682000658089007d23c00147953c48acb00147952cd000a1d009cc001479541e80051e54d32002874000287400028740002874049300052994005299479230cd1d245e020730f0be225b058e0af820a081cc3c2f8896c16382be08287384b84f5d3aa400a1d011882cc02b92c5825b00287400b1000a1d0134a0028740435000a1d008fa002874045a800a1d006930028740008400a1d002a6002874006603d32f602ff0800196038c0d3022401f4a5800a1d0107a00147952cd09bd00287403c480051e540051e540051e5400a1d0000a460400a46047380c0000a460400a4604738002918100291811ce042837e458910a0df916247920c00f5d26f506b00147954d280051e55296096c0051e5426a00147952c580051e552780014795177c0051e540d500147950a980051e541980f4c9bc0bfc25a0800196038c0d3022401f23e800a1d0116a2b2c0051e5507a0028740002874000147950470f0c30f0be22cccb2d0af820a0470f0c30f0be22cccb2d0af820a1ce0300081cf662f8858e0af820a081cf662f8858e0af820a1ce04be2f8848012f8be212007383edcacb002874048f000a1d008fa096c00a1d002c4002874045a800a1d006930028740008400a1d002a600287400660d4225888f80ecc2b40a902000658089007cb16001479549e09bd2838f5c37d0c3216103b30bfc0e30f4cbd80bfc0e3022400a1d0000a1d003d316102ff0ad00e302242072f884800c242072f884800c247383edcf5d0ed025b08043d32f602ff08000e30224b160f4cbd818a43b308000e302245df2c98bd818a45cf0bfc20002240d50028740008400a1d002a60028740066000a1d008fa001479500147950f4cbd80bfc0e302259b80f4c2ff038c0051e54b2b081cbdd16243040ae42072f745890c102b91e491d34b84f5d40443b4096c20125883d30ecc2ff0968200038c08923e80051e545df001479503543d32f60629173c3b308000e3034c02100147950a980051e5419800147952c58ea53eecdf9367cb2911ecea53eecdf9367cb2911ec79208943d30bfc25a038d9b3081c264081c2641ce0f660ad4bd94044df92ca43d33d70c322c90b140bfc0e30f4cc32038c00a1d004283d74df5096c00a1d01f802c984be3ed8b2418a45cf03cc4800c24b263b70629173c0f312003091ce0df50ad59ae09acc3c25b026b30f096c1ce02c43d74bd91614201086c0183eec25f0060fbb097c7923c0cbe225b019814ed17849e05364b8116a2c706932a043d325888f8096820006580e31a4c5df2c840d54ad43152f6096223e0629173c25a080019603540212b2c9bd41acea93504c8d34ccd9f4054fbb3514b292b3c47b0ae425f0814864620820a30f096c0990f663c30c96271858e0af8756 (by decide +kernel)⟩
def s333_45 : St := ((0x20438810e00830410430c00410608618400e10200e1020081023801061c40021001870ce3040801c304,
    0x20438810e00810010430c00400208618400e10200e1020081063801061c43061001870ce3040801c304,
    0x20438810e00830410400c00410608208400e10200e1020081063801061c43061001870ce3040801c304),
    0x200000000000000000000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x333_45 : PLift (ExclK d333 s333_45) := ⟨runQ_sound d333_right p333_right q333 t333 (exk1 x333_44.down (exk1 x333_43.down (exk1 x333_42.down exk0))) 398
  0x81cf5c3aa0d9a3358c8c31f0c322f60b242c5096223e05840ad02a4096820006582893668d403358c322c90b1425888f80bc02b40a9025a08001960a24d403358bd82c909620bc02b401e81172f6034a0bc020001e81172f6034a0bc020001e81172f6034a0bc020001e81172b289bc258834a08002890d282f00ad007a2d102890d282f00ad007a0a102890d282f00ad007a01002890d282f00ad007a4becc6b0d282f031ac2f001e92f63d7501130cd1d3366d28745e52e11fe8b031e4874741acdf5045caca26f09620d2820046201172b289bc258834a0800eb8096dd322f60aca258834a0bc007a09a8d413edcc8d7e28d403358b2425885840d282f00800c7e1f28c322f60b242b28a600bc02b4096820001e9296045cc8c2f6034a0bc020001e923c045cc8c31f0bd80d282f0080007a2c581173500cd63230c7c2c90b140d282b4080007a23e81173230c7c2f6034a0bc020001e9278045cc8c31f0bd80d282f0080007a45a81173230c7c2f6034a0bc020001e82a617002893500cd62f60b242c5096223e02f00ad02a401e862a0a24d403358bd82c90b1425888f80bc02b40a9007a06601173230c7c2f6034a0bc0200065807a2cd01173230c7c2f6034a0bc0200065807a27307ca2c90b142b28a6526f09b125888f80d282f00ad025a080019621907ca2c90b142b28a6a26f09b625888f80d282f00ad02a409682001d5800a1d0107a00147953c4800a1d00d32035402100245d00150d9a3358c322f60b242c5096223e02ff0ad02a409682000658089007c0543668cd630c8bd82c90b1425888f80bfc2b40a9025a0800196022401f0ed063900147950bbc0051e540d53091f853668d403358c8c31f0c323088bd82c90b1425888f818a45cf0ecc2b40a9025a08001960da42073d70ea83668cd63230c7c30c8c222f60b242c5096223e05840ad02a4096820006583c300245df002435a (by decide +kernel)⟩
def s333_46 : St := ((0x430010e00810410410c00410408610400610200e1000001061801021c410400008208c1000801c204,
    0x20410010e00010410410400010408610400210200e1000081061801021c410410008208c3040801c204,
    0x20430000200810410410c0041040861040061020061000081061801021c41041000820843040801c204),
    0x400000000000000000000000000000000000000000000000000000000000000000200000008000000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x333_46 : PLift (ExclK d333 s333_46) := ⟨runQ_sound d333_right p333_right q333 t333 exk0 599
  0x51e540051e5400a26d800a26d87380060fbb3ab44d50060fbb3ab44d51e4917937d4d41001479529880051e552962f880051e54eb8001479546200051e545df001479503540051e542c40014795435000a1d009cc00147950014795002918100291811ce0eaf3eecf612ca458914bc4d50ae425f3abcfbb3d84b29162452f13542b9097c79225b09bd37d4d41001479529880051e552960014795177c0051e540d500147950b1000a1d0116a0014795435000a1d00005299400529947920014a650014a651e480052994005299479213203b40c00df500287401a4c00a1d0002145e400a1d002c4846852a13403b30bfc25a4a5800a1d009cc002874043500183eec4d50060fbb135479200147950060fb7234c52a13400e302240bd2338f6116244d50ae48ce3d8458913542b91e491790ed00183edc300096c0051e540051e540051e540183edc25b0c000d5356cf022c90b1426f052a13402b40969fa33668c3218a45cf14a84d0356cb242c509bc18a45cf13402b4038c0183edc25b0ed00211564c3218a45cf14a84d00ecc2ff09685593c0852a13400e3034c55930c852a1340a090ed0300022800a1d002c4234c4d00bfc25a038c0d30224b1600287401a4c00a1d000212b289cc3504be23aa4c8d1aa10153ab4d9f1d2c52f0060fbb3ab44d57e50ad4271875013683bd0c242be09922fa2b5075014d04da0ef43090af826426b827f1d405340af826409fc75014d02be09909ae09fc75014d02be099027f1d405340af826426b87cf0ed030045e4df535046a84054ead367c74b14bca623558df93514a651d2c4d50ae52962f885ef3eeccdb2ca4acf1d2c52f0ae425f3ae05ef3eeccdb2b3c25f4621a0d3514bdd2ca4acf14bc2b9177c0183eecead3514bdd29944d503540183eecead3514bdd29944d50b100183eecead3514bdd29944d5435096c0600be23ac91823c30c3c1d404da2731a08367cb292b3c52f13542b9097c3dd41bcf61162452f0010df53505a038ea45d40ee062a37e4d9f2ca474b14bc4d50ae425f2988d5637e4d45299474b13542b94a583d867f99ef1564f2225b09bd18a83b403a008a37e4d452ca4acf1d2c52f13542b9097c5df7e78f6137e4d452ca4acf162452f13542b903559ef7e645d40ee062a3d84df93514b292b3c7ff14bc4d50b1004a25b0c3c2718750136916a845528b3d84d452ca4acf1d2c58914bc4d50ae425f435000529959ea3d847ff1d2c52f4c28d9f135425f29883003c88b29270474b13543b83c88b29270474b13543b829888ce3d8474b162452f13542b9097df942b3c9c11d2c4d50ae425f67949c613689b903cdf8f02292870ed130a298830037d404a30f09c61d404da45a804a30f09c61d404da1a4c04a30f09c61d404da008404a30f09c61d404da0b1096c0600f0c30f075013689cc0600f0c30f075013690d40010d412f88ea932347a1 (by decide +kernel)⟩
def s333_47 : St := ((0x20438810e00810410410c00410408610400e10200e1000081061801021c410400008208c1000801c204,
    0x20430810e00010410410c00010408610400210200e1020081063801021c410410008208c3040801c204,
    0x20430000200810410410c00410408610400e10200e1000081063801021c410410008208e3040801c204),
    0x200000008000000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x333_47 : PLift (ExclK d333 s333_47) := ⟨runQ_sound d333_right p333_right q333 t333 (exk1 x333_46.down exk0) 613
  0x183eecead3514bdd29944d50f60eaa03a008a4054fbb3514b292b3c52f0c102b90600f0c30f07aa1d404da3580f0c30f053413682643580f0c30f05340991a124054b292b3c4d50ae425f0060fb71e847470600f0c30f07aa1d404da1a4c0183eec4d5177c1712b287aa1d4053409909cc0060fbb1354b160060fbb13540d53504be23aa4c8d012896c3258c3c27187aa1d404da0085fa830f0bdd2ca4acf1ffc74b1d005890c100290b10ef030f0bdd2ca4acf1e9474b1cec4d50c102b9097c0292190009130d0743c30c9630f09b620107aa1d0053413682be1974aca26f052a13403b30ad00e3034c089001479500147951974acf270452f13543b80ae40e829005d4171052f13542b9097c7920c0008a0060be23aa4fb71974acf270452f13543b80ae40e8023893c2b3c9c118b85d4171052f13543040ae425f1974acf270452f13543b80ae40e824f0acf270462e13542b9097c65d2b3c9c114bc4d50ae40e824f0ad427184da0af82644c1453413682be099117918a83b40c0008a3ede2f52b289bc13403b30bfc2b4096a2f52b289bc13403b30bfc2b409699e018a808a1d2c0183edcbe23aa47a174f10743c30c3c2b5053413682be09909ae130d0743c30c3c2b509c620107aa1d0053413682c4676cf0c30f0ad427188041ea874014d02be4350d41130d0743c30c9630f09b620107aa1d0053413682be1a4c4c341d0f0c3258c3c26d88041ea874014d04da0af802105c4d4a3258aca29a88041e6875014d04da0af89cc163923c0060fbb3ab4d452f744d50470d4532449bc26c44d50ae411c3514c9126f09b113542b91aa10153ab4d9f2f7474b14bc11c32449bc26c44d50ae464e3ab4df92f7474b13542b904704d50ae421b130c11c13682be67585d01c300e4474cf032f88ea926f0c8d0470c9126f09b113542b9035506b35047a11fec25b2588b340060fbb3ab4d452f74a6513546a84054ead367cbdd1d2c52f0060fbb3ab4d452f744d53530fbb351474b13542b90060fbb35144d5088223230f09c113542b90060fbb135530037d4d41366c96c05c4d4a14d02be09909cc0c00be23aa4f663234acb3594f663c30c9630f09b613682be00847a188b4d9f3244c3c2f74acf27187a51d2c73b135430400a42c43bc0c3c2f74b292b3c7a51d2c73b13543040ae425f00a50d421912e10060fbb3ab4d452f74a6513543d83aa830403a008a4054fbb3514b292b3c52f0ae425f3544fbb37e4d4529944d50ae42ed4054df9367c74b14bc2b90010d410bb501537e4d9f1d2c52f0ae4a621e84d513eecdf93514a6513542b91e4a1104054fbb336cb292b3c52f13542b94351d3741bd0153eeccdb2ca4acf1ffc7a51e5458914bc4d50b1011c35149bc13542b9097cb343530fbb3d98d45299474b1cec4d50ae425f2191c6f41bd015367cd452b3c52f13542b9097cb1645e0ea932340183eecead3514bdd29944d5177c0183eecead3514bdd29944d50355278 (by decide +kernel)⟩
def s333_48 : St := ((0x20438810e00810410410c00410408610400e10200e1000081061800020c410400000104e10008004104,
    0x20438810e00010410410c00010408610400210200e1020081063800000441041000010cc30408004304,
    0x20430000200810410410c00410408610400e10200e10200810638000004410410008104e3040800c104),
    0x8004004)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x333_48 : PLift (ExclK d333 s333_48) := ⟨runQ_sound d333_right p333_right q333 t333 exk0 685
  0x42330dcbdd2ca4acf1e947951d2c74013542b9097c07f0060fbb3ab4d452f74a6513544e12f88eb24608c3c2cb89c6201079a1d4058e14d04da0210284001099b30dcb2927047ff1d2c740162452f135407f0b11d4b14bc4d5097d296108cc372ca49c11e947951d2c74014bc2b9097c07f4350be28c38f072ca49c11e947951d2c74014bc2b9097c07f3ae11793504c8d108cc372f74b292b3c7a51e5474b1d004d50ae425f01fd23c4b8411c3514c9126f09b113542b9097cb34108cc372f74b292b3c7a51e5474b1d004d50ae425f01fd16a108cc372f74b242b28a651e947951d2c74013542b9097c07f27323e530dcbdd2b3c9c1259c7a51e5474b1d0052f13542b9097cb16108cc372f74b292b3c7a51d2c73b13542b9097c07f219042330dcbdd2ca4acf1e947951d2c74013542b9097c07f49e22373244bdd2ca4acf27049671ffc7a51e544d501fc2a60268c372f7474b0d3c0cc27187500be808403309c11d2c2f501fcb532f88ea93504c8d03309c61d402fa02100cc27187500be80844c7886d4c640cc270474b0bd407f4c506302b3c74b0bd407f68849bd096cea91e84df91fed06b3d9958a30c8aca1d184d00d282f0096807a31f8d4147702b50268c322f607460d2929603309bc26b07460bc007a48f00cc26f09b11ff87460bc007a2c5809a30c8bd81d1834a45a80183ed8ea83500cd62f604d01ce0b623d70ea82f604d01e480cc26f09b61d182f001e82c40268c322f607460d292780434fb63aa0bd82c9052a0bc02b4096807a1f7928645e0ea82f60b240bc02b401e8b53068cf0c2b505342d7506b1ce0be22108f0226f052a0d282f0096807a3ae0fb73235a1c30c852a0d282b40968c7e00c4d403358bd82c904d00bc007a0b11d4645e0ea82f60aca298052a0bc007a4a5810d3ed8ea82f60b2414a82f00ad025a01e923c8c24d403358bd814a84d00d282f00ad025a01e8b160434fb63aa0bd82c90b1414a82f00ad025a01e916a0434fb63aa0bd82c90b1414a82f00ad025a01e92780268c372f7474b0d3c09a30dcbdd1d2c34f0268c372f7474b0d3d58a30dc74b135434f0bd425f01fe3041d2c4d50d3c2f50ae425f01fd16a0a391793504acb2d60acf13542b9097cb160268c322f607460d2923c4b840cc27187500be808403309c61d402fa02100cc270474b0bd407f561434f0ae425f01fca622d4cbe23aa4f5d2c940cc27187500be808449e00cc270474b0bd407f3d3c74b13542f50ae425f01fcf4f1d2c4d50bd42b9097c07f2d4cbe23aa4fb72c942842d4cbe203309bc1d182f001e930f3d74eb845e52e13504c8d1e8458525b009a30c8bd81d1834a0060fb63aa0d403358bd8134009a2f88eb24608c3c1d403540268c372f7474b0d3c09a30dcbdd1d2c34f0268bdd1d2c4d50d3c2b9097c2842d4cbe27504f021d184d00d282b43ae117932352e1474cd411e845850268c322f607460d282a62d60aca299452a0d282f00ad02a401e8b16273009a30c8bd81d1834a685cd403358c3226f09b114a84d00d282b4096a11f3500cd630c89bc26c44d00bc025a01e809a30dcbdd1d2c34f0268bdd1d2c34f0bd42b9097c07f04702b9097c11c0ae425f2d4cbe23aa528735049bc32347a11fec5850268c322f607460d292780268c322f607460d288642cd05c1 (by decide +kernel)⟩
def s333_49 : St := ((0x20438810e00810410410c00410408610400610200610000810618000618410400008008c10008008200,
    0x20430010e00010410410c00010408610400210200e10200010638000208410410008408c30408018200,
    0x20410000200810410410c00410408610400e10200e10000810618010208410410018008e30408008200),
    0x10000000000000000000000008000000008000200)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x333_49 : PLift (ExclK d333 s333_49) := ⟨runQ_sound d333_right p333_right q333 t333 exk0 644
  0x60fb63aa0d403358bd813401ad3514c372b3c74b14bc6622ca4acf270474b13542b9097c0e81988b292b3c9c11d2c4d50ae425f03a1fc62c90aca29949bc1fe874616100e30128c37270474b13546622ca49c11d2c4d50ae40e867d0b241d1852a0ad00e30060fb73504acb096cb302b28a6526f074613402b40968b164b84be23aa4c8d1e8402c3ed8ea83230c7c30c8bd82c90b140ad00e300b0c372f7474b14bc4d5097c6622ca4acf270474b13542b9097c0e80ca4b292b3c74b14bc4d50ae425f03a1fc62c90aca29949bc1fe874616100e300b0c371d2c52f13543292ca474b14bc4d50ae40e823880bd0ca4b241d1852a0ad00e30060fb745e44d13504acb096da442b28a651d1852a13402b40968b164b84be23aa4c8d1e840051e540051e540051e540051e540051e5458141acd412b2c9bd4b840041f7928645e0b240ad0cd81334d9a3500cd630c8b2414a84d00ad00e326b84cd3668d403358c32161052a13402b4038cc7e3aa402c3c08ea83500cd63230c7c30c8bd82c904d0038c2c475551783aa0bd82b28a6014a929600b0fb63aa0c8c31f0c322f60b240ad00e345a802c3500cd63230c7c30c8bd813402b42c5802c30dcbdd1d2c52f135425f00b0d4530dcacf1d2c52f00b0c371d2c52f135402c30dc74b14bc4d5238802c30dc74b14bc5ef3edc4d13504acb096cbe206b4d4530dcacf1d2c52f3ae040f2b3c74b162452f13542b9097c0e845a89552b3c4d50ae425f03a0b164b8401d270474b03a001d270474b03a001d270474b03a001d270474b03a00bd103c74b14bc4d503a05ef3edd1793504acb096c01d270474b03a116a4b84aa42010750163853413682be03b401d271875003b4aa41d4053409900ed68fcb250ad52e12a9074b14bc25f03a00183edc0bd00749bc038da352a9052a09680e309fcdf52c942b51d2c0183edd1794b84d412f88ea932347a117403001988b242c50aca29949bc26c47a01d184d00ad025a038c6622c90b142b28a6526f09b11e8074613402b409680e32c5cf5c3aa0bd814a82b409680e300b0c372f7474b14bc4d5097c01d270474b03a0aa41d2c52f097c0e87f052e12f88ea932347a1174030000749bc26c4746173c2ff038c2c4477001d26f09b11d185cf0bfc0e345a88647ef0aca29949bc26c47a01d1858413402b4096801d26f09b61d185cf038c01d270474b1d005d403a1a3a1988aca29949bc26c47a01d184d00ad025a4d2c40f3eecf07336ca651e9479514bc4d50ae425f3ecc8dd7edcfbb336ca651e947951354aa417bcfb62b28a6a09687383234df50ad51782f88ea918a85d00390b25161430047492781988b242c50aca29949bc26b07a01d184d00ad025a038c6622c90b142b28a6526f09ac1e8074613402b409680e300b0fb63aa0c322f60b242c509bc26b052a0ad025a038c01d271875003b401d270474b03a001d271875003b401d26f09ac1d180e388f019468d401d1d180e34d052e12c94acb26f42b541acbe23aa4d4120107a1174030000749bc26b0746173c2ff038d29600749bc26b0746173c2ff038d278163923c (by decide +kernel)⟩
def s333_50 : St := ((0x20438810e00810410410c00410408610400e10200e10000810618010610410400018400e10008018000,
    0x20438810e00010410410c00010408610400210200e10200810638010618410410010408c30408010000,
    0x20430000200810410410c00410408610400e10200e10200810638010410410410010408e30408018200),
    0x10000000000000000008000000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x333_50 : PLift (ExclK d333 s333_50) := ⟨runQ_sound d333_right p333_right q333 t333 exk0 652
  0x7f54fbb3ab4cdb2b3c7a51e5452f135436d0060fb63aa0d403358bd8134006d30dcbdd1d2c36d0128c37270474b135406d30c87460da006d30c87460da08ce1d2c58914bc4d50ae48ce1d1858414a84d00ad064e1d2c4d50ae464e1d184d00ad010d3edcacb37d506b3d7425b2f88ea932347a14b8406d30c8bd81d18368219006d30c8bd81d1836849e096c01b4c322f607460da09cc01b4c322f607460da02a603d09c61d406420f300ec6960df430c8b242c507460f082a23500cd630c8b242c507a01d1863814a84d00da02b48904fb63aa0b242c5063814a82b403c87d427047fe1d40534136837203f07d4271874b14d04da0dc80fc1f652872c947a10f0c25b8fa8d403358c322c90b141d1863814a84d00f083680ad025a03c80e23ae1a532b28a6526f09b1134036809687924b851dc03d09bc26d874618e03c245a81a33eecf07336cacf14bc1a33eecf07336cacf14bc1a33eecf07336cacf14bc1a33eecf07336cacf14bd2383eecf07336ca650ae40f76938fbb336ca65270463d03de1241d2c7a51e544d51f65287474d06b2c943c3096d2e103d09c61d406420f300ec03d09c61d406420f300ec03d09c61d2c74019083cc03b07de4a1cb250ad406d30c87460da02d44a2d17d45b49c118f452f08bc8b03ed8c8c31f052a22c0fb63230c7c14a80f41d186387f40b0803d07467f2d1d3366c63937d47a11fec9bd2b2c0f20f0c0f4270474b1d0063d0f1c0f4271875019083cc03b135f45e52870ae410d3ed8c8c31f052a3cb052a13403680ad010d3edc3c301b4c371d2c36d8c6074613403680ad0f2c14a84d00da02b403c8c7e0434fb70f0c06d30f07500dc82de03cc06d30dc36d0b780f31d2c10d3edcd4132347a12c9425b41acbe23aa4585068cfbb3c1ccdb2b3c52f03d09bc26d874618e03c203d09bc26d874618e03c24d1810d3eeccdb299463d14bc3c70db425f03dcb760b7874614a825a03c80e23360c8d37d42b516151782f88ea949e01a33eecf07336cacf14bc0f426f09ac1d186380f080f4271875019083cc03b00f426f09ac1d186380f0810d096d06b3edcbe23aa523c0254acf1ffc63d0db40f4271875019083cc03b1a4926f09b11d186380da069e06c8f5c30c825a03c83ba2b3c74b14bc4d5097c0f70b7874614a825a03c804f3d74c8d1e843690f0cdf941acbe23aa4b290a9896c01b4c322f607460da1d5f3eecf07336caca299452f0db40f701b4c3c1d4037208bcaca299474b1d0063d0f1c36d03dc22f2b28a651d186380f0836803c80e208bcaca299474618e03c20da00f2038810d3ed8c320da00f2038806d30f07500dc822f2b28d411e8425b4b851d341acbe23aa458501b4c322f607460da116a01b4c322f607460da02a64d40aca299463814a83c20da02b40a900f20388b16273006d30c8bd81d1836801b4c372f7474b1d0036d7568d4530dc9bc26c452f135436d0ae40f701b4c3c1d403720b509bc26c452a0ad010d3ed8c320da00f201b4c371d2c36d0b509bc32347a10f0d06b2f88ea94a1c25b01b4c322f607460da02a601b4c322f607460da127801b4c322f607460da08642cd0693 (by decide +kernel)⟩
def s333_51 : St := ((0x20438810e00810410410c00410408610400e10200e1000081061801061c410400018408e10008018200,
    0x20438810e00010410410c00010408610400210200e10200810638010618410410018408c30408018204,
    0x20430000200810410410c00410408610400e10200e10200810638010618410410018408e3040801c200),
    0x8000000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x333_51 : PLift (ExclK d333 s333_51) := ⟨runQ_sound d333_right p333_right q333 t333 (exk1 x333_49.down (exk1 x333_50.down exk0)) 691
  0x183ed8ea83500cd62f604d00000bd70000bd70128c8c30c89bc1d184d00128c8c30c89bc1d184d02f640002f5c9ae0000bd731f906b37d40002f5ca620000bd733601ad3500c322b2874614a81ad3500c322b2874614a800441acdf50a88d9a30c8b241d184d00ad025a29882a23668c322c9074613402b40968cd83aa44f53668c322c907fa1d185840b101ad3500c322b28a601d1852a4a5804a3230c3226f09ac1d184d048f07a10600f023aa0c322f607a01d184d02cd02a23668c322c907a01d184d00ad025a45a81803c08ea830c8bd81e807461340b160a88d9a30c8b242c507a01d184d00ad025a21902a23668c322c90b141e8074613402b4096927825b09be3668c8c31f0b242c507a01d1852a13402b409689cc0600f023aa0c322f607a01d184d00a98009177c04a3258c3c27187aa1d404da0128c9630f09c61ea875013681ad30f0ad41ea875014d00043aa41ad30f0ad41ea875014d11881348ad4271858e14d04da0af8c7e06b4c3c2b507aa1d4053426b81ad30f0ad41ea875014d10d4350404a3258c3c27187aa1d404da0b1004a3258c3c27187aa1d2c74013692964b8404a3258c3c27187aa1d404da48f004a3258c3c26f09b61ea87501368b340128c9630f09c61ea8750136916a0128c9630f09c61ea87501368b160128c9630f09c61ea8750136886425b01713528c962b28a6a201079a1d4058e14d04da0af89cc2d9d1d23d98dfe3218c3c2c789b6201079a1d405340af927800d8da43258b2e27188041ea874013682a6002404a3230c7c30c89bc26c47a01d184d000b0c322f607a01d1852a134025a1078f5c3aa0d403358bd813400e301c8acf1ffc01d270474b03a01441d4053409900ed22d4d412f88ea932347a1174030000749bc26c4746173c2ff038d16a2ca42a625b01713500cd63230c7c2b28a651e8074614a825a00b0c322f607a01d1852a134025a0060fb63aa0d403358bd8134002c2f88eb24608c3c201075016385340af840f30dc74b14bc4d5097c0e82824be23aa4aca35047a1174030000b0c322f607a01d1852a13402ff096923c00b0c322f607a01d1852a13402ff096886400b0c322f607a01d1852a13402ff096927800b0c322f607a01d1852a13402ff096916a00b0c322f607a01d1852a13402ff09682a62554aca29947a0173c4d00bfc2b40a9025a038cb16273004a3230c7c30c89bc26c47a01d184d000b0c322f607a01d1852a134025a35d0d402f6052a13402b40968d743500bd814a84d00ad025a00b0c372f7474b14bc4d5097c01d1d2c0e8086cab30074746038d0d43c0cbe23aa49bc32347a11fec5d00c0001d26f09b11d185cf0bfc0e30b1001d26f09b11d185cf0bfc0e3336001d26f09b11d185cf0bfc0e30a9801d26f09b11d185cf0bfc0e349e001d26f09b11d185cf0bfc0e321909622cd03b4022801d26f09b61d183b30bfc0e30224b4930dcbdd27047a51e5474b1d0052f13543bd097cb4930dcbdd27047a51e5474b1d0052f13543bd097c7d94a1d1d32c9401d26f09b11d183b30bfc0e3022486400749bc26c47460ecc2ff038c08945a801d26f09b11d183b30bfc0e30224b1600749bc26c47460ecc2ff038c0890a9896c0ca4b242c50aca29947a013403b30bfc2b40a9025a038c089273001d26f09b125887460ecc2ff038c08949e05c1 (by decide +kernel)⟩
def s333_52 : St := ((0x20438810e00810410410c00410408610400e10200e1000081061801061c41040001850ce1000801c300,
    0x20438810e00010410410c00010408610400210200e1020081063801061c41041001850cc30408018304,
    0x20430000200810410410c00410408610400e10200e1020081063801061841041001850ce3040801c304),
    0x8000000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x333_52 : PLift (ExclK d333 s333_52) := ⟨runQ_sound d333_right p333_right q333 t333 (exk1 x333_51.down exk0) 705
  0x90a4cc9130dc7a51e5462e17504d522c0fbb3ab4cdb3244bdd2b3c9c114bd33230c8bd81e8074614a84d009680891334d9a3500cd63230c7c30c862914a84d00a4cc9130dc62e135533230dc74b14bc4d5097c08e68c029330f0633136829330c8629134029330c8629134019e45e425b3504c8d4b84be23aa47a117403004a1d33230c8bd81e8074614a84d00bfc25a0224b344cc8c322f607a01d1852a13402ff096808921913372b28a651e8062913402ff0ad025a0224b164cc8c322f607a01d1852a13402ff096808927300cc26f09b125887460bfc08917040722c90b142b28a651fe85cf0bfc0890a9933230c8bd81e8074614a84d00bfc25a0225278035404a3258c3c27187aa1d404da35bcd403358bd82c9052a13402b409680890128c9630f09c61d404da35bcb2e14d04da0af8264024c01d30c874614a84d009680e3007475014d04da09900ed0074746134025a038c21b0074746134025a038c0183edcf033aa4c8d2b2c9bd2f881ad30c8aca1d1852a3ae001d2c90aca26f09b61fe874616100e302242c41f50bd82c909bc26d874614a84d00ad025a03cd32d2b289bc26b074616104d00ecc2b4096808948f0d410074aca29a89bc26d874616104d00ecc2b409680e3022516a1e852e18c4caca29a89bc26d87a01d184d00ecc2b409680892c5801d2c90b142b28a6a26f09b61e8074613402b409680e302248644cc8c322f60b242c50aca29a87a01d1852a13402b40968089035496c4cc8c322f60b242c50aca29a87a01d1852a13402b40968089273001d2c90b142b28a6a26f09b625887a01d184d00ad025a038c0d302252780074c322f609bc26d89621e8074614a84d009680e3034c2a60074b242c50aca29949bc26c49621e8074613402b40a9025a038c0891a4c2f117d0f073ab47a51e545d417104d517d0f073ab47a51e545d417104d52360dfe2cb89c61ea874018cc5c913682f968ad06f3c1cc372ca49c11e9479518b84d50ae425f0011fb237f87ff1e9479518b85d4171058914bc3040be42c43aa4d413234b6c1e947951d2c74018b85d4171052f13543040be425f4a5932d2b3c9c11e9479518b85d4171058914bc4d50c102f90ae425f48f12e10470d4532449bc26c44d50ae425f2cd0f2737f8c912b3c9c11e9479518b85d417104d50c102f90ae425f45a89552b3c7a51e5462e17505c414bc4d50c102f90ae425f2c58f2737f8c912c64acf27047a518b85d417104d50c102f90ae425f21901713514c912b28a651e947951d2c74014bc25f2730d6a3244bdd27049671e9479517505c4135527801b4c372f74b292b3c74b1d0052f0ae425f177c0722ca4acf1ffc5d417103040be42a635a8c8c31f0bd826f09b125887a0173c4d00bfc2ef1a4c07b0a88d9a30c8b242c507a01d184d00ad025a0060fb63aa0d403358bd813401ad3514c372b3c74b14bc04a30dc9c11d2c4d50128c3226f0746134004a30dc9c11d2c4d50128c37270474b13541ad30c874614a80183edcd412b2c25b0128c3226f0746134116a0128c3226f07461340b340128c3226f07461340b162f88ea932347a1161404a3230c7c30c89bc26c47a01d184d049e096c05c4d403358c8c31f0aca29947a01d1852a09689cc0128c8c31f0c3226f09b125887a01d184d00a9804a3230c7c30c89bc26c49621e8074613400f30128c8c31f0c3226f09b125887a01d184d0177c34b (by decide +kernel)⟩
def s333_53 : St := ((0x20438810e00810410410c00410408610400e10200e1020081061801061c41040001870ce1000801c304,
    0x20438810e00010410410c00010408610400210200e1020081063801061c41041001870ce3040801c304,
    0x20438000200810410410c00410408610400e10200e1020081063801061c41041001870ce3040801c304),
    0x8000000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x333_53 : PLift (ExclK d333 s333_53) := ⟨runQ_sound d333_right p333_right q333 t333 (exk1 x333_47.down (exk1 x333_48.down (exk1 x333_52.down exk0))) 330
  0x241802f88eb24608f0c30f07aa1d404da7eb4be23ac918237f88041e68750163853413680182f88eb24608fc0136827f2f88eb24608dfe1d405340af826400109bd1e840182f88eb24608fc013687384ca11dc3c3058e14d04da09910d47eb4be23ac918237f88041e68750163853413682c43505d5037f8c962b509c61ea874b1d005340af92964c8cdfe32589b620107aa1d005340af923c0470d4a32589bc26d84da0af8b344b864534a40f0c3ac8c9630f0b2e27188041ea8750163853413682be45a9a2641d0f0c3258c3c27188041ea8740162453413682be2c58d653d98f0c3258c3c26d87aa1d004da0af886405c4d4a3258aca29a88041e68750163853413682be2730b674748f6637f8c8630f0b1e26d88041e6875014d02be49e00363690c962cb89c620107aa1d004da0a9800903562ff477118237f8d4a3258c3c2c789b6201079a1d0058e14d04da0af869352e0c372f74b292b3c7a51e5474b1d0052f13542b9097c63952e0c322f60b242c50aca29a89bc26d89621e8074614a84d00ad02a409683c3008400901f0d9f3514b292b3c7ff1e9479514bc45a41d0f0c37f8c3c20107aa1d004da01f0d9f3514b292b3c7ff1e9479514bc07c367cd452ca4acf1ffc7a51e5452f0600f0c30f07aa1d404da0600f0c30f07aa1d404da0600f0c30f07aa1d404da031c04f3d984da67441803c30c3c1ea84da013cf5d1fec7474b851793504df941acbe23aa4c8d0ed007c367cd452ca4acf1ffc7a51e5452f035430011690743c30dfe30f08041ea874013680212c642a60d68902 (by decide +kernel)⟩
def s333_54 : St := ((0x20430010400810410410c00410408610400410200e1000001041001021c01041000820823040001c204,
    0x8010c00810410410c00410400610400410000e1000081061801021c410410008208c1040001c204,
    0x20430010c0001041041040041040841000041020040020081061801021c410410008208c3040001c204),
    0x400000000000000000000000000400000000000000400000000000000000200200000000000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x333_54 : PLift (ExclK d333 s333_54) := ⟨runQ_sound d333_right p333_right q333 t333 exk0 596
  0x1f0d9f3514acf1ffc52f0204eb22f8880414d026408281b230f05340ef426426b808130f0be22b5080414d0264082808130f0be22b5080414d026408289ae0010b9e26b83b40c00df941ac07c367cd452b3c7ff14bd34a0204df941bd2e52f747ff135425f0814cd80204df941bd2e52f747ff135425f0814a62563cd452f74a6514bc4d511ec25f4a5807c367cd452b3c7ff14bc5df01f0d9f3514acf1ffc52f035407c367cd452b3c7ff14bceb801f0d9f3514acf1ffc52f09a845a41d0f0c37f8c3c20104da2730f3130f0be22b28a6a2010534099020a25f4eb22f8880408280054b900721fe85cf01c87fa173cdf50df808a0c00c5c25b080414d04da099020a03f0036369080413680e401c88040c2450e14a84d011d83b30bfc25a080050e13404760bfc25a08007f74a1d2e14df450e13404760bfc25a080050e13404760bfc25a080010811d82ff09682000ad8f5d40451d34a1d34a436050e14a84d00ecc2ff096871613403b30bfd3784a1d34a14384d00ecc2ff0969ff84a1d2e137d40f3174031525b06331724534099020a035437e0228fb72b2c9bd25f4eb22f889c6201020a3360f3130f0be22b5080414d0264082869325f4eb22f889c6201020a00845454770f0c20105340828eb87fccf0c3ac8ad420104da00a426a1168f0c30f080413686ad3c3096c2010534099020a0204bdd1ffc52f097c2050204bdd1ffc52f097c20529882340204bdd1ffc52f097c2050204bdd1ffc52f097c20529881940204bdd1ffc52f097c2051fc80812f8880414d0264082850e173c52a09684c84b84b0d33600f3134462a0df808a2b2c30030cc3b469ec96c136820a1a4c0812f8880414d026408280214dcc74b4a58ea926f445a3c30c3c20104da09a807c367cacf1ffc52f0894559201075014d04da12003bd0c24559201075014d04da12003bd0c2425b4044aca903480414d04da0c242348918eb220104da031c1b2096868006c87ff135425f0bc85c125685d0039008a4b8430030cc3b425b04804db826a26f407c367cacf1ffc52f177c07c367cacf1ffc52f0354bd91ab4f0c201053413683bd09906ad3c309c6201053409900c725687ff17504d5097c0e835f9a7604c08041368264024c4aa474c62a03912870bc85c12e640f34b843b40c0096c12006ad3c3096c201053413683bd0991fee271896c14d04da0991a710ed03003ae0036367c9c11ffc4d5177c036367c9c11ffc4d5035408136687fa18a43b31fb408126f09621fe84d00968b990ed00f3177c4dc1740b940204eb2201053409907e802047ff135425f024c0274b84b8f008496318a85d003907e31704b8a31709bc258852a134025a17040d502047ff18cc4d5097c093009d2e1241496c14d04da0990093009d2e11a4cb8503cc2f21704d790355a6c0ed03002f64b802b289cc0804b7b1d2d2963504df941acc8d (by decide +kernel)⟩
def s333_55 : St := ((0x20438010c00810410410c00410408610400410200e10200010618000618010410008008230400008200,
    0x8010c00810410410c00410408610400410200e10200810618000208410410008408e30400018200,
    0x20438010c00810410410400410408610000410200600200810618010208410410018008e30400008200),
    0x400000000000000000000000000000008000200000000200)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x333_55 : PLift (ExclK d333 s333_55) := ⟨runQ_sound d333_right p333_right q333 t333 exk0 585
  0x41e3d70ea83500cd62f6096213400e30cb8d9f30dc9671ffc52f097c20504c0acf27049671ffc52f097c20503a0ebe2b28a6526f09621fe874611d80e38058c322b28a651fe84d0038c130367c7ff14bc4d5097c0e804c07fa038c1301fe80e304c07fa038d3a504c00e304c00e36b192874b847fb18e5ac16af01301fe81301fe82f746101301fe84aa474c52b11dd2874b853a0177cf03039062a41acfb72b2c9630804df98eb8bd826f052a134025a08000e343501302b28a6526f09621fe852a0968200038d2783aa4c8d1e8441e3d70ea83500cd62f6096213400e30cb8d9f2f749671ffc52f135425f08141302b3c9c1259c7ff14bc25f08140e83af8aca29949bc25887fa1d18476038e0162f60aca29947fa038c130367c7ff14bc4d5097c0e804c07fa038c72f04c07ff03a0d9735049bd41acacb258c20137e5d8c25884d008000e343501302b28a6526f09621fe852a0968200038d2783aa4c8d1e8400a1d0000a1d0000a1d002e83d98eb22b5026403b5ab725b0534120026403b473832349bd45e42e83d709bc09680e30ba0f5c26f025a038c2e83d709bc09680e30010d921d347e81078f5c134041e3d704d01078f5c13404aa474d2874b8496318a80e41e4887914a84d011d80e321e452a1340476038c02714a84d008000e3009c20084cd179474d2874b84d921d347e821e452a134047621e452a1340476009c52a134020012a91d34a1d2e1258c62a03907921ce0ea93504bd94e08d9a26f096211d825a038ccd84e08d9a3500cd6258852a08000e326b9d9147491783aa0bd814a84d00800c7e37e506b06f0f023aa0c322f6052a09a9ab23d70ea82f60aca298025a038d29667e4df43230c7c14a84d00968200038c9cc1078f5c3aa0d403358bd825884d0038d27801c8acf1ffc40f367cbdd259c7ff14bc4d5097c0721ffc0721ffc0721ffc7cf4b84d412f64acb01c8acf1ffc26a01c8acf1ffd2963cd89671ffc4d511ec25f08140e849e00722b28a651ffc9cc45e403636909c620104da00d8da427188041369382369080414d04da03b40363690804136a25f20104da120020a03b44c84b8528726f425b37e403636909c620104da435117926309c62010534136895a259c7ff1d2c52f135447b03a095a1ffc4d5097c0e83d509630804df941ac0c73ae4bd81fe874614a84d011d895a1fe84d009680e3009cbd9080495a1fe874614a84d011d80e322d4bd93d50201258cdf904c09621fe84d00968200038c0722b287fa22d49632f650d42dec74b4a592e145e4d4132347a11740300518cc322b28a6526f09b11fe87a014a84d0096a3272b28a6526f09b11fe87a014a825a038cbb727187aa1d0053409900ed6ab4d41174030037e4bb726f09b61e805cf14a82ff09680e3435020a01c8aca29947fa173c2ff09a88fa (by decide +kernel)⟩
def s333_56 : St := ((0x20438010c00810410410c00410408610400410200e10200010618010610010410018400230400018000,
    0x8010c00810410410c00410408610400410200e10200810618010618410410010408e30400010000,
    0x20438010c00810410410400410408610000410200600200810618010410410410010408e30400018200),
    0x400000000000000000000010000000000000200000000000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x333_56 : PLift (ExclK d333 s333_56) := ⟨runQ_sound d333_right p333_right q333 t333 exk0 354
  0x261cf5c3aa0d9a3230c7c30c8bd825888f814a9ae9367cbdd259c7ff0db4036367c9c1259c7ff135403636689bc1fe84d000d8d9a26f07fa13407ed01f0d9a3500cd62b28a651fe852a6ba4d9f1ffc36d009d2e1258c0f32f6420137e403636689bc1fe84d04350ea932347a10254ad4201079a1d006420dc80952b3c7ff18f436d0254acf1ffc63d0db40952b3c7ff18f436d0254acf1ffc63d0db63b336908041e687401908534136837209900fc80a87ff18f452f0db40f70e992e13504c8d258c3c3080506b0254ad4201079a1d006420dc80952b508041e6874019083720254ad4201079a1d006420dc80952b508041e6874019083720254ad4201079a1d006420dc83ba2b508041e6874014d04da0f3020a03f1ae4201079a1d40534136848008282e83d9853413684800829adf1d1c0f34a1cc8d26f4bd93aa425b8cb09671ffc63d14bc47b0db40f749e00952b28a651fe86380da004f3d70c8c31f052a0254acf1ffc63d0db4005299469e0014a654d68c8d0da4bd92f40d41258c7a103c83c30254acf1ffc63d0db40952b28a651fe86380da07ac0254aca1fe86380da202a1ffc63d14bc4d50db42d408940951ffc63d0db4d97258d0112b2cea926f4d414b84c8d2ef0f5c25888f818e04d00da025a03c8bbc3d7096218e04d00da025a03c80272f6602530c8638134036803c88fa4b853b42b3c7ff14bc4d5097c0f74ed0acf1ffc52f135425f03dd3b41ffc52f097c0f71eb2020024022f009cbe226f452b1344aca6b688fa35052e13234ea920051d289907ff135436d097c7ac2e8cebc4ed07fa134025a03c9ad53edc4803aa4d4132340272f652e1258c7a10f0c20137e506b45e4693 (by decide +kernel)⟩
def s333_57 : St := ((0x20438010c00810410410c00410408610400410200e1020001061801061c010410018408230400018200,
    0x8010c00810410410c00410408610400410200e10200810618010618410410018408e30400018204,
    0x20438010c00810410410400410408610000410200600200810618010618410410018408e3040001c200),
    0x400000000000000000000000000000000000200000000000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x333_57 : PLift (ExclK d333 s333_57) := ⟨runQ_sound d333_right p333_right q333 t333 (exk1 x333_55.down (exk1 x333_56.down exk0)) 635
  0x9873d70ea83668c8c31f0c322f6096214a83ba2b5080414d04da0f3026403f000037cc00a03b000a03b000a03b003636908041368036369080413680e432349bd45e45d00ed032e3668c3225887fa14a825a08000813668c3225887fa14a825a08000812010534099020a02047fa14a825a08000811fe84d00f0836808000811fe83c20da025a08000811fe83c20da025a08000811fe83c20da025a08000c202047fa0f0836809682003b0cfb71d1d011474d2874b8463945f40042b9469317400811fe852a096820002047fa14a825a08000811fe852a096820002047fa14a825a08000811fe84d00f0820002047fa0f0825a08000c202047fa0f0825a0800ec33edc7474045179474d2874b846390010ae51a4c5d00c000f302047fa14a825a080000402047fa14a825a08000811fe852a096820002047fa14a825a08004b414a84d011d836809684b413404760da025a030802711d83680968200009c368096820000ecf5d3edc7474045179474d2874b840811fe852a096820002047fa14a825a080002714a84d011d825a080002714a84d011d825a080002713404760968200030802711d825a080080602404b4096803b3d7452b1344fb71d1d01145e51d34a1d2e10c000f317403b402047fa14a825a08009ae02047fa14a825a0800c7e3aa4bd90cb8d9a30c89621fe852a0968200298832e3668c3225887fa14a825a0800cd837e506b0998d9a30c89621fe874611d826a0cb8d9a30c89621fe852a09682004a5808141a8ea837d0bd81fe852a096820027307a10998d9a30c89621fe874611d92788cc4f023aa0d9a30c87fa1d1852a11d825a23e8009177c2663690c3c25b08041e6875012002663690c3c25b08041e68750120054a3690ad4201079a1d40480099020a1528da42b508041e687501200264082804f3d985340cb8da425b08041a704da099020a806c7fa1a48638038c2e303e601b1fe8638038c29d1d180e30a74746038d3af40451d34a1cea91a4d2e114a84d01fb4bd818e052a134025a08002e3009cbd818e052a134025a0801acb2f6063811d8d9c18e13aa0e84d9c18e21383edcacb14ad011474d2871a4d2e10f0c5df806c7fa1a4863814a80e306792e122e89621a4852a134025a08000e306792e11740bc60f0c3000de462a1e8404f3d985341ce0c8d1528da42b508041e68750120026408289ae1528da42b508041e6875012002640828eb837e506b35042663690c3c25b08041e68750120026a0998da430f096c201079a1d2c74011ed29645e41713528c962b28a6a1ea875014d048009909cc00d8da432589c620107aa1d004da49e00363690c9627188041ea874013688fa00243b402283e72b28a651fe83b30bfc0e302242663668c321fe874611d88fb3668bd81fe874613404760bfc2001078f5c3aa0d403358bd813403e72b3c7ff0ee030405ec9c61d404800ef4309804475014d04800c2426422e830408160111fe874611d83b30bfc8ba0804ea93504df941acc8d1e840e402289630f9caca29947fa0ecc2ff038c08923e85c1 (by decide +kernel)⟩
def s333_58 : St := ((0x20438010c00810410410c00410408610400410200e1020001061801060c01041001810423040000c104,
    0x8010c00810410410c00410408610400410200e1020081061800061c41041000050ce30400004304,
    0x20438010c0081041041040041040861000041020060020081061800000441041001850ce3040001c304),
    0x400000000000000000000000000000000000200000000004)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x333_58 : PLift (ExclK d333 s333_58) := ⟨runQ_sound d333_right p333_right q333 t333 exk0 611
  0x2663690c3c25b08041e68750120007c3690ad420107aa1d00534360cf663218ad427184da01f0da42b5080414d007c3690ad4201053400d8da420104da00d8da420104da013cf6101a052a1340d8823604d001e80224b851d318a85fe0bc43b43aa4b8f039117932349bd1e84d833d98c862b509c613687381528da42b508041e6874b1d0047b099020a4a5807c3690ad420107aa1d0053409a8df941acd4105c4d4a3258aca29a87aa1d40534120026427300363690c9627188041ea8740136927800d8da432589c620107aa1d004da23e8266367cc37259c7ff1d2c74011ee12e30dcbdd2b3c7ff1e9479514bc25f081407f00d8da427188041ea874013683f114c4f663ac84da14c4f663ac84da14c4f5c3aa04d023d85313d70ea81340d8d474c9bd4a1c0272f6034a080007a23d80272f6034a080007a36351d326f52871740d8820049621fe85cf096820001652871341aa325884d011d807a23d8059134007a01644d001e9a99404506b26f52870bc51d318a87a11d1ceb92f747ff1d2c74014bc4d511ec26a761c7ff1d2c740135425f08152968c74d9f259c7ff1d2c74014bc4d511ec25f081407f3ae0df990acbdd27049671ffc74b1d0052f135447b097c20501fd0d44b84d41323498230dcbdd2b28a651ffc74b1d0047b01fc9cc45e498230dcbdd2b3c7ff1d2c74011ec07f49e23ef3244c372b3c9c11ffc74b1d0052f11ec25f081407f23e8ef53d70ea83500cd62f60962134034a0bc1a943d70ea83668bd8258834a09688f13d7096211d834a0bc138c23c4f6114bc4d511ec34f0bd425f081407f0fc48f13d7052a13404760d282f0096820001e93963d70476009cf5c0d2820001e80270bc020001e85f901000270bc020001e93914044d9b096d06b474d2871d18afe1ce0bd94b851791e48df92ea096214a84d011d834a096820001e90d43504fb73235d8247491783aa0bd814a84d00d2825a0800c7e2ff4c8c31f0bd814a834a0bc007a09a9d7d3d70ea82f60aca298034a096807a4a58af937d0bd80bc09cc3bd4f5c3aa0d403358bd825884d00d282f049e200c37d0c32134034a0bc020001e88fa0f38acf1ffc34f01fc8fb367cbdd1ffc34f0f387ff0d3c07f0f388040d500846d8475013684800d502fa02109ae4e30df941acd412b2c9630f38acf1ffc34f01fd2780f38aca29947ff0d3c07f2730bad37f8da420102fa00d8da420104da00d8da420104da00d8da420104da801c80414d04800d52250201048002104e14b8425b37e5a8f20104da12002fa099008443511794a1c96326f4eb4259c7ff135434f0bd425f08143f14e30df93ad096223e07fa134034a0bc025a08010d44b851796a289c620104da0be82644e30df941ac3f14e30df92ea10d44b851793edcd4132347a117040d500d8da432589c620107aa1d004da1a4c3ec27049671d2c74011ec0e818e498230c8bd82b28a6a26f09b625888f81fe8746134047608003c3 (by decide +kernel)⟩
def s333_59 : St := ((0x20438010c00810410410c00410408610400410200e1020001061801021c01041000820823040001c204,
    0x8010c00810410410c00410408610400410200e1020081061801021c410410008208e3040001c204,
    0x20438010c0081041041040041040861000041020060020081061801021c410410008208e3040001c204),
    0x400000000000000000000000000000000200200000000000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x333_59 : PLift (ExclK d333 s333_59) := ⟨runQ_sound d333_right p333_right q333 t333 (exk1 x333_54.down exk0) 651
  0x7c367cd452b3c7ff1e9479514be4123c30c3c27188041e6875014d04da120026408281b23c30c3c201079a1d405341368480099020a06c8f0c30f08041e6875014d04da1200264082804f3d98534892cf0c2b288041e68480099020a08d004f3d9853400d8d9f1ffc4d58008a0400d8804136819900d87ff1354b9903cd2e14a1d3820390f03366cfb71e84c3326f47470ed007c367cacf1ffc7a51e5452f177c8e73c309c6201079a1d4053413684800ef426408288fa01f0d9f2b3c7ff1e9479514bc0d53504df941acc8d06c90743c30dfe30f08041e6875014d04da1200264082802100d8d9f32449c61ffc7a51e544d509a80051e5400a26d800a26d873800289b600289b61ce08ec4770ad414d08ec4770ad414d07382e789ae0ed030037e506b00147954d280051e54cd8001479529880051e552960014795177c0051e540d500147953ae00051e5426a0028740273000a1d0000a1d01d78176529a4a3c96c1d2c534136820a75cc5d94a6928f25b0534136826408287380ba0f662f8896c14d04da120026408282e83d98be225b05341368480099020a1ce0fb72b2c9bd0028740336000a1d006930028740008400a1d00eb8002874009a800a1d0000a1d0004f3d98534013cf6614d073800287400084ea926f400a1d0026a4da4d9a13404760bfc25a08000e3034c089007d2960014795013cf5c14a804f3d7052a08d00c7001479506502250014795013cf61135404f3d844d51e48fb74044acb3aa52e130cc3b426f4300013cf5c14a80051e540051e5404f3d8452f013cf6114bc7923edcbd90ed004f3d7052a013cf5c14a804f3d7052a013cf6614d1d6e14d04da12002641ce0d7903545d00228bd9031c04f3d98534013cf6614d07382e8ceb8009cbd94b843b46a14b992588629173c52a13403b309680f311ed2960c00b802b289cc0805ffd3668bd826f096214a84d06a00d9a26f0629173c52a134000a1d0023401a0eb214d04da01a0eb214d04da1ce0c3326f42010ed00213504df941acc8d00247a101f0d9f3514acf1ffc7a51e5452f135cbdd1ffc7a51e544d511ec25f135cd9f3514bdd2b3c52f135447b097c801258852a13404760ecc25a75a452f135447b0c1025f03de12918a44760ecdfe9031c4760ecc9cc0c00d411741a6703904d72f747ff135447b097ca621e844d7367cd452f74acf14bc4d511ec25f1e4807c367cd452b3c7ff1e9479514bceb823b0acf1e9479514bc4d5097c5df32344d72f747ff1e94795135447b097c0d50804df901f0d9f3514acf1ffc7a51e5452f43511d249e08e73c30eb23258c3c271853413682640f24f0c3ac8c3c2b5053409903c93c30eb230f0ad414d026423247fa14a84d00ecc25a038c0d30225fe44da47fa134025a022529618a9a620c00c8d0f24f0c3ac8c3c2b5053409909ae1e843c93c30eb230f0ad414d02641ce1a5d47492787f7cad4201079a1d40534136934a35040e530f09c61d404da1a4dfda3258c3c2b509c6201079a1d40534099002137e48e73c30eb23258c3c27185341368264435020a7590f0c3ac8c9630f09c61ea875014d04da09a848023e9179 (by decide +kernel)⟩
def s333_60 : St := ((0x20438010c00810410410c00410408610400410200e1020001061801061c01041001870c23040001c304,
    0x8010c00810410410c00410408610400410200e1020081061801061c41041001870ce3040001c304,
    0x20438010c0081041041040041040861000041020060020081061801061c41041001870ce3040001c304),
    0x200000000000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x333_60 : PLift (ExclK d333 s333_60) := ⟨runQ_sound d333_right p333_right q333 t333 (exk1 x333_59.down (exk1 x333_58.down (exk1 x333_57.down exk0))) 523
  0x904849c1259c74b1d0062e175047b04849c1259c74b1d0062e175047b8968c372f749671ffc7a51e5447b097c20535f8d403358c8c31f0629173c476080008989549671ffc4d511ec25f081408e0a4cc3c18cc4da0a4cc3c18cc4da895496223e07fa1340476096808990c07fa1d1852a1340d7e18a447602244dc2f642011740df941acd4132347a10c0128745e412126f09b125888f81d1862911d82ff022527823ecd9a2f6096223e07fa1d184d011d82ff080008917040d500d8da432589c620107aa1d004da3008c8c31f0bd814a84d00968200038c0363690c962718804136807c3690ad420105344a5cc8c31f0bd82b2852a0ecc2000f9cbd82b289621fe852a0ecc0e32130da4201053413683bd09900ed17f896c201053413683bd099013025887fa134025a038c5fe13403b317f84d00ecc0274b847e31704fb72f64c8d26f4201022a32225887fa14a84d011d825a022527806c8c321fe852a13403b30968200038c0892730df941acd410f9cc8c31f0c322b28a6a1fe84d0038c08923e87a145e43e730c8bd82b28a6a1fe87461340476080008903543e72b28a6526f09b125888f81fe874611d80e302246930bc40722b3c7ff17505c40c102f94e6cc372f747a51e545d4171052f097c20500d8da427188041ea8740136898c27188041e687401764534136830912e4da427188041e6875014d04da120026408284b93c30da4271896c18cc309099020a3be8f0c271896c18cc4800c242640828efa27047ff135447b0c1025f08140042f647a11d1c5d012e4da427188041e6875014d04da120026408282f126309c11ffc5d4171052f13543040be426a41acd413234b6c259c7ff1d2c74017505c414bc4d50c102f9081529601c8aca29947ff17505c40c102f9273117901c8acf1ffc5d417103040be527801c8acf1ffc5d417103040be48fa2ec8c372f74acf23f47ff1d2c740135447b08145df01c8aca29947fa173c2ff0bbc69301ec32e367cc37259c7ff1e9479514bc25f08149873d70ea83668c8c31f0c322f6096223e052a0cb8d9f30dc9671ffc52f097c20500d8d9a26f07fa134007c3668d403358aca29947fa14a8036367c9c11ffc4d500d8d9a26f07fa134003636689bc1fe84d00d6c32e367c7ff17140274b842f137e403636689bc1fe84d04350bd93edcacb258c20100d8d9a26f07fa134127800d8d9a26f07fa13408fa00d8d9a26f07fa13400f332347a145e42663668c3225888f81fe874611d85df0d2c00900840090d68b29 (by decide +kernel)⟩
def s333_61 : St := ((0x41001040001041041040041040041040041000041000001041001021c41041000820882040001c004,
    0x2001001040080041041040041040041040041000041000001041001021c41041000020841040001c204,
    0x410010c0001041041080041040041000041000041000001041001021441041000820841040001c204),
    0x10000000400000400400000000000000000000400000000000000000200800000000000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x333_61 : PLift (ExclK d333 s333_61) := ⟨runQ_sound d333_right p333_right q333 t333 (exk1 x333_S6 exk0) 573
  0x1c114a84d00bfe43a2f60b2426f09621fe858414a84d00084ed22c909bc1fe858414a84d06aa0534136812126f09621d1862911d828404849bc258874618a447603f89bc25884d011d80fe26f0962134047603080fe26f0962134047605d8fb71d1d011474d28745e52e100387fa1d1858411d828400387fa1d1858411d89911fe862916104d011d899118a45841340476030800e16104d011d81763edc74740451d34a1d1794b842010354021070452a13401c114a84d0070452a13401c114a84d00679179474d2874b841c11fe858414a84d007047fa161052a13409051d1852a070458414a84d00679179474d2874b84693070474618a452a1340476070474618a452a1340476070462914a84d011d81c1161052a13404760679179474d2874b8400e1d1852a11d800e1d1852a11d9b0c003874614a81c1161052a134019e45e51d311dd2874b8469308040f200100d507049c625b08041d4058e14d04da12000e40c005d0905cbd82c909bc25887fa161052a13405df80e45e080d00f20c0026a30c8bd82c90aca26f096201a07fa161052a13400681fe858414a84d001a07fa161052a13400681fe858414a84d00089179474d2874b844f001a074614a84d011d80681d1852a134047601a062914a84d011d8068161052a13404760089179474d2874b84bd908040f2177c004001006814a84d001a052a134006814a84d001a052a134002245e51d34a1d2e101a052a134006814a84d00bdc06814a84d001a052a134002245e51d311dd2874b84201170402107b8c322f609bc2588300039053b45e0aca26f24351d1862911ee3b81d1858e9138aca258874618a402207cc7463b340c20fd80d1180c47b0c0480602402fc119069401003dd049855e258845004e81940024acb26f49632c94f0337d4d9b2f647fb18a852b13444773edcf5d30cc74716150110c01179474d2874b840f22f9074618a44da12003090510bd82b2896218a4be418a44da12003092f9058e13684800c2402207cc9bc258874618a4338404430045e51d34a1d2e103902696bf4b242b2896218a5afd2c90aca25886296bf4aca26f09621d186296bf4aca26f09621d1862900881f326f09621d186293b340c20fd80d1003862911ec80602402fc11900400f7412600384801370bd93c0cdf5366c7fb18a852b1344fb73d74c331d1c585404430045e51d34a1d2e103c82436be07fa18a458e13683091af0b242b2896218a42f726447fa18a458e1368309264462916384da0c240220038b24258874618a4338404430045e51d311dd2874b84bd9039020101a0534136802245e006814d04da01a0534136802245e51d34a1d2e101a0534136802245e006814d04da01a0534136802245e51d34a1d2e1080402117403b4 (by decide +kernel)⟩
def s333_62 : St := ((0x41001040001041041040041040041040041000041000001041001021c41041000820882040001c204,
    0x2001001040080041041040041040041040041000041000001041001021c41041000820841040001c204,
    0x410010c0001041041080041040041000041000041000001041001021c41041000820841040001c204),
    0x10000000400000400400000000000000000000400000000000000000200800000000000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x333_62 : PLift (ExclK d333 s333_62) := ⟨runQ_sound d333_right p333_right q333 t333 (exk1 x333_61.down exk0) 456
  0x240132cb89c6201058e14d04da004cb29270474b14bc4d511ec26e004c7ff1d2c58914bc4d511ec201004c52f135401314bc4d5080401314a84d00e492e14ef801314a84d00e492e12f642011704300035401326f09621fe8746161052a1340476004cb29270474b14bc4d511ec26e004c7ff1d2c58914bc4d511ec201004c9bc2588746134047609a43a6004c9bc2588746134047609a40131d184d0004c746134081040451d34a1d1794b8400e1fe874616104760e9800e1fe8746161047613ad28745e52e10804693177c00400105c10c000e4001001314d04da1399178004c534136801314d04da1399179474d2874b8401314d04da1399178004c534136801314d04da1399179474d2874b842011a4c01314bc4d50c103924b8401314bc4d50c103924b8420103545d000100131d2c52f135447b09b80131d2c52f135447b09b802245e09001d2c52f11ec26e03a002245e51d34a1d2e1004c74b14bc4d511ec0131d2c52f135447b0089178004c74b14bc4d503a002245e51d34a1d2e108045df8cd89bc258826905ecaca26f09621d1847b24009bc25887fa1d1858e09a40e380bc7fa09a4022240074609a40e303083f6034490011ec269038c3333edcf5d30cc747404430045e51d34a1d2e11834b242b289bc25880e30038aca26f09621d1847b24009bc25887fa1d1858e038e13d26f09621fe802224009bc2588746038c0c20fd80d124009bc25880e30cccfb73d74c331d1d0110c01179474d2874b842011704013135447b0c10269038c0c20ce047b0c10269038c3333edc747404528645e00223b207fa16240e30bb50110c011783eec74b3b211783d9858e004c4d511ec269038c0d10ce047b09a40e33684fb73d750110088013135447b09a40e30cccfb703083f603446942400269038c6b23c0cbd911ec3333edcf5d30cc747404430045e51d34a1d2e1004c7fa16244d50c100c20ce07fa1624304038c3333edc747404528645e000e45e074b11ecec845e0f66163801316244d50c100d10ce05890c100e33684fb73d75011008801316244d50cccfb703083f6034400e11ec3333edcf5d30cc747404430045e51d34a1d2e108045d00ed008a (by decide +kernel)⟩
def s333_63 : St := ((0x20410010c00810410410c0041040041040041000041000001041001021c41041000820882040001c204,
    0x20010010c00800410410c0041040041040041000041000001041001021c410410008208c3040001c204,
    0x20410010c0081041041080041040041000041000041000001041001021c410410008208c3040001c204),
    0x400400000000000000000000400000000000000000200800000000000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x333_63 : PLift (ExclK d333 s333_63) := ⟨runQ_sound d333_right p333_right q333 t333 (exk1 x333_62.down (exk1 x333_S7 (exk1 x333_S8 exk0))) 632
  0x525b20004c0930000df303cceb809a91dc4644f0c2010750163853413684806c6d1dc3c3080414d04da45e5594477119120105d9163853413680ec3b5cdfe271896c1d404da12000f203b00dd45e5b1103943011fc93d200d9b16322400946205df161452b13444770ed00f34b8128647490103ed8f5c3c08eb737d0d9a30c8b242b289bc25887fa1d193d737d0bd909a426b37d0d9a30c8b242b289bc258826b37d0d9a30c8b242b289bc2588bd9080462a0000bd7170400508100132ca49c11d2c52f135447b09b80131ffc74b162452f135447b0804300004c9c625b08041d4058e14d04da1200013271896c20107501638534136848045e40132ca49c11d2c52f135447b09b80131ffc74b162452f135447b08041ee3adcc322c90aca26f09622fa4bd917043b4004c80416385341368309004c8041638534136830945e40131d1852f135447b0c10269004c74614bc4d511ec30409a460814d04800c24269182052f11ec30409a4dba004c4d536d501137d5188474d2874b841442f64243004c7fa162452f1354304004c7fa162452f13543040bdc0131fe858e14d04da0c2401316244d50c10dba004c4d536d501137d5188474c4774a1d2e12f64201004c74614bc4d511ec30409a4022117c0131d1852f135447b09a460814d048009a460814bc47b09a53d21190cbb04980d104d460811ec2691514eb83edcf5d3c0cd9b1fec52b40451d34a1c62a0c012e10510bd9090c0042f6420145e43b417400e402283fb477119137f858e13683fb37f84da45e402141ac00037ce26e434cc322f609bc25888a13668c322f60b242588df518a80132cb89c6201058e14d04da07b8c322c9096207b8c3218a4df5004cb29270474b14bc4d511ec26e004cb29270474b14bc4d511ec26e4b840131ffc74b162452f135447b004c7ff1d2c58914bc4d511ed2e108045df89a50d32f609bc25881ee30c8b242588df517040e46d34d9a2f60b242b289bc2589b4d3668aca26f062937d40131d2c52f135447b0c1026e004c7ff162452f135430408043924b840d5004c74614bc4d511ec30409a40131d1852f135447b0c10269004c74614d04da0ef4309004c74614bc4d50ee0304031c52f0ee0304031c52f0ee03040ce10114351179474d2874d280131d1852f135447b0c10269182053412003bd0c24269182052f11ec3b80c10269117c60814bc47b0c10269182052f11ec30409a433840450d418a9179474d2874b84243004c7fa162452f1354304004c7fa162452f1354304004c7fa16385341368309004c58913543b80c1045f004c589135430409345890c1033840450d418a9179474d2874b840131fe858914bc4d50c10dab14d04800ef430936ac52f11ec3b80c100c714bc3b80c100c714bc3b80c1033840450d445e51d34a1d34a2f642013698df503905d00228149206830626807f7002534a43512904068da42cb80f30c245d009a91dc4608fc03d98f0c30f0be22b509c625b08041d4058e14d04da12006938ef49c625b07501368480008400941acea9 (by decide +kernel)⟩
def s333_64 : St := ((0x20410010c00810410410c0041040861040041020061000001041001021c41041000820882040001c204,
    0x20010010c00800410410c0041040061040041000061000001061801021c410410008208c3040001c204,
    0x20410010c0081041041080041040841000041020041000001061801021c410410008208c3040001c204),
    0x400000000000000000200800000000000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x333_64 : PLift (ExclK d333 s333_64) := ⟨runQ_sound d333_right p333_right q333 t333 (exk1 x333_63.down exk0) 545
  0xa26d800a26d800a26d800a26d9b4830f09c625b0750136848026580770ef40930390c3c25b08041d4058e14d04da12009ae41acea937d517900289b600289b61348ad427185341368996004c093039096c20107501638534136848026b8ea945e44d22b509c614d04da26580130ef40930390dfe25b08041d4058e14d04da12009ae8a08f5c3c08d9a30c8b2425887fa038db434748aca25887fa31f800508100d53b5cdfe271896c1d404da12000f203b00dd815cb2e2010750176458e14d04da12000f203b00dd26ba0523d70df43668b242b287fa6cf89e14fc204d1a1445a6ce40770ef49ae161452b1344477173c3000390f0237d0d9a30c8aca25887fa1d18c7e09acf0230c8b242b2896209acf0230c8b242b2896231f820118a800031f05c10014204004cb292b3c74b14bc4d511ec26e004c7ff1d2c58914bc4d511ec2010c00013271896c201075016385341368480004cb2e2b50804163853413689ae004cb292b3c74b14bc4d511ec26e004c7ff1d2c58914bc4d511ec20136c0c322c9096236c0d9a30c8b2425887fa31f85c10ed00131d4053413684800c24273004c75014d04da120030909cc9ae00100131d1852f135447b0c102690d0852f09a434214d02690d0852f09a4cbb03441351f3c30909a40db3c0cfb73d74d9b40451d34a1d2e1004c58914bc4d50c102690d0852f09a434214d026920b91d34a1d2e131f89ae0ed0bee08045d0039008a0fecdfe13683fb37f84da26b80212f6517941acd41052481a80f800033580f30c245d009a91dc46089c625b08041d4058e14d04da12020483c309c625b08041d4058e120014904fd0152ca4acf4f9807703a008a4054d9f2ca43b8298826a201075016384da12023cc47709c625b0750163853413684800000cd6810cfb630c8bd826f09621d193e11d18cd889f4804176458e13680d518aa3c7271896c201075016384da12002bb3d70bd82c909bc25887fa18a42bb3d70bd82c909bc25887fa18a4cd8182074b14bc4d511ec26e182074b14bc4d511ec26e298a27808045df6cbc1ee30c8bd82c909bc07b8c322f609bc2588746336101117040e45664fb63d70b2426f07fa1d186291af00e56ca87f26c947fc4f0c24d0c10a62161452b13444770ed026a3d70c322c909bc25887fa18a4cd809347ff162452f135430409347ff162452f135430429893dc0c1874b14bc4d511ec3040c1874b14bc4d511ec3042988bd909a80d51adc0e4174008a3aa51798f089c625b08041d4058e13684801a4c149206a27318cc5d009a91dc46089c6201075016385341368480008506b37d40093504c8d (by decide +kernel)⟩
def s333_65 : St := ((0x20410010c00810410410c0041040861040041020061000001061800020c410410008104820400008104,
    0x20010010c00800410410c0041040861040041020061000001061800020841041000010cc30400004304,
    0x20410010c0081041041080041040861000041020061000001061800000441041000810cc3040000c300),
    0x800000000004)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x333_65 : PLift (ExclK d333 s333_65) := ⟨runQ_sound d333_right p333_right q333 t333 exk0 470
  0x21811dc4608dfe30f0ad4271858e14d0860477118237f8c3c2b509c616385340524bfd09e8bf850240043360a62172834b03902fa50103bd174026a37f8be22cb896c20107501638534136848000100312c909621d1862914a84d011d82f009a40312c909621d1862914a84d011d82f009a40591d18629134007a00c4629161052a13404760bc026901e802245e51d34a1d2e105ec9bc258874611d82f001e817b26f09621d184760bc007a08449bc25884d011d807a00c458414a84d011d82f009a407a0089179474d2874b845c105247fa1d1858414a84d011d81491fe8746161052a1340476016474618a44d001e803118a458413404760bc002245e51d34a1d2e105247fa1d1858414a84d011d81491fe8746161052a134047600c47fa161052a13404760bc003116104d011d82f001e802245e51d34a1d2e117042010ed000400c4746170052a13404760bc026900c4746170052a13404760bc026901145c014a84760bc026901145c014a84760bc02690089179474d2874b840311fe85c0161052a13402f000c47fa170058414a84d00bc02f700c47fa170058414a84d00bc00311fe85c0161052a13402f00089179474c4774a1d2e1080400418a83b40390ed22cb89c6201058e14d04da2194b24258862914a84d009a48652c9096218a452a1340269016474618a44d001ea29118a458414a84d011d82690089179474d2874b841491fe8746161052a134047605247fa1d1858414a84d011d80591d18629134007a017862916104d011d807a0089179474d2874b842012194b24258862914a84d009a48652c9096218a452a1340269011474614a84d011d82690114629161052a134047609a402245e51d34a1d2e1090c1491fe8746161052a134047605247fa1d1858414a84d011d82f705247fa1d1858414a84d0003874618a45840089179474c4774a1d2e12f6420103903b41740d4115151dc4608f0c2010750163853413684803ae1b754770dfe2b509c616385344621b704770dfe271896c2010750163853413684804d29b6b0525b662fe02f00d2c26a01ed1dc4608f0c2cb8ad425b08041d4058e14d04da12010d4323628c37f8c3c2b5096c1d40534136848026b87a121811dc4608dfe30f0ad4271858e14d0738 (by decide +kernel)⟩
def s333_66 : St := ((0x20410010c00810410410c00410408610400410200610000010618010418410410010408820400010000,
    0x20010010c00800410410c00410408610400410200610000010618010410410410010400c30400018200,
    0x20410010c00810410410800410408610000410200610000010618010610410410018400c30400010000),
    0x10000000000000000800000010000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x333_66 : PLift (ExclK d333 s333_66) := ⟨runQ_sound d333_right p333_right q333 t333 exk0 593
  0x1f83c08ea83668d403358bd82c9096214a84d00f081f82cb8ad4201058e14d04da0f301f82cb8ad4201058e14d04da0f301f83500cd630c8b2425887fa1d1858414a84d011d83c207e0b2e2b50804163853413683cc0524c2050ec1f850d80043360a6218e430009a8b2e271896c2010750163853413684800f31bb109a4b850804d4132341f82cb8ad4201058e14d04da0f309ae2f6517941ac7a102cc8041ea8740190858e14d04da0f3037202cc8041ea8740190858e14d04da0f3037245e40002f5c1f830f0b2e25b075019084da12003cc0dc85a430f0ad4271896c190853413684800f303721ce01f830f0b2e25b075019084da12003cc0dc85a430f0ad4271896c190853413684800f303721ce117935040002f5ccd80000bd726b80002f5cc7e02cc804190858e14d04da0f3037202cc804190858e14d04da0f3037245e40b32010642163853413683cc0dc80b32010642163853413683cc0dc9ad01d1863814a84d011d83c20da03a64b846262f6426913c00b31fe8638161052a13403c20da03a64b84bd90804c8d26f518c02cc804190858e14d04da0f3037202cc804190858e14d04da0f303722f2cc1b1d1852a1340476306c52a11d83c2306c52a11d83c24f35011474d2873af06262f6426913c00b31fe8638161052a13403c20da086a1fe858414a84d011d83c221a858413404760f0836821a858413404760f08368010021616104d00f0836830583602f6a29b16104d00da0bd037d4f031fec6393d74d9b3edd011474d2872f642014b84c8d26f517935047a141ad4403258be22cb8ad426d875014d04800f300b31fe8638161052a13403c20da00b31fe8638161052a13403c20da0df51884f5d1e84c113258be226d84801ce20843230bd82c9096218e052a0f08c0709a490a2c9096218e04760f0890a2c9096218e04760f0890a2c9096218e04760f0804081fcb2425883c20da021616104760f08368303021616104760f0836808585840f083681884f5d4044c8d45e51d3366d2874b840b318e058413404760f0836802cc63816104d011d83c20da0040568c58413404760f0821616104760f08368303021616104760f0836808585840f083681884f5d4044c8d45e51d3366d2874b847fb50c473835042013eddbac3500cd62f6096218e052a13403c226b81f83500cd62f60b24258863813403c231f80b32010642163853413683cc0dc822f2b2c2d402cc7fa18e058414a84d00f08368301c26902cc63813404760f083686e9cbda02cc63811d83c20da021611d83c20da142c08583c2268101118e51794a1cf03258d2e1477080416380b31fe863816104d011d83c20da00b31fe863816104d011d83c20da086a1fe858413404760f0821616104760f08368085858411d83c20da09a04045179474d2874b84c7e0804fb71884f5d2b2c9bd1e8506b3aa45df (by decide +kernel)⟩
def s333_67 : St := ((0x20410010c00810410410c00410408610400410200610000010618000208410410008008820400008200,
    0x20010010c00800410410c00410408610400410200610000010618000208410410008008c30400008200,
    0x20410010c00810410410800410408610000410200610000010618000208410410008008c30400008200),
    0x8000000000008800000008000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x333_67 : PLift (ExclK d333 s333_67) := ⟨runQ_sound d333_right p333_right q333 t333 exk0 555
  0x31f000031f000031f000031f081f01dcd4530dc7ff16244d50ee008e2900d4516243b81e4826a41acea937d4bd90000c7c298800031f0cd806dcdf430c8b242b289bc14a83b3022431f30c8b242b289bc258852a02241b730c8aca26f096214a83b302241b730c8aca26f096214a83b302246b741acea937d4bd96f78d9a2f60b2426f096214a80892988e5a3668b2426f096214a84760224cd8323400a26d807737f8c3c2cb896c2010750163853413684800ef496425b08041d4058e14d04da120009326b9179202d1dc460880416385341368093259096c201075016385341368480024c9ae01dcdfe201058e14d04da0ef496425b08041d4058e14d04da120009326b807737d07fa161052a13403b38a94aca25887fa1d1858414a84d011d808931f800425909621d1852a134047609a40891f3c74614a84d011d83b309a45401f3c74614a84d00ecc2691f3c74614a84d00ecc2691f3c3b309a433d01007cf0ecc26902187cf0ecc2695114f030228f5d366c52b3edd011474c4774a1d2e111b8962161052a134026902247cf161052a13403b309a45401f3c58414a84d00ecc26951787cf0ecc08920b8269022433d010082e09a40895114f03366c52b3edd011258d1d311dd2874b84c7e26b8bee0804bd945e506b350407737f8b2e25b08041d4058e14d04da12003bd024c1bc3c30eb2201058e14d04da024c0772cb896c2010750163853413684800ef40933698ea937d51795165bd9202d454001134a46210d43ae11d23c0858414a84d00ecc26902240771d2c52f135447b0ee026e6f500bd1d1852a13404760ecc26902f47460ecc0bd1d183b302f47460ecc0bd11d83b309a433d01000bd11d83b309a40861ff036011a40bd11d83b309a544f02f44760ecd44a30cc26a3ae0f031fec5850228f5d366c52b3edd01141ad1d34a1d1884b84df5090c201051000e201075016385341368480001000e1d1852a13404760ecc540003874614a84d00ecc00e1d1852a13403b3003874614a84d00ecdbcf40450d4474c4774a1dbca37d534a45e40bd1d185840ecc08902f458414a84d00ecc0890cf404002f458413403b302240860d8046902f458413403b306f0ea93c0c7fb0228f5d366c52b3edd0114b812864748004462054000387461610089202c58414a84d00ecc089202c58413400896f00f5d3edd01111dd286474819e6f14fbb1d2c540003874614a84d06cd1011201058e003874616100890cf404000387461610089021845f003874616114453c0c62a0228f5d366c52b3edc00e1d2c33d0101b34201058e6f00f5d366c52b3edd011474c4774a1c3b44b8517941ac2012f64d4132347a1 (by decide +kernel)⟩
def s333_68 : St := ((0x20410010400810410410c0041040861040041020061000001061800061c410410018408820400010000,
    0x20010010c00800410410c00410408610400410200610000010618010408410410010408c10400018204,
    0x20410010c00010410410800410408610000410200610000010618010610410410018400c3040000c200),
    0x400000000000000000000000000000000000000000000000000000000000000800000010000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x333_68 : PLift (ExclK d333 s333_68) := ⟨runQ_sound d333_right p333_right q333 t333 (exk1 x333_S10 exk0) 564
  0x8ad0f023aa0d403358c8c31f0c322f60b2425884d03738f5c3aa0d403358c322f60b2425887fa1d1852a11d800430bc9bc258874614a84d011d836830bc9bc258874614a84d011d836830bc9bc258874614a84d011d836830bc9bc258874614a84d011d836830bc9bc258858414a84d00da0c2f26f0962161052a1340368180c9bc25884d011d83680c0421126f0962134036800ecf5d11dcfb7404506b474d2874b845df038074614a84d011d8368038074614a84d011d8368038074614a84d011d836803805de16104d00da00e017785841340368180c52a11d83680c054db14a836800ecf5d11dcfb7404506b474d2874b840e01d1852a13404760da00e01d1852a13404760da00e01d1852a13404760da00e01d1852a13404760da00e01d1852a13404760da0464049860314a84760da03016bcd4db14a836800ecf5d2f644773edcf031fed01141ad1d34a1d2e1174062a0ed1b7f2c90aca26f09621d1852a13404760010f451d1862914a84d011d84c83d1474618a452a1340476016474618a44d03d007461610f401d18584180c58413404760c0433d6bcc040824c584134003b3d74d9b2f6452b11dcfb7404506b474d28735052e10ed05d00c0026900101491fe8746161052a134047613c01491fe8746161052a134047608f87fa1d1858414a84d011d823e1d1863813404760da023e18e058413404760da023e18e058413404760da023e161052a13404760da023e11d803b3d74fb7404506b474d2874b84bd9177c0e01fe858414a84d00da00e01fe858414a84d00da00e01fe858414a84d00da00e01778584134036803805de16104d00da00e01778584134036808f847600ecf5d3edd01141ad1d34a1d2e103807fa161052a134036803807fa161052a134036803807fa161052a1340368038058413404760da00e016104d011d83681190126038058413404760da023e11d803b3d74fb73c0c7fb404506b474d2874b845d018a83b405247fa1d1858414a84d011d800405247fa1d1858414a84d011d84c808f87fa1d1858414a84d011d823e1d184d011d823e1d184d011d823e1d184d011d823e14a84760cf404008f847600ecf5d366c52b3edd01141ad1d34a1cd414b843b4174030008048293ed8ea82f609bc1fe858414a84d011d8a6251c8df41d18cd832341496fa146d51a059f30bc00926b8639177c3b40da426a2b292e04a191d241a90103ed8f023aa0df43668d403358c322f60b2425887fa1d1858414a84d011d8c7e3b84df42f607fa1d1858414a84d011d934a8abcd403358c8c31f0c322c909621d1847643505454748f021fe8746161052a13404763ae208e37d0d403358c8c31f0bd81fe8746161052a134047617047a1 (by decide +kernel)⟩
def s333_69 : St := ((0x20410010c00810410410c0041040861040041020061000001061800061c410410008408820400008200,
    0x20010010c00800410410c00410408610400410200610000010618000208410410018408c30400018204,
    0x20410010c00810410410800410408610000410200610000010618010608410410018008c3040000c200),
    0x800000008000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x333_69 : PLift (ExclK d333 s333_69) := ⟨runQ_sound d333_right p333_right q333 t333 (exk1 x333_67.down exk0) 532
  0x142040014204000008800142040000c7c0000c7c0228d412f64acb45e40000220000022084c3668b2426f052a0ecc1b730c8b242b289bc14a83b30228df52f640000220a6200000883360c8d001420400142040014204001420400142040d08b291d2c52f135447b0ee026e00387ff1d2c58914bc4d511ec2014b84d412f64acb45e400a18c85d80028632176000a18c85d8002863217600772c909bc1fe858414a84d00ecdda026f096211d83b30da0cd801dcb2426f07fa161052a13403b33968b2425887fa161052a1340476336008a41acea937d517900142042f9106f3c1cb29259c74b14bc4d511ec3b809b800e1ffc74b162452f135447b08052e18aa8b2425887fa1d1858414a84d011d836801dc9bc25887fa1d1858414a84d011d83b30da0df581acbd81fe8746161052a11d807726f09621fe8746161052a13404760eccdf5022800401a0bd826f09621fe858414a84d00ecc1442f6074614a84d011d82690510bd81d1852a134047609a40681d1852a13404760ecc26901a074614a84d011d83b309a445f240074611d83b309a4338404462a45e51d34a1d2e1090c00e1fe8746161052a134047600387fa1d1858414a84d011d80681fe8746161052a13403b3240074616103b3117c9001d185840ecc338404462a45e51d34a1d2e12f6420117400681d1852a13404760ecc26901a074614a84d011d83b309a49001d1852a11d83b309a49001d1852a11d83b309a42e345e51d34a1d2e101a074614a84d011d83b301a074614a84d011d83b36f8c74614a84d06f8c74614a84d00b8d179474d2874b8420101a074614a84d011d83b309a40681d1852a13404760ecc269240074614a84760ecc269240074614a84760ecc2690b8d179474d2874b840681d1852a13404760ecc0681d1852a13404760ecdbe31d1852a1341be31d1852a13402e345e51d34a1d2e1080462a177c08a41acea93504c8d1e8407737f8c3c2cb896c20107aa1d4058e14d04da12003bd170446e3c08ea83500cd63230c7c30c8bd82c9096213400890000c7c0000c7c0000c7c0934c321fe858414a84d0022424d30c87fa161052a134008931f906b3aa4df50000c7c3ae000031f0a620000c7c336007737f8b2e2718804163853413683bd0fb09c625b0750120063911b8bd826f09621fe858414a84d0022407726f09621fe8746161052a13404760ecc08901dc9bc25887fa1d1858414a84d011d83b302240040bc85c141acea937d407737d09bc25887fa1d1858414a84d011d83b30224eb83504c8d1e840091740300 (by decide +kernel)⟩
def s333_70 : St := ((0x20410010c00810410410c0041040861040041020061000001061801061c41041001840882040001c200,
    0x20010010c00800410410c0041040861040041020061000001061801061c410410018408c30400018204,
    0x20410010c00810410410800410408610000410200610000010618010618410410018408c3040001c204),
    0x800000000000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x333_70 : PLift (ExclK d333 s333_70) := ⟨runQ_sound d333_right p333_right q333 t333 (exk1 x333_66.down (exk1 x333_69.down (exk1 x333_68.down exk0))) 598
  0xea72f600003a9cbd80000ea72f600003a9cbd885089c1259c7ff1d2c58914bc4d511ec36d03c808d8f449c1259c7ff1d2c5d4162452f135447b03c81b72b3c9c11ffc62e175058914bc4d5022830005247ff1d2c58914bc4d511ec1491ffc74b162452f135447b05247ff1d2c58914bc4d511ec08a0c002010000ea72f60a620000ea72f60cd841acdf532340003a9cbd831f800a0ef05c11e84121271896c1d40633172448003541bc3c08ea83668bd82c9096214a82ff02244cd3668d403358c8c31f0c3218a45cf14a84d00bfc0d5001420400142043710bdd1d2c62e14bc4d511ec26e02381491ffc74b162452f135447b08052e135040050810a6200142043ae000508105df001420418e400508105c123603091764dfe2cb89c62010633172458e14d04da024dda537f8b2e25b08041d40633172458e14d04da12003c317d05d93c30eb22cb89c62010633172458e14d04da024c95f2cb896c20107501638534136848002243c38ae4b2425887fa1d1858414a84d011d846e2f609bc25887fa161052a1340bc137d07fa18a458414a84d00c1874618a452a13404760ecc19e0c1874618a452a134047615003061d1862914a84d00c18746161052a1340306161052a13414773edd011474c4774a1c3b44b84bc60f0c26913702012f645d00c000893bfcdf426f09621fe8746161052a1340476022446e2f609bc25887fa161052a134008904849bc258874618a44760c1874618a452a134047609a408906792e113702012f645d00c000d541acd4132347a18fd0df43500cd63230c7c30c87fa1e8058414a84d0035036900240f345e400903901496eecdc902243c309a8dfe30f0b2e271896c201079a1d4058e12001493cec3ec18f40e30da426a37f89c625b08041ea8750163853412004d22b509c614d04da3b84dfe2f888041e68750163853413684801399bb630f09c625b075013684800fb09bc258874618e04760a747461340e55161052a13404760da0e55161052a13404760da0810404506b474d28709a41491fe8746161052a134047613ad28708040e3257cb24258852a13403c2257cb24258852a13403c20d5858414a84d011d83c20d5858414a84d011d83c20d5858413404760f080400d5858413404760f08c253d74d9b3edd01141ad1d34a1c26905247fa1d1858414a84d011d886a1fe858414a84d011d83c20d5858413404760f0835616104d011d83c20d5858413404760f080400d5858413404760f08c253d74d9b3edd01141ad1d34a1c2010fb09bc258874618e04760a74746134029d1d184d00a747461340810404506b474d28705247fa1d1858414a84d011d84eb4a1c201039008a1e84c112f884801ce05df4b860893ac8be21d404da12010d432362a037f896c201079a1d4058e14d04da12009ae15151dc3c308041ea8750163853413684803ae1179350400903cc693 (by decide +kernel)⟩
def s333_71 : St := ((0x20410010c00810410410c0041040861040041020061000001061801061c41041001850c82040001c300,
    0x20010010c00800410410c0041040861040041020061000001061801061c41041001850cc30400018304,
    0x20410010c0081041041080041040861000041020061000001061801061841041001850cc3040001c304),
    0x800000000000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x333_71 : PLift (ExclK d333 s333_71) := ⟨runQ_sound d333_right p333_right q333 t333 (exk1 x333_S9 (exk1 x333_70.down exk0)) 606
  0x2427a3c08ea837d0c8c31f0c322f60b2425883b3038c0d301dcdfe30f0b2e25b08041d4058e14d04da12003bd03b4c2a37f8b2e2b50804163853413683bd03b4c2a37f8b2e2b50804163853413683bd03b4c2a37f896c2010750163853413684800ef409330a8df425887fa1d1858414a84d011d83b30224c0205ee07a37100044d290d418a826a3ac896c1d4053413684800ef40ed024c0042fa474613404760ecc0e32fa474613404760ecc0e32fa44760ecc0e32fa44760ecc0e3509cbe911d83b3038dba20100be90ecc0e36e74f5d366c4773edc52b40451d34a1d2e11f8c201170506b2f64c8d26f5d9b2f60b2426f09b61fe8746161052a134047603cceff37d09bc26d89621fe8746161052a134047602240d53cecdf426f09b625887fa1d1858414a8476022469345e4d411e842f11870dfe30f0b2e25b075018cc5c912002f91870dfe30f0b2e25b075018cc5c912002f917d0f0c3ac87aa1d005d913682f96e60dfe3690b2e2b5063317643091870dfe30f0b2e25b0633120061c37f880418cc5d916385340c2400426f47a11d1c81537f88041ea874016385341368309170633b3ac8dfe2b5096c20107aa1d4058e14d04da12002f16e4cdfe2cb8ad41ea874018cc534177d06b350541d30c8bd81d185cf11d82ff0bbc69345e407b185db8e13d435b50605c00bc426a039008a3c08ea837d0d9a3500cd63230c7c30c8bd82c9096214a84d020a4fb63aa0bd813404766e24ea837d0bd81fe874616104766e10df42f607fa1d1858411d800481d4b2425887fa1d1858411d8004144c9bc258874614a84d011d8269144c9bc258874614a84d011d8269144c9bc25885c014a84d011d826910011d34a1d2e105247fa1d1858414a84d011d81491fe8746161052a1340476504c7fa170058414a84d011d8400474d2874b8420103542f100108151d185c014a84d011d82692054746170052a134047609a48151d185c014a84d011d826910011d34a1d2e120547fa170058414a84d020547fa170058414a84d020547fa170058414a84d010011d34a1d2e1080451326f09621d1852a134047609a451326f09621d1852a134047609a40fe26f09621d184d011d8400474d2874b841491fe8746161052a134047605247fa1d1858414a84d011d94131d184d011d8400474d2874b8420117400d50c0008a3aa461781c014950385e5202c00446205d00c0026a039008a4748df42c90aca26f09621fe874616104d011d8eb841ae2963aa0bd82b289621d1852a13404764350d416de8df430c8bd811d8cd83738f5c3aa0c322f609621fe8746161052a134047626b861720b81490d6c71b00249ae17002f109a80d50228aca4b81286474917841a90103ed8f023aa0df43668d403358c322f60b2425887fa1d1858414a84d011d8c7e2ec8df43500cd630c8bd81d184d011d85df185cdf43500cd63230c7c30c87fa161052a13400f31e8434b (by decide +kernel)⟩
def s333_72 : St := ((0x20410010c00810410410c0041040861040041020061000001061801061c41041001850c82040001c304,
    0x20010010c00800410410c0041040861040041020061000001061801061c41041001850cc3040001c304,
    0x20410010c0081041041080041040861000041020061000001061801061c41041001850cc3040001c304),
    0x800000000000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x333_72 : PLift (ExclK d333 s333_72) := ⟨runQ_sound d333_right p333_right q333 t333 (exk1 x333_65.down (exk1 x333_71.down exk0)) 506
  0x240098a1d1dc46089c625b07aa1d4058e13684803da0b2e2b509c625b07aa1d4053413684800210f682cb8ad4271896c1ea875014d04da1200084266cc3c2cb89c61368084266cc3c2cb89c613680840fecdfe1368f682cb8ad425b0534136848002103f19070b2e25b04da12000841848004048496218a447607cc05918a44d001e9d9616104d011d826901e81763edd1d3404528700387fa161047607cc05918a44d001e800e16104d011d807a05d8fb7474d0114a1c201144c962134047609a41f31b0447609a407a1b0447609a407a05d8fb7474d0114a1c00e1fe858411d81f31b047fa161007a1b04584134007a05d8fb7474d0114a1c2010d2c5d02b2cea94b84c8d26f47a11d1d17941acd4100c4d403358bd82c9096213402f001e8dbf3668bd82c909bc258852a0bc007a36fcd9a2f60b2426f096214a82f001e93ff00c4bd82c9096213402f001e90d41d197e730f09c625b04800d502fa0210b5d41ac7383504fb732340313500cd62f60b2425884d00bc007a31f820c201058e14d04da0d502fa021020c201058e14d04da0d502fa02109ae00c4804163853413683540be808400c4804163853413683540be808426b8031201058e14d04da0d502fa0210031201058e14d04da0d502fa02106122090f6100c474614a84d011d834a0bc026901e828e4b840311fe84d00d282f001e828e4b8420131f8acb3aa51792704031201058e14d04da0d502fa0210031201058e14d04da0d502fa02108243d840311d1852a13404760d282f009a407a0a392e14fe820131f8ea945e49ae41acd410830804163853413683540be80840830804163853413683540be808413852e145e40311fe858414a84d00d282f001e829837d43e200c4804163853413683540be80840fc40311fe852a134034a0bc007a00c47fa14a84d00d282f001e8031134034a0bc007a00c44d00d282f001e8031134034a0bc007a010003113402f001e8bf30d8012b00c44d00bc08243aa4f031fec07b3d74d9b3edd01141ad1d34a1c58900c47fa161052a134034a0bc007a00c47fa161052a134034a0bc007a00c4584134034a0bc007a56785840bc007a4fd4fb740451d34a1d0d44b851790a60df50804bd93504c8d1e845c10354860477118237f8c3c2b509c620107aa1d0058e14d04da1a4c3ec271896c1d4048003b46399110c322f60b242b28a6a26f09b625887fa1e80746161052a13404760f0c021 (by decide +kernel)⟩
def s333_73 : St := ((0x20410010c00810410410c0041040861040041020061000001061801061c41041001870c82040001c304,
    0x20010010c00800410410c0041040861040041020061000001061801061c41041001870cc3040001c304,
    0x20410010c0081041041080041040861000041020061000001061801061c41041001870cc3040001c304),
    0x800000000000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x333_73 : PLift (ExclK d333 s333_73) := ⟨runQ_sound d333_right p333_right q333 t333 (exk1 x333_64.down (exk1 x333_72.down exk0)) 236
  0x2400031f000031f000031f000031f081f6d70d9f3514b292b3c7ff162452f6d5db523c3096c0ef430400a472f3c30c3c0ef430400a49ae1ce0acf162452f135447b1e480051e540d509a906b3aa4df52f6400031f0a620000c7c33604f503941ee038c3b409a8df43668d4030c8b242b289bc25884f5278460d022430009a8d9a3500c322c90aca25885b83c089bc25888a13668c322c90962207e0662b5096c1d4063314d048006dcd9f2b3c9c11d2c5d414bc47b0c101b7367cacf270474b162452f135447b1e481b72b3c9c114bc3b806dcacf270452f0ee07921adc5d00390dc930f0ad4271875012006930228edc2b509c618cc4806d34d9f2b3c9c11ffc58911ec1b7367cb292b3c9c114bc79206dcacf270452f0ee01b72b3c9c114bc3b81e486b717400e406dcc3c2b509c625b05341200693022873819ec60d02243003500c322c90aca25885c119ee061173c3003500c322c90aca25880f309a906b3aa4df52f6605c4a191784040fb63aa0c322f609bc2588a6213d40e507b80e30ed026a4040ea837d0d9a30c8bd82c909bc2588cd832340091e8435a (by decide +kernel)⟩
def s333_74 : St := ((0x410010c0081041041040041040061040041020041000001041801061c41041001870c42000001c304,
    0x410010c0080041041040001040061040041020041000001041801061c41041001870c43040001c304,
    0x41001080081041041000041040061040041020041000001041801061c41041001870c43040001c304),
    0x20000000000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x333_74 : PLift (ExclK d333 s333_74) := ⟨runQ_sound d333_right p333_right q333 t333 exk0 1
  0x4 (by decide +kernel)⟩
def s333_75 : St := ((0x410010400010410410400410400410400410000410000010410000004410410000104410400004104,
    0x410010400010410410400410400410400410000410000010410000004410410000104410400004104,
    0x410010400010410410400410400410400410000410000010410000004410410000104410400004104),
    0x4000000000000000000004104)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x333_75 : PLift (ExclK d333 s333_75) := ⟨runQ_sound d333_right p333_right q333 t333 (exk1 x333_S11 exk0) 429
  0x1c293aa052a11d825a08014a911d82f0080012b247834a0bc063f3d74f033edd01118e84d011d834a0bc025a080012b247834a0bc084214a82f0096a2be2f604760bc02b482602b4096866719114a411d82f008001993504c8d30ccd9b37d4ea93d74f033eddc242c909620d282f00ad020018fcf5d04ad48b20e034a0ad025a1849c1f0ad0ddd053866c096819935042f10ad4df52b2cea9366cc912704804163863f3d74f033edd01141ad286474917870684d00d28252313434a0bc0c483c0cf5d40445f918e84d00d286353d74252705452a0d285090358bd80ad020082602b43774c4d0d282f01410d410ad4d9b37d47fb3aa4c483c0cf5d404425b41ad1d245e0fbb1d2c00420f4ea8161052a0d282f00ad025a0948de70d282f020f45840bc02b413fcf033edcf5d4045c0b13402f0096891e0d282f018d4f5d3edc252527c5840d282b4210852a0bc025a18c079d52542b40968c3e379c34a0bc0248366cb2537d4c3326f4ea93c0cd4a2b5083d161052a0bc02b4096949a2f6052a0bc02b40968200827452a0bc02b4199c06337882b409682843234d4130ccd9b37d4ea913fcf033edcf5d404506b001028e18e84d00d2825a18d4f5d3234d4a04ac310138404020e034a0ad025a1848c430ad0ddd05384fa0968dd830cc2f10ad4df52b2cea9366cd411e84c91270480416386353d74f033edc2520a39c0114a82f006a06301e74c430ad029830fa0980968248366cb250ad4df530cc9bd1e84ea90c2cf033234d4a2b5074b04ac00405389190358bd809682000100d41199c644138549509686c62b2c20a30d09621b18acb2f64d413234c33366c34b0bc4b2916242b918c20980ad025a1384c8d26f4ad40100d41199c644138548624648330ae54812c9434b0bc496c120020a6c0896211407b618489c31d19bed09acddd2d101a82eb42f002404d101f052b05389192d38428024000914ac4d111dc34b0bc45851e847470ad425b08047fb2b2c9bd258cb252f64d413234c33366cdf53aa4f033edcf5d404506b45e51d34a1d2e1 (by decide +kernel)⟩
def s333_76 : St := ((0x41001040001041041040041040041040041000041000001041000020841041000810c410400004104,
    0x41001040001041041040041040041040041000041000001041000000c41041000010c41040000c300,
    0x410010400010410410400410400410400410000410000010410000204410410008104410400008304),
    0x100)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x333_76 : PLift (ExclK d333 s333_76) := ⟨runQ_sound d333_right p333_right q333 t333 exk0 550
  0x1000400101532c90aca1d1852a13404760ad0200054cb242b2874614a84d011d82b4080021126f0962134047608449bc25884d011d805e1d1858413404760ad0200017874616104d011d82b4080005e1d1858411d82b409682007108fb7404506b45e51d34a1d2e100843b4001014e1d1858413404760ad0200053874616104d011d82b4080014e1d1858411d834a0ad025a080012b05d87460d2825a11ccf5d3c0cfb7404506b4a191d245e01532c90aca1e804d00ad025a095c34a0968176404506b3eec74b711cb24258874613402b4080063a14a84d00d2825a380101141ad1783d9880431c0aca2588746161052a134034a0ad020031c0aca2588746161052a134034a0ad02000948c702b289621d1858414a834a0ad025a08004733edcf5d404506b053874616104d00d282b4094814e1d18584134034a0ad04733edcf5d404414e1d18584134034a0ad012b095c7460d2825a11ccf5d3c0cfb7094828e05385840d282b4096830b3c0cc8d352874b11ccfb73d7501141ad179474d2874b84021035400404849bc258874611d80d404849bc258874611d80d4192474611d825a0800dfb3edd01141ad28604849bc25887a014a825a08000d43c107a014a84d005d901141acfbb1d2c05e14a84760ad0200017852a11d82b4080012637c405e14a84760ad020019242b409686490ad025a52f4d9b37d4ea93edcf03404506b45e080416380591d184d001647461340df1017874611d825a080054f017874611d825a08004ff3c0c0d53d74fb7404506b00100591d184d037d8fb70498df1211c804153c05e1d184760968200017874611d825a08000db018c05e1d1847609682003878c333504c8d366cdf505385890ae405e1d1847609682000100d41199c0db018c05e120020a05385890ae44501ed83a14d9042802400591d182931e8452b134447716388471fecacb26f49632c94bd93504c8d30ccd9b37d4ea90354f5d3edcf03404506b45e51d34a1d2e1054cb242b2874614a84d011d82b408001532c90aca1d1852a13404760ad0200192474611d825a0800dfb3edd01141ad286054cb242b287a013402b40968f041e8052a1340176404506b3eec74b017852a11d82b4080005e13404760ad025a0801c380498df101784760ad020031486490ad025a52cc6490ad025a52f4d9b3234df51344ea93edcf0314ad01141ad1783d9880416380591d184d001647461340df1017874611d825a080054f3d74fb7404506b0164746134012637c40591d184d0153cf5d3edcf0340440591d184d037d8fb70498df1211c804153cf5d3edcf03404506b45e51d34a1d2e10ed002118a85d0 (by decide +kernel)⟩
def s333_77 : St := ((0x41001040001041041040041040041040041000041000001041001021c41041000810c410400004104,
    0x41001040001041041040041040041040041000041000001041000001c41041000010c41040001c304,
    0x41001040001041041040041040041040041000041000001041001020441041000810441040001c304),
    0x100)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x333_77 : PLift (ExclK d333 s333_77) := ⟨runQ_sound d333_right p333_right q333 t333 (exk1 x333_75.down (exk1 x333_76.down exk0)) 306
  0x24004054cb242b28746173c52a13404760ad0200054cb242b28746173c52a13404760ad02000a749bc258874613402000a749bc258874613402000178746173c58413404760ad02000178746173c58413404760ad02000178746173c58411d82b4096820004ac05e1d185cf11d825a0800c163d74f033edd01141ad179474d2874b840040bc40211a4c004177c004001017b26f09621d184760bc017b26f09621d184760bc041426f0962096820004ac41426f0962096820021f84d00bc025a21f84d00bc025a21f84d00bc025a19b02b409681993504d9b37d4ea93d74f033edd01141ad286474917837b09bc25887a014a82f0096820017e4dec26f09621e8052a0bc020010509bc258820000ecf5d404425b41ad1d23eec74b08449bc25884d011d95a814a84d0096805e14a8476080012b246452a0bc14ae3aa4f033edd01141ad1783d9880408449bc25884d011d821126f0962134047610509bc258825a080041426f0962096820000ecf5d3edd01141ac21126f0962134047608449bc25884d011d812b24649bc25884d00bc020000ecf5d3c0cfb7404421126f0962134047604acd2e26f096211d82f0096805e11d82f0080005e11d82f0080005e11d82f0080006331982b409680223234d41366cdf53aa4f5d3c0cfb710509bc258825a080003b3d7412b0c40414258825a0801c2e3aa47a12704804163803b3d74f033edd01141ad179474d2874b843b400240d500845c1 (by decide +kernel)⟩
def s333_78 : St := ((0x410010400010410410400410400410400410000410000010410000208410410008200410400008004,
    0x410010400010410410400410400410400410000410000010410000208410410000208410400004200,
    0x410010400010410410400410400410400410000410000010410000004410410008208410400008200),
    0x200000000008000000000000004)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x333_78 : PLift (ExclK d333 s333_78) := ⟨runQ_sound d333_right p333_right q333 t333 exk0 446
  0xd30dfe2f88ad425b075014d04da12002be082834c2b2896214a84760d6425c173c4d011d83590968200038cc5716102b4038c08b3c0cf5d3edc34c2b5096c1d2c53411ec26408282572b5096c1d405341200264082887e16384da0af8264022cf033d74fb7404506b4a191780560aca258852a0d64200038ce0a16104d00ad00e300ece0a16104d00ad00e31b40f030d68f5d404425716102b4096825716102b409686d03c0cf5d095c5cf09680e31b40f0300ec25716102b4096825716102b4096825716102b4096a2c8366cdf53aa46d03c0c35a3d7501141ad1d245e0fbb1d2c34c2b5096c1d4053413684800560aca258852a0d64200038c25c173c4d00d6425a038c08b3c0cfb70d30ad425b074b14d047b099020a095cad425b075014d0480099020a022cf033edd01141ad1788f58c3c2f88ad425b0750163853413684800af820a8fe4aca25885cf161052a0d642b408000e309705cf134035909680e3153c5cf153c5cf315c52a09680e3315c52a09680e3018cc660ad025a1b2cc8d3504d9b37d4ea93c0cf5d3ede45830f0be22b5096c1d2c58e14d047b0af8264082825730f0be21d40480099020a00ec9a530f0be2099020a153c5d4042053412002640828c5714a825a038c04035040db018cc660af82640740c333504c8d366cdf53aa4f030d68f5d3edd01141ac0040970bd8161052a13403590ad025a08000e32504bd8161052a0ad02002504bd814a835908000e38b0cbd8096820031982b40968248366cdf53aa4f033d74d4a09705cf134035909680e3022cf03315c5840ad00e3315c5840ad00e3315c5840ad00e3018cc5716102b4038c0223234d41366cdf53aa408b3c0cf5d3eddc332f8858e14d04da0af820a00ed4c72504be216385340af820a53089412f88534099020a02401a811909412f882640829c4c37d47fb1e8452b3aa45d03c0c4d10d68f5d352874b095cad425b075014d0480099020a022cf0300ec10816384800af820a042058912002b90828c5716102b4038c0403504063042058e120026408280223234d41366cdf53aa408b3c0c35a3d74fb7404506b45e51d34a1d2e1 (by decide +kernel)⟩
def s333_79 : St := ((0x41001040001041041040041040041040041000041000001041000020c410410008200410400008004,
    0x410010400010410410400410400410400410000410000010410000208410410000208410400004204,
    0x41001040001041041040041040041040041000041000001041000000441041000820841040000c200),
    0x8000000000000004)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x333_79 : PLift (ExclK d333 s333_79) := ⟨runQ_sound d333_right p333_right q333 t333 (exk1 x333_78.down exk0) 454
  0x26a8dfe2f88ad4271853413682be08281582b2896214a835908000e30560aca258852a0d64200038c1582b2896214a835908000e300ec1582b2896214a8200038c1582b2896214a8200038c6d52b2896209682001b54aca258825a0801bf2036c6d52b2896209682000088d413234c33366cdf53aa4f030d68f5d404506b474917826a8dfe2f88ad4271853413682be082a0a230f0be22b509c6163853413682be0829c5b2b509c614d04da0560aca258852a0d64200038ce0516104d00d642b40968c5716102b4038c08b3c0cf5d3edc1582b509c614d047b099020a34b89c625b058e12002be099003b042058e12002be082808b3c0c35a3d74fb7404506b45e51d34a1d2e10d30aca258852a11d83590d30aca258852a11d83590d30aca258852a11d83590d30aca258852a11d8359315c5840ad00e3022cf033d74fb7404506b4a1917823247a0161052a13403590ad025a038c5f923247a0161052a13403590ad00e303447a0161052a0d642b400ecbdf1e8058414a82b42f7c7a014a80e30bb47a00bb47a070404fa036c2ed1e800223504c8d30cc2b5366cdf53aa4f030d68f5d404425b41ad1d245e0fbb1d2c1582b2896214a835908000e30560aca258852a0d64200038c1582b2896214a835908000e30560aca258852a0d64200038c08b3c0cfb7404506b45e092330c8bd81d18359080092330c8bd81d18359080092330c8bd81d1835908000d130c8bd80d6425a080003b2694c322f6025a08009a530c8bd80968200315c52a09680e3315c52a09680e3036c06313e82b409681d030ccd413234d9b37d4ea93c0c35a3d74fb7404506b0bf074616104d00d642b40bf074616104d00d642b403445840d642b4038c03b315c5840ad00e3022cf030d68f5d3edd0110bf074616104d00d642b4381458413403590ad025a315c5840ad00e3022cf033d74fb703445840d642b409680e300ecc3916102b409680e37158f030d68f5d1d2c1582b2896214a835908000e3022cf0300ecc5716102b4038cc5716102b4038cc5716102b4038c063315c58409680e30088c8d3504d9b37d4ea9022cf030d68f5d3edd01141ad179474d2874b845c1002462a (by decide +kernel)⟩
def s333_80 : St := ((0x41001040001041041040041040041040041000041000001041001020c41041000820041040000c004,
    0x41001040001041041040041040041040041000041000001041000021c410410000208410400004204,
    0x41001040001041041040041040041040041000041000001041000000441041000820841040001c204),
    0x4)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x333_80 : PLift (ExclK d333 s333_80) := ⟨runQ_sound d333_right p333_right q333 t333 (exk1 x333_79.down exk0) 385
  0x400114b82c90aca26f09621d1852a11d83590ad14b82c90aca26f09621d1852a11d83590ad00fe26f096213404760d640fe26f096213404760d642fc1d1858413403590ad02fc1d1858413403590ad0c391d1858411d83590ad025a080010816104760d642b40800bf33d74fb7404506b45e51d34a1d2e117040d5001069382b0dfe30f0ad425b075014d04800af94b82c90aca1d1852a13404760ad020052e0b242b2874614a84d011d82b408000fe26f096213404760d640fe26f096213404760d640fe26f096213404760d640fe26f096213404760d65c6026f09620d6425a080010816104760d642b40800bf33d74fb7404506b45e51d34a1d2e1035614c37f8be22b509c61d4053413684800af820a054cb242b287a013402b4096a1471e8052a13400e305d901141acfbb1d2ce1430f0be2271896c1368480082829d2b5096c1d4058e14d04da12002be0828e14271896c16384da12002be13ac58411d83590ad0200038c4eb16104760d642b408000e302185840ad00e3022cf033d74fb7534501141ad179474d2874b84693001031526f096216104d00d642b4080031526f096216104d00d642b4080031526f09620d6425a0800e0f04204d011d83590968200022cf033d74fb7404506b4a191d245e031526f09621e8052a0968200829c7a014a84d00d64176404506b3eec74b03f89bc25884d011d83591b6852a13404760968200380101141ad1783d9880403f89bc25884d011d835903f89bc25884d011d83590c549bc258835909682007144fb7404506b03f89bc25884d011d835904980fe26f096213404760d6408b3edcf0340440fe26f096213404760d64e0f1b684d011d83590968200022cf033d74fb7049828e0c549bc258835909682002fccf5d3234d4a022cfb73c0d01141ad179474d2874b840d518a85d000243b4 (by decide +kernel)⟩
def s333_81 : St := ((0x410010400010410410400410400410400410000410000010410000208410410008208410400008200,
    0x410010400010410410400410400410400410000410000010410000208410410008208410400008200,
    0x410010400010410410400410400410400410000410000010410000208410410008208410400008200),
    0x410010400000000000000000000000000000000000000000000000000000400000000000000000000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x333_81 : PLift (ExclK d333 s333_81) := ⟨runQ_sound d333_right p333_right q333 t333 (exk1 x333_S12 exk0) 528
  0x10e2d1e805cf14bc304038c0891b68629173c25a08000f914bc0900358bd80ad020038a02b4080045504d40e302242483504bd9366cdf514acea93c0cf5d11ece230ad025a0c400f914bc0903b98bd8096820007f425c0ee025a038cdd8366cc3337d452b3aa47a13c0c8041639c8d1fe85cf096808902400d62f602b408009af1e806290ad0089018dc3d18a45cf1ff01fd20cc2b4080056815789624f206da09682000894acb258cb2511dcbd930cc5853234d41366cdf514acea90358bd80ad020003e452f0ee02b4022406338643b809680891b2cc8d3504d9b37d409011e09140358bd80ee0200022406338643b802246cb3234d41366cacb096cb2916242b982c43b80ad00890100d41018c4fa0ad025a1910c331b2cc8d3504d9b37d452b3aa4f033d74fb724b42b40801c880c400f96c1cbd871e41fd5089c83173c20002242483504d9b30ccbd937d4ea91e8452b3c0c80416380f914d009006a00d62f602b40800e280ad02001154135038c0890920d412f64d9b37d47a114acea90358bd80ad020003e452f0ad0200036c135038c0890920d413234d9b37d409006a0aea71f84784f2031a0358bd81550d9b26f4963096c2012ca45890ae41350ad0200038c08904d40e30225bf73234d41243c45507f46444cf01bc0f10135038c13f2c942b5096c2012b50309024c2483504c8d30ccbd91614d9b37d47fb1e8452b3aa4f033d7474b11ec0f914d00900358bd80ad020007f43470ad025a3e2cd9b30ccdf514acea90c40ee62f6025a08001fd03e452f3878d9b30ccdf502400c211e09140358bd80800554366cacb096cb290ae41fd533004053943c420cc20009fc56838640893e18b2511dc2012f642b5096c9c10ee00e818acc8d366cd4130ccdf51d1c52b3aa47a13c0c80416380d62f602b408009af1e806290ad0089018c9280c2425a02244693234d41366cdf5024031a1730bd80968200018c9280c2425a02244693234d41366c9bd2ca45890d1c2b40968040350406324a030909680891910c3311a4c8d3504d9b37d452b3aa400402404780c689140358bd808000403504554366cacb26f425b2ca45890ae43470ad025a6fdcc8d0100d41243c1fd1910063115448015a055e25893c80c683a106a07462ba87a151f01a8538020002240e50d6817b0ed018a1741c6501640e50aec1bc02243c4096c3d8129427f11e0009096c201039008a0ad45d00ed035a0c0062a1e847471fecacb26f49632c944772f64d413234c331614d9b37d452b3aa4f033d74fb7404506b (by decide +kernel)⟩
def s333_82 : St := ((0x410010400010410410400410400410400410000410000010410000208410410008208410400008200,
    0x410010400010410410400410400410400410000410000010410000208410410008208410400008200,
    0x410010400010410410400410400410400410000410000010410000208410410008208410400008200),
    0x400000000000000000000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x333_82 : PLift (ExclK d333 s333_82) := ⟨runQ_sound d333_right p333_right q333 t333 (exk1 x333_81.down exk0) 576
  0x1025c1d185cf0ee030409680e30e700e30224e3c26f09621fe87a009682000d4452f0c1025a02243512f603040ad025a08000893d283b80c102b409683510c1025a02241993504d9b37d4ea93c0cf5d3edd4f9173c304038c08972d47a014d030909680890d4452f0c1025a02241a80d44bd80c102b4096820002243510c102b4096808904d42b409680e30224135038c0891ac8c8d3504d9b37d47a13aa4f033d7474b24b44800ad020024dc52f0ad025a24dcbd80ad025a08009370ad025a8544d9b37d4ea93c0c58e7298534120025a08020c02f604800ad025a38f09bc25882b4096820019b02b409681993504d9b37d4ea90d44bd80c102b409682000225c6a14bc2b409683510c1025a02241993504d9b37d5cb006a031a82ecbd8080008972ac3040664d41366c9bd1e847472ca463316243bd19b02b40968e3719114f40c102000224568173096209682000e845cc096820014ec9bd2b2cb2511dcbd93234c33350466c0ad025a374cc8d0664d41366cdf53aa4f033d74fb7404506b4a191d245e000472843b8080008990845cf0968200038c0f914bc0900358bd80ad020009842b408000e30224261038c0891410d41366cdf514acea93c0cf5d82d85cf09680890c41c9c09682000bb4ea91e84f0320102611e800e302240900358bd80ad020009842b408000e30224261038c0891410d41366cdf514acea90358bd80ad0200098452f0ad0200038c089036c261038c0891410d413234d9b37d409011e031a0984bd8038c0891550d9b26f425b2ca45890ae5c970ad02002720261038c0896fdcc8d2f64d41243c1fd036c261038c08920a4bd91410d413234c331614d9b37d452b3aa4f033d7501141ad1d245e0fbb1d2c47b00100040970746173c3b80c1025a038c39c038c0892f687fa1e8041914bc30409680891064bd80c102b409682000224f4a0ee03040ad025a018c4190c102b409680891b2cc8d3504d9b37d4ea93c0cf5d3edce2d1e805cf14bc304038c08924b458e0ad020024c852f0c1020002249322f603040ad020002249320c102b4080008911540db04d40e302246b23504c8d2f64d9b37d4ea93c0cf5d11ece230ad025a0c4041914bc30409680897248bd80c1020002241fd106430409680897018d9b30ccdf53aa47a13c0c80416394ea16385340c102b40224bd52f605340ad020026bc7a018a42b4022406337883090ad025a02244693234d41366cdf53aa54ef0010747175030411e031a1730bd808000db018c4190c240897018c333504c8d366c9bd096cb2916242b910643040ad025a022404035040db018d490096820015a0adb25882b408003a12b6c2b4080053626f4acb2c944772f65c0630ccd413234d9b37d4ea93c0cf5d3edd01141ac00945e51d34a1d2e1 (by decide +kernel)⟩
def s333_83 : St := ((0x410010400010410400400400400410400410000410000010410000208410010008208410400008200,
    0x410010400010410400400400400410400410000410000010410000208410010008208410400008200,
    0x410010400010410400400400400410400410000410000010410000208410010008208410400008200),
    0x10000000000000000000000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
def x333_83 : PLift (ExclK d333 s333_83) := ⟨runQ_sound d333_right p333_right q333 t333 exk0 70
  0x3918746173c4760d642ff08000893918746173c4760d642ff080008921bc746173c3b30d642ff038c08921bc746173c3b30d642ff038c08921bc746173c3b30d642ff038c08921bc746173c3b30d642ff038c08953f83b309680e339043590968089390435909680893148ea93d74fb7404506b45e51d34a1d2e1 (by decide +kernel)⟩
end MixSeven
namespace MixSeven
open AddSeven
def a333_0 : ℕ := 0x70e1c3f8f1e03870e1fc78f01c3870fe3c780e1c387f1e3c78f1e3c070e1fc78f1e03870fe3c78f01c387
def a333_1 : ℕ := 0x30e1c3b8f1e03870e1fc78f01c3870fe3c780e1c386f1e3838f1e3c070e1fc78f1e03870fe3c78e01c387
def a333_2 : ℕ := 0x30e1c398f1e01870e1fc78f01c3870fe3c700e1c306f1e383871e3c070e1fc78f1e03870fe3c78c01c387
def a333_3 : ℕ := 0x3061c398f1e01870e1dc78f01c3870de3c700e1c306f1e301871e3c070e1fc78f1e03870fe3c70c01c387
def a333_4 : ℕ := 0x1061c39871e01870e1dc78f01c3870de3c700e1c304f1c301871e3c070e1dc78f1c03870fe3c70c01c387
def a333_5 : ℕ := 0x1061c39871e01870e1dc78f01c3870de3c700e1c304f1c301871e3c030e1dc78f1c03870fe3c70c01c386
def a333_6 : ℕ := 0x1060c39871e01870e19c78f01c3870ce3c700e1c304f1c200871e3c030e1dc78f1c03870fe3870c01c386
def a333_7 : ℕ := 0x1060c38871e01870e19c78e00c3870ce3c700e18304f1c200870e3c030e1dc78f1c03870fe3870801c386
def a333_8 : ℕ := 0x1060c38871e01830e18c78e00c3860ce3c600e18304f1c200830e3c030e1dc78f1c03870fe3860801c386
def a333_9 : ℕ := 0x1020c38871e01830e18c38e00c38608e3c600e18304f18200830e3c030e1cc78e1c03870fe3860801c386
def a333_10 : ℕ := 0x1020c38831e00830e18c38e00c38608e38600e18204f18200830e3c030e1cc38e1803870fe3860801c386
def a333_11 : ℕ := 0x1020c38831e00830e18c38e00c38608e38600e18204f18200830e3c01061cc38e1801870de3860801c304
def a333_12 : ℕ := 0x20c38830e00830e18c38e00c38608e38600e18200e18200830e3801061cc38e1801870ce3860801c304
def a333_13 : ℕ := 0x20c38830e00830418c38e00c38608638400e18200e18200810e3801061cc38e1801870ce3060801c304
def a333_14 : ℕ := 0x20c38810e00830418c30e00438608638400e10200e18200810e3801061cc3861001870ce3060801c304
def a333_15 : ℕ := 0x20438810e00830410c30e00438608618400e10200e10200810e3801061c43061001870ce3060801c304
def a333_16 : ℕ := 0x20438810e00830410430c00410608618400e10200e1020081063801061c43061001870ce3040801c304
def a333_17 : ℕ := 0x20438810e00810410410c00410408610400e10200e1020081063801061c41041001870ce3040801c304
def a333_18 : ℕ := 0x20438010c00810410410c00410408610400410200e1020081061801061c41041001870ce3040001c304
def a333_19 : ℕ := 0x20410010c00810410410c0041040861040041020061000001061801061c41041001870cc3040001c304
def a333_20 : ℕ := 0x410010c0081041041040041040061040041020041000001041801061c41041001870c43040001c304
def a333_21 : ℕ := 0x41001040001041041040041040041040041000041000001041001061c41041001870c41040001c304
def a333_22 : ℕ := 0x41001040001041041040041040041040041000041000001041001021c41041000820841040001c204
def a333_23 : ℕ := 0x410010400010410410400410400410400410000410000010410000208410410008208410400008200
def a333_24 : ℕ := 0x410010400010410400400400400410400410000410000010410000208410010008208410400008200
def a333_25 : ℕ := 0x410010400010010400400400400400400410000410000010410000208400010008208410400008200
theorem o333_25 : ExclS 3 a333_25 :=
  orb_end (p := 3) d333_right ⟨rfl,rfl,rfl⟩ (o := 0) (by decide +kernel) (by norm_num) (by decide +kernel)
theorem o333_24 : ExclS 3 a333_24 :=
  orb_step (p := 3) d333_right ⟨rfl,rfl,rfl⟩ (by norm_num) (n := 88) (by decide +kernel) (by norm_num) (by decide +kernel)
    x333_83.down (by decide +kernel) o333_25
theorem o333_23 : ExclS 3 a333_23 :=
  orb_step (p := 3) d333_right ⟨rfl,rfl,rfl⟩ (by norm_num) (n := 82) (by decide +kernel) (by norm_num) (by decide +kernel)
    x333_82.down (by decide +kernel) o333_24
theorem o333_22 : ExclS 3 a333_22 :=
  orb_step (p := 3) d333_right ⟨rfl,rfl,rfl⟩ (by norm_num) (n := 2) (by decide +kernel) (by norm_num) (by decide +kernel)
    x333_80.down (by decide +kernel) o333_23
theorem o333_21 : ExclS 3 a333_21 :=
  orb_step (p := 3) d333_right ⟨rfl,rfl,rfl⟩ (by norm_num) (n := 8) (by decide +kernel) (by norm_num) (by decide +kernel)
    x333_77.down (by decide +kernel) o333_22
theorem o333_20 : ExclS 3 a333_20 :=
  orb_step (p := 3) d333_right ⟨rfl,rfl,rfl⟩ (by norm_num) (n := 41) (by decide +kernel) (by norm_num) (by decide +kernel)
    x333_74.down (by decide +kernel) o333_21
theorem o333_19 : ExclS 3 a333_19 :=
  orb_step (p := 3) d333_right ⟨rfl,rfl,rfl⟩ (by norm_num) (n := 47) (by decide +kernel) (by norm_num) (by decide +kernel)
    x333_73.down (by decide +kernel) o333_20
theorem o333_18 : ExclS 3 a333_18 :=
  orb_step (p := 3) d333_right ⟨rfl,rfl,rfl⟩ (by norm_num) (n := 45) (by decide +kernel) (by norm_num) (by decide +kernel)
    x333_60.down (by decide +kernel) o333_19
theorem o333_17 : ExclS 3 a333_17 :=
  orb_step (p := 3) d333_right ⟨rfl,rfl,rfl⟩ (by norm_num) (n := 27) (by decide +kernel) (by norm_num) (by decide +kernel)
    x333_53.down (by decide +kernel) o333_18
theorem o333_16 : ExclS 3 a333_16 :=
  orb_step (p := 3) d333_right ⟨rfl,rfl,rfl⟩ (by norm_num) (n := 81) (by decide +kernel) (by norm_num) (by decide +kernel)
    x333_45.down (by decide +kernel) o333_17
theorem o333_15 : ExclS 3 a333_15 :=
  orb_step (p := 3) d333_right ⟨rfl,rfl,rfl⟩ (by norm_num) (n := 33) (by decide +kernel) (by norm_num) (by decide +kernel)
    x333_41.down (by decide +kernel) o333_16
theorem o333_14 : ExclS 3 a333_14 :=
  orb_step (p := 3) d333_right ⟨rfl,rfl,rfl⟩ (by norm_num) (n := 87) (by decide +kernel) (by norm_num) (by decide +kernel)
    x333_39.down (by decide +kernel) o333_15
theorem o333_13 : ExclS 3 a333_13 :=
  orb_step (p := 3) d333_right ⟨rfl,rfl,rfl⟩ (by norm_num) (n := 75) (by decide +kernel) (by norm_num) (by decide +kernel)
    x333_37.down (by decide +kernel) o333_14
theorem o333_12 : ExclS 3 a333_12 :=
  orb_step (p := 3) d333_right ⟨rfl,rfl,rfl⟩ (by norm_num) (n := 39) (by decide +kernel) (by norm_num) (by decide +kernel)
    x333_32.down (by decide +kernel) o333_13
theorem o333_11 : ExclS 3 a333_11 :=
  orb_step (p := 3) d333_right ⟨rfl,rfl,rfl⟩ (by norm_num) (n := 48) (by decide +kernel) (by norm_num) (by decide +kernel)
    x333_15.down (by decide +kernel) o333_12
theorem o333_10 : ExclS 3 a333_10 :=
  orb_step (p := 3) d333_right ⟨rfl,rfl,rfl⟩ (by norm_num) (n := 1) (by decide +kernel) (by norm_num) (by decide +kernel)
    x333_10.down (by decide +kernel) o333_11
theorem o333_9 : ExclS 3 a333_9 :=
  orb_step (p := 3) d333_right ⟨rfl,rfl,rfl⟩ (by norm_num) (n := 74) (by decide +kernel) (by norm_num) (by decide +kernel)
    x333_9.down (by decide +kernel) o333_10
theorem o333_8 : ExclS 3 a333_8 :=
  orb_step (p := 3) d333_right ⟨rfl,rfl,rfl⟩ (by norm_num) (n := 80) (by decide +kernel) (by norm_num) (by decide +kernel)
    x333_8.down (by decide +kernel) o333_9
theorem o333_7 : ExclS 3 a333_7 :=
  orb_step (p := 3) d333_right ⟨rfl,rfl,rfl⟩ (by norm_num) (n := 32) (by decide +kernel) (by norm_num) (by decide +kernel)
    x333_7.down (by decide +kernel) o333_8
theorem o333_6 : ExclS 3 a333_6 :=
  orb_step (p := 3) d333_right ⟨rfl,rfl,rfl⟩ (by norm_num) (n := 26) (by decide +kernel) (by norm_num) (by decide +kernel)
    x333_6.down (by decide +kernel) o333_7
theorem o333_5 : ExclS 3 a333_5 :=
  orb_step (p := 3) d333_right ⟨rfl,rfl,rfl⟩ (by norm_num) (n := 38) (by decide +kernel) (by norm_num) (by decide +kernel)
    x333_5.down (by decide +kernel) o333_6
theorem o333_4 : ExclS 3 a333_4 :=
  orb_step (p := 3) d333_right ⟨rfl,rfl,rfl⟩ (by norm_num) (n := 0) (by decide +kernel) (by norm_num) (by decide +kernel)
    x333_4.down (by decide +kernel) o333_5
theorem o333_3 : ExclS 3 a333_3 :=
  orb_step (p := 3) d333_right ⟨rfl,rfl,rfl⟩ (by norm_num) (n := 73) (by decide +kernel) (by norm_num) (by decide +kernel)
    x333_3.down (by decide +kernel) o333_4
theorem o333_2 : ExclS 3 a333_2 :=
  orb_step (p := 3) d333_right ⟨rfl,rfl,rfl⟩ (by norm_num) (n := 31) (by decide +kernel) (by norm_num) (by decide +kernel)
    x333_2.down (by decide +kernel) o333_3
theorem o333_1 : ExclS 3 a333_1 :=
  orb_step (p := 3) d333_right ⟨rfl,rfl,rfl⟩ (by norm_num) (n := 25) (by decide +kernel) (by norm_num) (by decide +kernel)
    x333_1.down (by decide +kernel) o333_2
theorem o333_0 : ExclS 3 a333_0 :=
  orb_step (p := 3) d333_right ⟨rfl,rfl,rfl⟩ (by norm_num) (n := 24) (by decide +kernel) (by norm_num) (by decide +kernel)
    x333_0.down (by decide +kernel) o333_1
theorem excl333 : Excl d333 (d333.bs.getD 0 0,d333.bs.getD 1 0,d333.bs.getD 2 0) :=
  excl_of_sym (p := 3) ⟨rfl,rfl,rfl⟩ (by decide +kernel) o333_0
end MixSeven
open MixSeven
/-- **Three positive numbers in each set.** By symmetry this is also the type four, four and three. -/
theorem mul_type_333 : MulType (3,3,3) := fun _ _ _ H hA hB hC p q r =>
  mix_claim d333_right excl333 H hA hB hC p q r
open Finset
open scoped Classical

end OMA.S_g_gasca_maeztu_7

open OMA.S_g_gasca_maeztu_7 OMA.S_g_gasca_maeztu_7.MixSeven in
theorem OMA.solution : OMA.R_g_gasca_maeztu_7_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1.H2 := by
  classical
  intro A B C Q a0 b0 c0 p q r P N d ne x y z pts
  have H : CarrierNumbers (fun a b c => a*b*c = 1) (fun x y => y*P = x) A B C :=
    ⟨⟨x.1,y.1,z.1⟩,⟨x.2.1,y.2.1,z.2.1⟩,⟨x.2.2,y.2.2,z.2.2⟩⟩
  exact (MulType.turn (MulType.turn (MulType.flip mul_type_333))) A B C H.plain a0 b0 c0 p q r Q pts
