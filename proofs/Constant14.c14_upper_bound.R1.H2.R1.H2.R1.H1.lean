import OMAReductions.R_Constant14_c14_upper_bound_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! The K230 machine never halts. The table is decoded as a register program that enumerates
the theorems of a small calculus. Every enumerated code is true in
the model `ZFSet.{0}`, and the halting state needs a derivation of a false code.
Structure of the calculus: E. Glazer, k230-rocq, a8312f0ca703bc81baac16695a437a7d3788f690. -/

namespace OMA.P_Constant14_c14_upper_bound_R1_H2_R1_H2_R1_H1

section T1
namespace K230
open Relation

def hx : ℕ := 0xe4f31e3f4de2f7de1f81c1e1d9fe6ddef51ddf6ddce75c8f21daf59d9f5da7f61b2e759ee4dd5d6993ef9bde99d2f3dd1eb9d0e15c7ed9cef35c7ee986d8dcbdcdcae1197f2596e55a7e75a6ed171b1a82db57ad35c5f1189845c4f0dc2eb1b6e99bdc319ca55bea0cb7ee956e4db8d695aebd62e593dd31b0d8d99ee180f09bdef5bce99afef13dd3077e5db6e65b9ee195edd9dea594d8db5ec5b4eb1b3c4d13e9962d351ce491b01d204c563d8d76e99b0ec556d69b0eadafd55abe79ac959abe6da8d695ad69a6c319ae21a6d895ad894ee9530461a4e8da2c4510285304c5102818289d46c7975c3164efdb7ed9bbd31a3a4d92e4514a418fe398dc558ac39102318bcf98acf949c9d012243fc7d0a0b565e61ade6dadee9c0eb183d156be09610a081d7180da108dfd2acf9280557ec557dce93bd217cded341e979de1aae6574e653dcf572c4d619c670dbd6ec6d005096ddb16bda151d496ada551da167cb566c5563d6941c4d60d7d2a175214c539d702a16d3ed495ad6558d5d56d5554d2d40c0353d49518e150c554fca51fd38e6d35e5d3136b1b0cdc940d29374c549870194c53ccdd48cf947d19100f53342c37c59368a045d111b10d33c410292c4048c30c65100fd3ecf5374613bce939ce11003519461368102442c35c3534c4524ccd0188f028c821c8120cc12fc552ecb52ccad2aca52809d26c9519c910048c0288816c853c4611fc791dc711b06920461010060285c1642c1f96c14c4d12c680a4400283c0dc390cc2d0a419028240401b028140280c0280400d7b

def wd (q : ℕ) (b : Bool) : ℕ := (hx >>> (10 * (2 * q + cond b 1 0))) % 1024
def nx (q : ℕ) (b : Bool) : ℕ := wd q b / 4
def wr (q : ℕ) (b : Bool) : Bool := Nat.beq (wd q b / 2 % 2) 1
def mv (q : ℕ) (b : Bool) : Bool := Nat.beq (wd q b % 2) 1

def bf (b : Bool) : Fin 2 := cond b 1 0

def tp (l r : List Bool) : ℤ → Fin 2
  | .ofNat n => bf (r.getD n false)
  | .negSucc n => bf (l.getD n false)

open Turing in
def stp (c : Fin 231 × (ℤ → Fin 2)) : Option (Fin 231 × (ℤ → Fin 2)) :=
  let table : Fin 230 → Fin 2 → Fin 231 × Fin 2 × Dir := fun q b =>
    let w := (hx >>> (10 * (2 * q.val + b.val))) % 1024
    (Fin.ofNat 231 (w / 4), Fin.ofNat 2 (w / 2), if w % 2 = 0 then .left else .right)
  if h : c.1.val < 230 then
    let (target, written, dir) := table ⟨c.1.val, h⟩ (c.2 0)
    let offset : ℤ := match dir with | .left => -1 | .right => 1
    some (target, fun i => Function.update c.2 0 written (i + offset))
  else none

abbrev Cn := Fin 231 × (ℤ → Fin 2)

def C (q : ℕ) (l r : List Bool) : Cn := (Fin.ofNat 231 q, tp l r)
def Z (q : ℕ) : List Bool → List Bool → Cn
  | [], r => C q [] (false :: r)
  | x :: l, r => C q l (x :: r)

theorem Z_cons (q x l r) : Z q (x :: l) r = C q l (x :: r) := rfl
theorem Z_nil (q r) : Z q [] r = C q [] (false :: r) := rfl

theorem C_nil_r (q l) : C q l [] = C q l [false] := by
  unfold C; congr 1; funext i
  rcases i with n | n
  · cases n <;> simp [tp]
  · rfl

def Rs (c d : Cn) : Prop := stp c = some d
abbrev Rt := ReflTransGen Rs
abbrev Rp := TransGen Rs

theorem bf_ofNat (w : ℕ) : Fin.ofNat 2 (w / 2) = bf (Nat.beq (w / 2 % 2) 1) := by
  rcases Nat.mod_two_eq_zero_or_one (w / 2) with h | h
  · rw [h]; apply Fin.ext; simp [bf, h]; rfl
  · rw [h]; apply Fin.ext; simp [bf, h]; try rfl

theorem bf_val (b : Bool) : (bf b).val = cond b 1 0 := by cases b <;> rfl

theorem step_R {q : ℕ} {b : Bool} (hq : q < 230) (hm : mv q b = true) (l r : List Bool) :
    Rs (C q l (b :: r)) (C (nx q b) (wr q b :: l) r) := by
  have hv : (Fin.ofNat 231 q).val = q := by simp; omega
  unfold Rs stp C
  simp only [hv, hq, dif_pos]
  have h0 : tp l (b :: r) 0 = bf b := rfl
  have hm' : ¬ ((hx >>> (10 * (2 * q + cond b 1 0))) % 1024 % 2 = 0) := by
    have := Nat.eq_of_beq_eq_true hm; unfold wd at this; omega
  simp only [h0, bf_val, if_neg hm', bf_ofNat]
  congr 2
  funext i
  rcases i with n | n
  · have : (Int.ofNat n + 1 : ℤ) = Int.ofNat (n + 1) := rfl
    simp only [this]
    rw [Function.update_of_ne (by simp; omega)]
    simp [tp]
  · cases n with
    | zero =>
      have : (Int.negSucc 0 + 1 : ℤ) = 0 := rfl
      simp only [this, Function.update_self]; simp [tp]; rfl
    | succ n =>
      have : (Int.negSucc (n + 1) + 1 : ℤ) = Int.negSucc n := rfl
      simp only [this]
      rw [Function.update_of_ne (by simp)]
      simp [tp]

theorem step_L {q : ℕ} {b : Bool} (hq : q < 230) (hm : mv q b = false) (l r : List Bool) :
    Rs (C q l (b :: r)) (Z (nx q b) l (wr q b :: r)) := by
  have hv : (Fin.ofNat 231 q).val = q := by simp; omega
  have key : ∀ x l', (∀ n, l.getD n false = (x :: l').getD n false) →
      Rs (C q l (b :: r)) (C (nx q b) l' (x :: wr q b :: r)) := by
    intro x l' hl
    unfold Rs stp C
    simp only [hv, hq, dif_pos]
    have h0 : tp l (b :: r) 0 = bf b := rfl
    have hm' : ((hx >>> (10 * (2 * q + cond b 1 0))) % 1024 % 2 = 0) := by
      rcases Nat.mod_two_eq_zero_or_one (wd q b) with h | h
      · exact h
      · exfalso; unfold mv at hm; rw [h] at hm; simp at hm
    simp only [h0, bf_val, if_pos hm', bf_ofNat]
    congr 2
    funext i
    rcases i with n | n
    · rcases n with _ | _ | n
      · have : (Int.ofNat 0 + -1 : ℤ) = Int.negSucc 0 := rfl
        simp only [this]
        rw [Function.update_of_ne (by simp)]
        have := hl 0
        simp only [tp, this]; rfl
      · have : (Int.ofNat (0 + 1) + -1 : ℤ) = 0 := rfl
        simp only [this, Function.update_self]; simp [tp]; rfl
      · have : (Int.ofNat (n + 1 + 1) + -1 : ℤ) = Int.ofNat (n + 1) := by simp
        simp only [this]
        rw [Function.update_of_ne (by simp; omega)]
        simp [tp]
    · have : (Int.negSucc n + -1 : ℤ) = Int.negSucc (n + 1) := by omega
      simp only [this]
      rw [Function.update_of_ne (by simp)]
      have := hl (n + 1)
      simp only [tp, this]; simp
  cases l with
  | nil => exact key false [] (by intro n; cases n <;> simp)
  | cons x l => exact key x l (fun _ => rfl)

theorem tp_pad (l r : List Bool) (n : ℕ) : tp (l ++ List.replicate n false) r = tp l r := by
  funext i
  rcases i with k | k
  · rfl
  · simp only [tp]; congr 1
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append, List.getElem?_replicate]
    split
    · rfl
    · rename_i h
      rw [List.getElem?_eq_none (by omega)]
      split <;> rfl

theorem C_pad (q l r n) : C q (l ++ List.replicate n false) r = C q l r := by
  unfold C; rw [tp_pad]

/-- transition facts -/
def TR (q : ℕ) (b w : Bool) (q' : ℕ) : Prop := q < 230 ∧ mv q b = true ∧ wr q b = w ∧ nx q b = q'
def TL (q : ℕ) (b w : Bool) (q' : ℕ) : Prop := q < 230 ∧ mv q b = false ∧ wr q b = w ∧ nx q b = q'
instance (q b w q') : Decidable (TR q b w q') := by unfold TR; infer_instance
instance (q b w q') : Decidable (TL q b w q') := by unfold TL; infer_instance

theorem sR1 {q b w q'} (h : TR q b w q') (l r) : Rs (C q l (b :: r)) (C q' (w :: l) r) := by
  obtain ⟨h1, h2, rfl, rfl⟩ := h; exact step_R h1 h2 l r
theorem sL1 {q b w q'} (h : TL q b w q') (l r) : Rs (C q l (b :: r)) (Z q' l (w :: r)) := by
  obtain ⟨h1, h2, rfl, rfl⟩ := h; exact step_L h1 h2 l r

theorem goR {q b w q'} (h : TR q b w q') {l r X} (k : Rt (C q' (w :: l) r) X) :
    Rt (C q l (b :: r)) X := .head (sR1 h l r) k
theorem goL {q b w q'} (h : TL q b w q') {l r X} (k : Rt (Z q' l (w :: r)) X) :
    Rt (C q l (b :: r)) X := .head (sL1 h l r) k

abbrev rp (n : ℕ) (b : Bool) := List.replicate n b

theorem rp_comm (b : Bool) (n : ℕ) (l : List Bool) : rp n b ++ b :: l = b :: (rp n b ++ l) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [rp, List.replicate_succ, List.cons_append] at *; rw [ih]

theorem scanR {q b w} (h : TR q b w q) (n : ℕ) : ∀ l r,
    Rt (C q l (rp n b ++ r)) (C q (rp n w ++ l) r) := by
  induction n with
  | zero => intro l r; exact .refl
  | succ n ih =>
    intro l r
    refine goR h ?_
    have := ih (w :: l) r
    rwa [rp_comm] at this

theorem scanL {q b w} (h : TL q b w q) (n : ℕ) : ∀ l r,
    Rt (Z q (rp n b ++ l) r) (Z q l (rp n w ++ r)) := by
  induction n with
  | zero => intro l r; exact .refl
  | succ n ih =>
    intro l r
    refine goL h ?_
    have := ih l (w :: r)
    rwa [rp_comm] at this

/-! local windows -/
abbrev Cf := Bool × ℕ × List Bool × List Bool
def cf (c : Cf) (L R : List Bool) : Cn :=
  cond c.1 (Z c.2.1 (c.2.2.1 ++ L) (c.2.2.2 ++ R)) (C c.2.1 (c.2.2.1 ++ L) (c.2.2.2 ++ R))

def sx : Cf → Option Cf
  | (true, q, a :: l, r) => some (false, q, l, a :: r)
  | (true, _, [], _) => none
  | (false, q, l, b :: r) =>
    bif Nat.blt q 230 then
      (bif mv q b then some (false, nx q b, wr q b :: l, r) else some (true, nx q b, l, wr q b :: r))
    else none
  | (false, _, _, []) => none

def reach : ℕ → Cf → Cf → Bool
  | 0, c, t => decide (c = t)
  | n + 1, c, t => if c = t then true else match sx c with
    | some d => reach n d t
    | none => false

theorem sx_sound (c d : Cf) (h : sx c = some d) (L R) : Rt (cf c L R) (cf d L R) := by
  obtain ⟨o, q, l, r⟩ := c
  cases o with
  | true =>
    cases l with
    | nil => simp [sx] at h
    | cons a l => simp only [sx, Option.some.injEq] at h; subst h; exact .refl
  | false =>
    cases r with
    | nil => simp [sx] at h
    | cons b r =>
      simp only [sx] at h
      cases hq : Nat.blt q 230 with
      | false => rw [hq] at h; simp at h
      | true =>
        have hq' : q < 230 := by simpa using hq
        rw [hq] at h
        cases hm : mv q b with
        | true =>
          rw [hm] at h; simp only [cond_true, Option.some.injEq] at h; subst h
          exact .single (step_R hq' hm _ _)
        | false =>
          rw [hm] at h; simp only [cond_true, cond_false, Option.some.injEq] at h; subst h
          exact .single (step_L hq' hm _ _)

theorem win : ∀ (n : ℕ) (c t : Cf), reach n c t = true → ∀ L R, Rt (cf c L R) (cf t L R)
  | 0, c, t, h, L, R => by simp only [reach, decide_eq_true_eq] at h; subst h; exact .refl
  | n + 1, c, t, h, L, R => by
    unfold reach at h
    split at h
    · rename_i e; subst e; exact .refl
    · split at h
      · rename_i d hd
        exact (sx_sound c d hd L R).trans (win n d t h L R)
      · simp at h

/-! the return to the left marker -/
def fine : ℕ → List Bool → Prop
  | _, [] => True
  | _, true :: l => fine 0 l
  | k, false :: l => k + 1 < 8 ∧ fine (k + 1) l
def fine1 : List Bool → Prop
  | [] => True
  | true :: l => fine 0 l
  | false :: l => fine1 l

theorem fine_mono : ∀ (l : List Bool) {j k : ℕ}, j ≤ k → fine k l → fine j l
  | [], _, _, _, _ => trivial
  | true :: _, _, _, _, h => h
  | false :: l, j, k, hjk, h => ⟨by have := h.1; omega, fine_mono l (by omega) h.2⟩
theorem fine_fine1 : ∀ (l : List Bool) {k : ℕ}, fine k l → fine1 l
  | [], _, _ => trivial
  | true :: _, _, h => h
  | false :: l, _, h => fine_fine1 l h.2
theorem fine_app : ∀ (a l : List Bool) {k : ℕ}, fine k (a ++ l) → fine 0 l
  | [], l, _, h => fine_mono l (by omega) h
  | true :: a, l, _, h => fine_app a l h
  | false :: a, l, _, h => fine_app a l h.2
theorem fine_ones (n : ℕ) (l : List Bool) (h : fine 0 l) : fine 0 (rp n true ++ l) := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih
theorem fine1_zeros (n : ℕ) (l : List Bool) (h : fine1 l) : fine1 (rp n false ++ l) := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih

def cz (k : ℕ) : ℕ := [2, 3, 5, 9, 15, 23, 34, 50].getD k 0

def A (p R : List Bool) : Cn := C 84 [true] (p.reverse ++ R)

theorem cz_true : ∀ k < 8, TL (cz k) true true 2 := by decide +kernel
theorem cz_false : ∀ k < 7, TL (cz k) false false (cz (k + 1)) := by decide +kernel

theorem last (R : List Bool) : Rt (Z 2 [] (true :: R)) (C 84 [true] R) := by
  have h := win 60 (false, 2, rp 12 false, [false, true]) (false, 84, true :: rp 13 false, [])
    (by decide +kernel) [] R
  simp only [cf, cond_false, List.append_nil] at h
  have e1 := C_pad 2 [] ([false, true] ++ R) 12
  have e2 := C_pad 84 [true] ([] ++ R) 13
  simp only [List.nil_append, List.cons_append] at e1 e2 h
  rw [e1, e2] at h
  exact h

theorem ret : ∀ (L : List Bool) (k : ℕ) (R : List Bool), k < 8 → fine k L →
    Rp (Z (cz k) (L ++ [true]) R) (A L R)
  | [], k, R, hk, _ => .head' (sL1 (cz_true k hk) _ _) (last R)
  | true :: L, k, R, hk, h => by
    have := ret L 0 (true :: R) (by omega) h
    simp only [A, List.reverse_cons, List.append_assoc, List.singleton_append] at this ⊢
    exact .head (sL1 (cz_true k hk) _ _) this
  | false :: L, k, R, hk, h => by
    have := ret L (k + 1) (false :: R) h.1 h.2
    simp only [A, List.reverse_cons, List.append_assoc, List.singleton_append] at this ⊢
    exact .head (sL1 (cz_false k (by have := h.1; omega)) _ _) this

theorem ret1 : ∀ (L : List Bool) (R : List Bool), fine1 L →
    Rp (Z 1 (L ++ [true]) R) (A L R)
  | [], R, _ => .head' (sL1 (q' := 2) (w := true) (by decide +kernel) _ _) (last R)
  | true :: L, R, h => by
    have := ret L 0 (true :: R) (by omega) h
    simp only [A, List.reverse_cons, List.append_assoc, List.singleton_append] at this ⊢
    exact .head (sL1 (q' := 2) (w := true) (by decide +kernel) _ _) this
  | false :: L, R, h => by
    have := ret1 L (false :: R) h
    simp only [A, List.reverse_cons, List.append_assoc, List.singleton_append] at this ⊢
    exact .head (sL1 (q' := 1) (w := false) (by decide +kernel) _ _) this

/-! incrementing the path -/
def incr : List Bool → List Bool
  | [] => []
  | false :: l => true :: l
  | true :: l => false :: incr l

theorem incr_length : ∀ l, (incr l).length = l.length
  | [] => rfl
  | false :: _ => rfl
  | true :: l => by simp [incr, incr_length l]

theorem fine_incr1 : ∀ l, fine 0 l → fine1 (incr l)
  | [], _ => trivial
  | false :: l, h => fine_mono l (by omega) h.2
  | true :: l, h => fine_incr1 l h

theorem tail6 (a m : ℕ) (l R : List Bool) :
    Rt (C 6 l (rp a false ++ (rp (m + 1) true ++ false :: R)))
      (Z 1 (rp (a + m) false ++ l) (true :: false :: R)) := by
  refine (scanR (q := 6) (b := false) (w := false) (by decide +kernel) a _ _).trans ?_
  refine goR (w := false) (q' := 10) (by decide +kernel) ?_
  refine (scanR (q := 10) (b := true) (w := false) (by decide +kernel) m _ _).trans ?_
  refine goL (w := false) (q' := 16) (by decide +kernel) ?_
  rw [rp_comm]
  refine goL (w := true) (q' := 1) (by decide +kernel) ?_
  rw [← List.append_assoc, rp, rp, List.replicate_append_replicate, Nat.add_comm]

theorem rev_rp (n : ℕ) (b : Bool) : (rp n b).reverse = rp n b := List.reverse_replicate ..

theorem inc4 : ∀ (q : List Bool) (a m : ℕ) (R : List Bool), fine 0 q → ∃ z, a + m ≤ z ∧
    Rp (Z 4 (q ++ [true]) (rp a false ++ (rp (m + 1) true ++ false :: R)))
      (A (incr q) (rp z false ++ true :: false :: R))
  | [], a, m, R, _ => by
    refine ⟨a + 1 + m, by omega, ?_⟩
    have h1 := ret1 (rp (a + 1 + m) false) (true :: false :: R)
      (by simpa using fine1_zeros (a + 1 + m) [] trivial)
    refine .trans_right (goL (w := false) (q' := 4) (by decide +kernel)
      (goR (w := true) (q' := 6) (by decide +kernel) (tail6 (a + 1) m [true] R))) ?_
    simpa [A, incr] using h1
  | false :: q, a, m, R, h => by
    refine ⟨a + m, le_rfl, ?_⟩
    have h1 := ret1 (rp (a + m) false ++ true :: q) (true :: false :: R)
      (fine1_zeros _ _ (fine_mono q (by omega) h.2))
    refine .trans_right (goR (w := true) (q' := 6) (by decide +kernel) (tail6 a m _ R)) ?_
    simpa [A, incr] using h1
  | true :: q, a, m, R, h => by
    obtain ⟨z, hz, h1⟩ := inc4 q (a + 1) m R h
    obtain ⟨z, rfl⟩ : ∃ y, z = y + 1 := ⟨z - 1, by omega⟩
    refine ⟨z, by omega, ?_⟩
    refine .trans_right (goL (w := false) (q' := 4) (by decide +kernel) .refl) ?_
    have e : A (incr (true :: q)) (rp z false ++ true :: false :: R) =
        A (incr q) (rp (z + 1) false ++ true :: false :: R) := by
      simp [A, incr, List.replicate_succ]
    rw [e]; exact h1

end K230
end T1

section T2
namespace K230
open Relation

/-! registers on the tape -/
def sR : List ℕ → List Bool
  | [] => []
  | v :: vs => false :: true :: (rp v true ++ sR vs)
def sM : ℕ → List ℕ → List Bool
  | _, [] => []
  | 0, v :: vs => false :: false :: (rp v true ++ sR vs)
  | r + 1, v :: vs => false :: true :: (rp v true ++ sM r vs)
def incL : ℕ → List ℕ → List ℕ
  | _, [] => []
  | 0, v :: vs => (v + 1) :: vs
  | r + 1, v :: vs => v :: incL r vs
def decL : ℕ → List ℕ → List ℕ
  | _, [] => []
  | 0, v :: vs => (v - 1) :: vs
  | r + 1, v :: vs => v :: decL r vs

def sk (r : ℕ) : ℕ := [51, 36, 25, 48, 32, 33, 22, 55, 60].getD r 0

theorem sk_self : ∀ r < 9, TR (sk r) true true (sk r) := by decide +kernel
theorem sk_next : ∀ r < 8, TR (sk (r + 1)) false false (sk r) := by decide +kernel

theorem mark : ∀ (r : ℕ) (vs : List ℕ), r < 9 → r < vs.length → ∀ l,
    ∃ s, (s = 1 ∨ s = 3) ∧ Rt (C (sk r) l (sR vs)) (Z s l (sM r vs))
  | _, [], _, h, _ => by simp at h
  | 0, v :: vs, _, _, l => by
    refine ⟨1, .inl rfl, ?_⟩
    refine goR (w := false) (q' := 16) (by decide +kernel) ?_
    refine goL (w := false) (q' := 1) (by decide +kernel) ?_
    exact goL (w := false) (q' := 1) (by decide +kernel) .refl
  | r + 1, v :: vs, h9, h, l => by
    obtain ⟨s, hs, h1⟩ := mark r vs (by omega) (by simpa using h) (rp (v + 1) true ++ false :: l)
    refine ⟨3, .inr rfl, ?_⟩
    refine goR (sk_next r (by omega)) ?_
    refine (scanR (sk_self r (by omega)) (v + 1) _ _).trans (h1.trans ?_)
    have h2 : TL s true true 2 := by rcases hs with rfl | rfl <;> decide +kernel
    refine goL h2 ?_
    refine (scanL (q := 2) (b := true) (w := true) (by decide +kernel) v _ _).trans ?_
    refine goL (w := false) (q' := 3) (by decide +kernel) ?_
    rw [rp_comm]; exact .refl

theorem back40 (v : ℕ) (l Y : List Bool) :
    Rt (Z 40 (rp (v + 1) true ++ false :: l) Y) (Z 40 l (false :: true :: (rp v true ++ Y))) := by
  refine goL (w := true) (q' := 54) (by decide +kernel) ?_
  refine (scanL (q := 54) (b := true) (w := true) (by decide +kernel) v _ _).trans ?_
  refine goL (w := false) (q' := 40) (by decide +kernel) ?_
  rw [rp_comm]

theorem carry1 (v : ℕ) (l X : List Bool) :
    Rt (C 0 l (false :: true :: (rp v true ++ X))) (C 0 (rp v true ++ false :: true :: l) X) := by
  refine goR (w := true) (q' := 94) (by decide +kernel) ?_
  refine goR (w := false) (q' := 0) (by decide +kernel) ?_
  exact scanR (q := 0) (b := true) (w := true) (by decide +kernel) v _ _

theorem tailI0 (l : List Bool) : Rt (C 0 l []) (Z 40 (true :: l) (sR [1])) := by
  rw [C_nil_r]
  refine goR (w := true) (q' := 94) (by decide +kernel) ?_
  rw [C_nil_r]
  refine goR (w := false) (q' := 66) (by decide +kernel) ?_
  rw [C_nil_r]
  refine goR (w := true) (q' := 198) (by decide +kernel) ?_
  rw [C_nil_r]
  have h := win 20 (false, 198, [true, false], [false]) (true, 40, [], [false, true, true])
    (by decide +kernel) (true :: l) []
  exact h

theorem tailI : ∀ (vs : List ℕ) (l : List Bool),
    Rt (C 0 l (sR vs)) (Z 40 (true :: l) (sR (vs ++ [1])))
  | [], l => tailI0 l
  | v :: vs, l => by
    refine (carry1 v l _).trans ((tailI vs _).trans ?_)
    have := back40 v (true :: l) (sR (vs ++ [1]))
    exact this

theorem boxI : ∀ (r : ℕ) (vs : List ℕ), r < vs.length → ∀ l,
    Rt (C 64 l (sM r vs)) (Z 40 l (sR (incL r vs ++ [1])))
  | _, [], h, _ => by simp at h
  | 0, v :: vs, _, l => by
    refine goR (w := false) (q' := 74) (by decide +kernel) ?_
    refine goR (w := true) (q' := 0) (by decide +kernel) ?_
    refine (scanR (q := 0) (b := true) (w := true) (by decide +kernel) v _ _).trans ?_
    refine (tailI vs _).trans ?_
    have := back40 (v + 1) l (sR (vs ++ [1]))
    rw [rp_comm]
    exact this
  | r + 1, v :: vs, h, l => by
    refine goR (w := false) (q' := 74) (by decide +kernel) ?_
    refine goR (w := true) (q' := 64) (by decide +kernel) ?_
    refine (scanR (q := 64) (b := true) (w := true) (by decide +kernel) v _ _).trans ?_
    refine (boxI r vs (by simpa using h) _).trans ?_
    rw [rp_comm]
    exact back40 v l _

theorem boxP : ∀ (r : ℕ) (vs : List ℕ), r < vs.length → vs.getD r 0 ≠ 0 → ∀ l,
    Rt (C 0 l (sM r vs)) (Z 40 (true :: l) (sR (decL r vs)))
  | _, [], h, _, _ => by simp at h
  | 0, v :: vs, _, h0, l => by
    obtain ⟨u, rfl⟩ : ∃ u, v = u + 1 := ⟨v - 1, by simp at h0; omega⟩
    refine goR (w := true) (q' := 94) (by decide +kernel) ?_
    refine goR (w := false) (q' := 66) (by decide +kernel) ?_
    refine goL (w := true) (q' := 54) (by decide +kernel) ?_
    exact goL (w := false) (q' := 40) (by decide +kernel) .refl
  | r + 1, v :: vs, h, h0, l => by
    refine (carry1 v l _).trans ((boxP r vs (by simpa using h) (by simpa using h0) _).trans ?_)
    exact back40 v (true :: l) _

theorem boxZ : ∀ (r : ℕ) (vs : List ℕ), r + 1 < vs.length → vs.getD r 0 = 0 → ∀ l,
    Rt (C 0 l (sM r vs)) (Z 97 l (sR vs))
  | _, [], h, _, _ => by simp at h
  | 0, [v], h, _, _ => by simp at h
  | 0, v :: w :: vs, _, h0, l => by
    have : v = 0 := by simpa using h0
    subst this
    exact win 20 (false, 0, [], [false, false, false, true]) (true, 97, [], [false, true, false, true])
      (by decide +kernel) l (rp w true ++ sR vs)
  | r + 1, v :: vs, h, h0, l => by
    refine (carry1 v l _).trans ((boxZ r vs (by simpa using h) (by simpa using h0) _).trans ?_)
    refine (scanL (q := 97) (b := true) (w := true) (by decide +kernel) v _ _).trans ?_
    refine goL (w := true) (q' := 113) (by decide +kernel) ?_
    exact goL (w := false) (q' := 97) (by decide +kernel) .refl

/-! the program graph -/
inductive E | N (n : ℕ) | I (r : ℕ) | D (r : ℕ) | B (k : ℕ) | K (k : ℕ) | H
  deriving DecidableEq

def ndl : List (E × E) := [
  ((.D 8), (.B 1)),
  ((.I 6), (.K 3)),
  ((.I 8), (.N 1)),
  ((.D 0), (.N 2)),
  ((.D 6), (.K 2)),
  ((.I 0), (.N 4)),
  ((.N 3), (.N 5)),
  ((.N 0), (.N 6)),
  ((.D 6), (.B 1)),
  ((.I 6), (.K 2)),
  ((.D 7), (.N 9)),
  ((.N 8), (.N 10)),
  ((.N 11), (.K 3)),
  ((.I 7), (.N 12)),
  ((.D 8), (.N 13)),
  ((.I 8), (.K 2)),
  ((.D 7), (.N 15)),
  ((.N 14), (.N 16)),
  ((.I 3), (.K 2)),
  ((.D 6), (.N 18)),
  ((.N 17), (.N 19)),
  ((.I 4), (.K 2)),
  ((.D 6), (.N 21)),
  ((.N 17), (.N 22)),
  ((.D 1), (.N 9)),
  ((.I 1), (.K 2)),
  ((.D 2), (.N 25)),
  ((.I 7), (.N 1)),
  ((.D 1), (.N 27)),
  ((.D 6), (.N 25)),
  ((.I 7), (.N 29)),
  ((.N 30), (.K 3)),
  ((.D 6), (.N 31)),
  ((.N 28), (.N 32)),
  ((.I 2), (.K 2)),
  ((.D 7), (.N 34)),
  ((.N 33), (.N 35)),
  ((.N 26), (.N 36)),
  ((.N 24), (.N 37)),
  ((.I 1), (.N 1)),
  ((.D 4), (.N 39)),
  ((.N 40), (.N 22)),
  ((.D 5), (.N 39)),
  ((.I 5), (.K 2)),
  ((.D 6), (.N 43)),
  ((.N 42), (.N 44)),
  ((.N 38), (.N 45)),
  ((.N 41), (.N 46)),
  ((.N 38), (.N 47)),
  ((.D 2), (.N 13)),
  ((.N 49), (.N 35)),
  ((.I 1), (.I 1)),
  ((.N 51), (.N 51)),
  ((.N 52), (.K 2)),
  ((.D 7), (.N 53)),
  ((.N 33), (.N 54)),
  ((.N 50), (.N 55)),
  ((.N 56), (.N 51)),
  ((.N 48), (.N 57)),
  ((.N 17), (.N 44)),
  ((.D 3), (.N 39)),
  ((.N 60), (.N 19)),
  ((.N 38), (.N 61)),
  ((.N 62), (.N 38)),
  ((.N 17), (.N 29)),
  ((.N 64), (.N 56)),
  ((.N 63), (.N 65)),
  ((.N 38), (.N 41)),
  ((.N 67), (.N 56)),
  ((.N 66), (.N 68)),
  ((.N 59), (.N 69)),
  ((.N 67), (.N 62)),
  ((.N 71), (.N 56)),
  ((.N 46), (.N 62)),
  ((.N 56), (.N 56)),
  ((.N 73), (.N 74)),
  ((.N 56), (.I 1)),
  ((.N 67), (.N 76)),
  ((.N 62), (.N 77)),
  ((.N 63), (.N 45)),
  ((.N 79), (.N 76)),
  ((.N 51), (.N 80)),
  ((.N 78), (.N 81)),
  ((.N 56), (.N 82)),
  ((.N 75), (.N 83)),
  ((.N 72), (.N 84)),
  ((.N 70), (.N 85)),
  ((.N 58), (.I 1)),
  ((.N 74), (.N 67)),
  ((.N 87), (.N 88)),
  ((.N 51), (.N 89)),
  ((.N 71), (.N 57)),
  ((.N 38), (.I 1)),
  ((.N 92), (.N 56)),
  ((.N 57), (.N 93)),
  ((.N 93), (.N 94)),
  ((.N 95), (.N 62)),
  ((.N 91), (.N 96)),
  ((.N 90), (.N 97)),
  ((.N 48), (.N 76)),
  ((.N 88), (.N 73)),
  ((.N 99), (.N 100)),
  ((.N 57), (.N 56)),
  ((.N 102), (.N 87)),
  ((.N 91), (.N 103)),
  ((.N 46), (.N 104)),
  ((.N 78), (.N 80)),
  ((.N 106), (.N 100)),
  ((.N 105), (.N 107)),
  ((.N 51), (.N 108)),
  ((.N 56), (.N 57)),
  ((.N 109), (.N 110)),
  ((.N 102), (.N 111)),
  ((.N 101), (.N 112)),
  ((.N 83), (.N 113)),
  ((.N 91), (.N 88)),
  ((.N 58), (.N 115)),
  ((.N 87), (.N 96)),
  ((.N 116), (.N 117)),
  ((.N 114), (.N 118)),
  ((.N 98), (.N 119)),
  ((.N 73), (.N 76)),
  ((.N 62), (.N 121)),
  ((.N 46), (.N 121)),
  ((.N 123), (.N 71)),
  ((.N 56), (.N 124)),
  ((.N 71), (.N 106)),
  ((.N 73), (.N 73)),
  ((.N 127), (.N 121)),
  ((.N 110), (.N 128)),
  ((.N 56), (.N 93)),
  ((.N 93), (.N 130)),
  ((.N 131), (.N 95)),
  ((.N 129), (.N 132)),
  ((.N 126), (.N 133)),
  ((.N 125), (.N 134)),
  ((.N 110), (.N 132)),
  ((.N 136), (.N 136)),
  ((.N 110), (.N 137)),
  ((.N 135), (.N 138)),
  ((.N 122), (.N 139)),
  ((.N 99), (.N 103)),
  ((.N 62), (.N 141)),
  ((.N 99), (.N 142)),
  ((.N 62), (.N 87)),
  ((.D 3), (.N 27)),
  ((.N 131), (.N 145)),
  ((.N 131), (.N 146)),
  ((.N 102), (.N 147)),
  ((.N 144), (.N 148)),
  ((.D 5), (.K 2)),
  ((.N 44), (.I 5)),
  ((.N 150), (.N 151)),
  ((.D 6), (.N 152)),
  ((.D 5), (.K 1)),
  ((.N 154), (.B 1)),
  ((.D 5), (.N 155)),
  ((.N 153), (.N 156)),
  ((.D 1), (.K 1)),
  ((.N 157), (.N 158)),
  ((.D 4), (.N 43)),
  ((.N 10), (.N 160)),
  ((.N 159), (.N 161)),
  ((.N 162), (.N 159)),
  ((.N 149), (.N 163)),
  ((.N 143), (.N 164)),
  ((.N 140), (.N 165)),
  ((.N 120), (.N 166)),
  ((.N 86), (.N 167)),
  ((.N 58), (.N 168)),
  ((.N 169), (.B 1)),
  ((.D 3), (.N 170)),
  ((.N 157), (.H)),
  ((.N 50), (.N 44)),
  ((.N 172), (.N 173)),
  ((.I 6), (.N 174)),
  ((.N 171), (.N 175)),
  ((.N 176), (.B 1)),
  ((.D 3), (.N 177)),
  ((.N 178), (.N 46)),
  ((.N 179), (.B 1)),
  ((.D 3), (.N 180)),
  ((.N 68), (.N 24)),
  ((.N 157), (.N 67)),
  ((.N 182), (.N 183)),
  ((.N 181), (.N 184)),
  ((.N 23), (.N 185)),
  ((.N 20), (.N 186)),
  ((.N 7), (.N 187))]

def infl : List (ℕ × List Bool × ℕ × ℕ) := [
  (27, [false], 2, 2),
  (62, [true, true], 37, 0),
  (138, [true, false], 4, 0),
  (127, [false], 3, 1),
  (13, [true], 4, 0),
  (8, [true], 3, 0),
  (110, [], 2, 0),
  (95, [], 1, 1),
  (108, [false], 35, 2),
  (42, [true], 36, 0),
  (109, [], 35, 1),
  (93, [], 34, 1),
  (83, [true, true], 33, 0),
  (73, [true], 32, 0),
  (123, [false], 21, 5),
  (138, [true, true], 22, 0),
  (124, [true], 21, 0),
  (104, [], 20, 4),
  (141, [true], 31, 0),
  (128, [], 30, 0),
  (111, [], 2, 1),
  (126, [true], 32, 0),
  (107, [], 31, 0),
  (92, [], 3, 1),
  (28, [], 32, 5),
  (57, [true], 39, 0),
  (43, [false], 33, 1),
  (79, [true], 36, 0),
  (70, [], 35, 2),
  (81, [true], 38, 0),
  (91, [], 37, 1),
  (80, [true, true], 36, 0),
  (71, [true], 35, 0),
  (58, [], 34, 1),
  (72, [true], 35, 0),
  (59, [], 34, 0),
  (44, [], 33, 0),
  (29, [], 32, 0),
  (19, [], 31, 4),
  (46, [true], 33, 0),
  (130, [false], 31, 2),
  (114, [], 30, 1),
  (30, [], 32, 1),
  (47, [true], 33, 0),
  (31, [], 32, 1),
  (20, [], 31, 0),
  (12, [], 30, 3),
  (65, [], 29, 0),
  (85, [], 28, 3),
  (72, [false, false], 31, 5),
  (105, [false], 30, 4),
  (99, [], 34, 4),
  (160, [], 33, 1),
  (139, [true], 32, 0),
  (125, [], 31, 0),
  (106, [], 30, 0),
  (90, [], 29, 3),
  (86, [], 28, 2),
  (76, [], 27, 2),
  (69, [false], 16, 3),
  (194, [false], 30, 1),
  (179, [], 29, 0),
  (166, [], 28, 3),
  (165, [], 27, 2),
  (89, [], 19, 1),
  (78, [], 18, 0),
  (145, [], 17, 1),
  (98, [], 27, 3),
  (146, [], 17, 2),
  (131, [], 16, 0),
  (115, [], 15, 2),
  (147, [], 26, 2),
  (132, [false], 16, 1),
  (149, [], 25, 2),
  (150, [], 26, 2),
  (201, [], 17, 1),
  (175, [true], 27, 0),
  (188, [true], 26, 0),
  (177, [], 25, 2),
  (188, [false], 26, 1),
  (176, [], 25, 0),
  (181, [], 20, 0),
  (168, [], 19, 0),
  (151, [], 18, 2),
  (202, [], 16, 0),
  (203, [], 15, 0),
  (204, [], 14, 1),
  (182, [], 26, 1),
  (183, [], 25, 1),
  (134, [], 18, 0),
  (205, [], 17, 3),
  (186, [], 25, 1),
  (175, [false], 25, 3),
  (184, [], 24, 2),
  (153, [true], 23, 0),
  (180, [], 22, 1),
  (199, [], 19, 0),
  (206, [], 17, 0),
  (207, [], 16, 2),
  (155, [], 20, 2),
  (171, [], 24, 0),
  (152, [], 19, 1),
  (153, [false], 26, 1),
  (173, [], 25, 0),
  (117, [], 24, 0),
  (136, [], 23, 1),
  (158, [], 24, 1),
  (154, [], 23, 0),
  (148, [], 22, 0),
  (169, [], 21, 1),
  (157, [], 22, 2),
  (170, [], 20, 0),
  (101, [], 19, 0),
  (119, [], 18, 0),
  (174, [], 17, 1),
  (187, [], 19, 0),
  (133, [], 18, 1),
  (208, [], 18, 0),
  (209, [], 17, 0),
  (210, [], 16, 0),
  (211, [], 15, 1),
  (189, [true], 23, 0),
  (212, [], 17, 2),
  (190, [], 21, 1),
  (213, [], 20, 0),
  (214, [], 19, 2),
  (215, [], 20, 1),
  (189, [false], 23, 1),
  (178, [], 22, 0),
  (216, [], 21, 1),
  (185, [], 23, 0),
  (172, [], 22, 1),
  (167, [], 21, 0),
  (217, [], 20, 0),
  (218, [], 19, 0),
  (219, [], 18, 1),
  (200, [], 20, 1),
  (220, [], 19, 0),
  (221, [], 18, 0),
  (222, [], 17, 0),
  (223, [], 16, 1),
  (118, [], 19, 0),
  (159, [], 18, 0),
  (224, [], 17, 1),
  (191, [], 19, 2),
  (194, [true], 22, 0),
  (192, [], 21, 0),
  (116, [], 20, 0),
  (100, [], 19, 0),
  (135, [], 18, 1),
  (120, [false, true], 24, 1),
  (121, [], 24, 0),
  (102, [true], 23, 0),
  (87, [], 22, 4),
  (122, [false], 24, 1),
  (103, [true, true, false], 23, 0),
  (88, [true, false], 22, 0),
  (77, [false], 21, 3),
  (122, [true], 21, 0),
  (196, [], 20, 2),
  (130, [true], 21, 0),
  (197, [], 20, 0),
  (195, [], 19, 1),
  (193, [], 18, 0),
  (225, [], 17, 0),
  (226, [], 16, 0),
  (227, [], 15, 0),
  (228, [], 14, 0),
  (229, [], 13, 0),
  (67, [], 12, 1),
  (52, [true, false], 11, 0),
  (37, [false], 10, 2),
  (68, [], 12, 1),
  (69, [true], 12, 0),
  (53, [], 11, 0),
  (38, [], 10, 0),
  (26, [], 9, 1),
  (18, [true, false], 8, 0),
  (11, [false], 7, 2),
  (7, [], 6, 1),
  (162, [true, false], 5, 0),
  (142, [false], 4, 1),
  (163, [], 5, 1),
  (164, [], 5, 0),
  (143, [], 4, 0),
  (129, [], 3, 0),
  (112, [], 2, 0),
  (96, [], 1, 0),
  (84, [], 0, 0)]
end K230
end T2

section T3
namespace K230
open Relation

def nd (n : ℕ) : E × E := ndl.getD n (.H, .H)
def inf (n : ℕ) : ℕ × List Bool × ℕ × ℕ := infl.getD n (0, [], 0, 0)
def stt (n : ℕ) : ℕ := (inf n).1
def lbk (n : ℕ) : List Bool := (inf n).2.1
def dep (n : ℕ) : ℕ := (inf n).2.2.1
def zr (n : ℕ) : ℕ := (inf n).2.2.2
def phys (r : ℕ) : ℕ := [6, 2, 0, 4, 3, 7, 8, 5, 1].getD r 0

def strip (b : Bool) : ℕ → List Bool → List Bool
  | 0, l => l
  | _ + 1, [] => []
  | k + 1, x :: l => if x = b then strip b k l else strip b (k + 1) l
/-- strip inside a window -/
def sw (b : Bool) : ℕ → List Bool → Option (List Bool)
  | 0, l => some l
  | _ + 1, [] => none
  | k + 1, x :: l => if x = b then sw b k l else sw b (k + 1) l

theorem sw_strip (b : Bool) : ∀ (l : List Bool) (k : ℕ) (s L : List Bool), sw b k l = some s →
    strip b k (l ++ L) = s ++ L
  | l, 0, s, L, h => by
    have : l = s := by cases l <;> simpa [sw] using h
    subst this; cases l <;> cases L <;> rfl
  | [], k + 1, s, L, h => by simp [sw] at h
  | x :: l, k + 1, s, L, h => by
    simp only [sw] at h
    simp only [List.cons_append, strip]
    split
    · rename_i e; rw [if_pos e] at h; exact sw_strip b l k s L h
    · rename_i e; rw [if_neg e] at h; exact sw_strip b l (k + 1) s L h

theorem strip_len (b : Bool) : ∀ (l : List Bool) (k : ℕ), (strip b k l).length ≤ l.length
  | l, 0 => by cases l <;> simp [strip]
  | [], k + 1 => by simp [strip]
  | x :: l, k + 1 => by
    simp only [strip]; split
    · exact (strip_len b l k).trans (by simp)
    · exact (strip_len b l (k + 1)).trans (by simp)

def z8 := rp 8 false
def chk (n : ℕ) (b : Bool) : E → Bool
  | .N m => reach 60 (false, stt n, lbk n, [b]) (false, stt m, b :: lbk n, []) &&
      decide ((b :: lbk n).take (lbk m).length = lbk m) && decide (dep n + 1 ≤ dep m) &&
      (b || decide (zr n + 1 ≤ zr m)) && decide (m < 189)
  | .I r => decide (r < 9) &&
      reach 60 (false, stt n, lbk n, b :: z8) (false, 35, b :: lbk n, z8) &&
      reach 60 (false, stt n, lbk n, b :: rp 8 true) (false, sk (phys r), false :: b :: lbk n, rp 7 true) &&
      reach 60 (false, stt n, lbk n, b :: false :: rp 7 true) (false, 64, false :: false :: b :: lbk n, rp 6 true)
  | .D r => decide (r < 9) && !b &&
      reach 60 (false, stt n, lbk n, b :: z8) (false, 35, b :: lbk n, z8) &&
      reach 60 (false, stt n, lbk n, b :: rp 8 true) (false, sk (phys r), false :: b :: lbk n, rp 7 true) &&
      reach 60 (false, stt n, lbk n, b :: false :: rp 7 true) (false, 0, false :: false :: b :: lbk n, rp 6 true)
  | .B k => match sw false k (b :: lbk n) with
    | some s => reach 60 (false, stt n, lbk n, b :: z8) (true, 4, s, rp (9 + (lbk n).length - s.length) false)
        && decide (s.length ≤ 9 + (lbk n).length)
    | none => false
  | .K k => match sw true k (b :: lbk n) with
    | some s => (List.range 4).any fun i =>
        reach 60 (false, stt n, lbk n, b :: z8) (true, 1, rp i false ++ s, rp (9 + (lbk n).length - s.length - i) false)
        && decide (s.length + i ≤ 9 + (lbk n).length)
    | none => false
  | .H => true

theorem chk_all : ∀ n < 189, (chk n false (nd n).1 && chk n true (nd n).2 &&
    decide (dep n ≤ 39) && decide (zr n ≤ 5)) = true := by decide +kernel

inductive W : List Bool → E → Prop
  | root : W [] (.N 188)
  | car {l n} : W l (.N n) → W (false :: l) (nd n).1
  | cdr {l n} : W l (.N n) → W (true :: l) (nd n).2

def WI (l : List Bool) (n : ℕ) : Prop :=
  n < 189 ∧ (∃ L, l = lbk n ++ L) ∧ l.length ≤ dep n ∧ fine (7 - zr n) l ∧
    ∀ R, Rt (A l R) (C (stt n) (l ++ [true]) R)

theorem A_cons (b l R) : A (b :: l) R = A l (b :: R) := by simp [A]

theorem WI_root : WI [] 188 :=
  ⟨by omega, ⟨[], by decide +kernel⟩, by simp, trivial, fun R => by
    have : stt 188 = 84 := by decide +kernel
    rw [this]; exact .refl⟩

theorem local_run {l n} (h : WI l n) {t : Cf} {w : List Bool} {k : ℕ}
    (hr : reach k (false, stt n, lbk n, w) t = true) :
    ∃ L, l = lbk n ++ L ∧ ∀ R, Rt (A l (w ++ R)) (cf t (L ++ [true]) R) := by
  obtain ⟨-, ⟨L, rfl⟩, -, -, h5⟩ := h
  refine ⟨L, rfl, fun R => (h5 _).trans ?_⟩
  have := win _ _ _ hr (L ++ [true]) R
  simpa [cf] using this

theorem WI_step {l n m b} (h : WI l n) (hc : chk n b (.N m) = true) : WI (b :: l) m := by
  simp only [chk, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at hc
  obtain ⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩ := hc
  obtain ⟨L, hl, hr⟩ := local_run h c1
  obtain ⟨-, -, h3, h4, -⟩ := h
  refine ⟨c5, ⟨(b :: lbk n).drop (lbk m).length ++ L, ?_⟩, ?_, ?_, ?_⟩
  · have e := List.take_append_drop (lbk m).length (b :: lbk n)
    rw [c2] at e
    rw [← List.append_assoc, e, hl]; rfl
  · simp; omega
  · cases b with
    | true => exact fine_mono l (by omega) h4
    | false =>
      simp at c4
      have hz := chk_all m c5
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hz
      have hz := hz.2
      exact ⟨by omega, fine_mono l (by omega) h4⟩
  · intro R
    have := hr R
    rw [A_cons]
    simpa [cf, hl] using this

theorem W_inv : ∀ {l e}, W l e → ∀ n, e = .N n → WI l n := by
  intro l e h
  induction h with
  | root => intro n hn; cases hn; exact WI_root
  | @car l n _ ih =>
    intro m hm
    have h := ih n rfl
    have hc := chk_all n h.1
    simp only [Bool.and_eq_true] at hc
    exact WI_step h (hm ▸ hc.1.1.1)
  | @cdr l n _ ih =>
    intro m hm
    have h := ih n rfl
    have hc := chk_all n h.1
    simp only [Bool.and_eq_true] at hc
    exact WI_step h (hm ▸ hc.1.1.2)

theorem W_leaf {p e} (h : W p e) : (∃ n, e = .N n) ∨
    ∃ b l n, p = b :: l ∧ WI l n ∧ chk n b e = true := by
  cases h with
  | root => exact .inl ⟨_, rfl⟩
  | @car l n h =>
    have h := W_inv h n rfl
    have hc := chk_all n h.1
    simp only [Bool.and_eq_true] at hc
    exact .inr ⟨_, _, _, rfl, h, hc.1.1.1⟩
  | @cdr l n h =>
    have h := W_inv h n rfl
    have hc := chk_all n h.1
    simp only [Bool.and_eq_true] at hc
    exact .inr ⟨_, _, _, rfl, h, hc.1.1.2⟩

theorem WI_bounds {l n} (h : WI l n) : l.length ≤ 39 ∧ fine 2 l := by
  have hc := chk_all n h.1
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  exact ⟨h.2.2.1.trans hc.1.2, fine_mono l (by have := hc.2; omega) h.2.2.2.1⟩

theorem fine1b (b : Bool) {l} (h : fine 2 l) : fine 1 (b :: l) := by
  cases b with
  | true => exact fine_mono l (by omega) h
  | false => exact ⟨by omega, h⟩

theorem pass12 {l n b r} (h : WI l n) (hr : r < 9)
    (c1 : reach 60 (false, stt n, lbk n, b :: z8) (false, 35, b :: lbk n, z8) = true)
    (c2 : reach 60 (false, stt n, lbk n, b :: rp 8 true)
      (false, sk r, false :: b :: lbk n, rp 7 true) = true)
    (z : ℕ) (vs : List ℕ) (hv : r < vs.length) :
    Rp (A (b :: l) (rp (z + 8) false ++ true :: sR vs))
      (A (b :: l) (false :: (rp (z + 8) true ++ sM r vs))) := by
  have hf := (WI_bounds h).2
  obtain ⟨L, hl, r1⟩ := local_run h c1
  obtain ⟨L', hl', r2⟩ := local_run h c2
  have eL : L' = L := by rw [hl] at hl'; exact (List.append_cancel_left hl').symm
  subst eL
  have s1 : Rt (A (b :: l) (rp (z + 8) false ++ true :: sR vs))
      (C 35 (b :: l ++ [true]) (rp (z + 8) false ++ true :: sR vs)) := by
    have := r1 (rp z false ++ true :: sR vs)
    have e : rp (z + 8) false = z8 ++ rp z false := by
      rw [z8, rp, rp, List.replicate_append_replicate, Nat.add_comm]
    rw [A_cons, e]
    simpa [cf, hl] using this
  have s2 : Rp (C 35 (b :: l ++ [true]) (rp (z + 8) false ++ true :: sR vs))
      (A (b :: l) (rp (z + 9) true ++ sR vs)) := by
    refine .trans_right ((scanR (q := 35) (b := false) (w := true) (by decide +kernel) _ _ _).trans
      (goL (w := true) (q' := 1) (by decide +kernel) .refl)) ?_
    have := ret1 (rp (z + 8) true ++ b :: l) (true :: sR vs)
      (fine_fine1 _ (fine_ones _ _ (fine_mono _ (by omega) (fine1b b hf))))
    have e : A (rp (z + 8) true ++ b :: l) (true :: sR vs) = A (b :: l) (rp (z + 9) true ++ sR vs) := by
      simp only [A, List.reverse_append, rev_rp, List.append_assoc]
      rw [rp_comm]; rfl
    rw [e] at this
    simpa using this
  have s3 : Rt (A (b :: l) (rp (z + 9) true ++ sR vs))
      (C (sk r) (false :: b :: l ++ [true]) (rp (z + 8) true ++ sR vs)) := by
    have := r2 (rp (z + 1) true ++ sR vs)
    have e : rp (z + 9) true = rp 8 true ++ rp (z + 1) true := by
      rw [rp, rp, List.replicate_append_replicate]; congr 1; omega
    have e' : rp (z + 8) true = rp 7 true ++ rp (z + 1) true := by
      rw [rp, rp, List.replicate_append_replicate]; congr 1; omega
    rw [A_cons, e, e']
    simpa [cf, hl, List.append_assoc, -List.replicate_append_replicate] using this
  obtain ⟨s, hs, r4⟩ := mark r vs hr hv (rp (z + 8) true ++ (false :: b :: l ++ [true]))
  have hf2 : fine 0 (false :: b :: l) := ⟨by omega, fine1b b hf⟩
  have s5 : Rp (Z s (rp (z + 8) true ++ (false :: b :: l ++ [true])) (sM r vs))
      (A (rp (z + 8) true ++ false :: b :: l) (sM r vs)) := by
    rw [show rp (z + 8) true ++ (false :: b :: l ++ [true]) =
      (rp (z + 8) true ++ false :: b :: l) ++ [true] by simp]
    rcases hs with rfl | rfl
    · exact ret1 _ _ (fine_ones _ _ hf2)
    · exact ret _ 1 _ (by omega) (fine_ones _ _ hf2)
  have e6 : A (rp (z + 8) true ++ false :: b :: l) (sM r vs) =
      A (b :: l) (false :: (rp (z + 8) true ++ sM r vs)) := by
    simp [A, List.reverse_append]
  rw [e6] at s5
  exact .trans_right s1 (s2.trans (.trans_right
    (s3.trans ((scanR (sk_self r hr) _ _ _).trans r4)) s5))

theorem pass3 {l n b q} (h : WI l n) (hq : TR q true true q)
    (c3 : reach 60 (false, stt n, lbk n, b :: false :: rp 7 true)
      (false, q, false :: false :: b :: lbk n, rp 6 true) = true) (z : ℕ) (X : List Bool) :
    Rt (A (b :: l) (false :: (rp (z + 8) true ++ X)))
      (C q (rp (z + 7) true ++ false :: false :: b :: l ++ [true]) X) := by
  obtain ⟨L, hl, r1⟩ := local_run h c3
  have := r1 (rp (z + 1) true ++ X)
  have e : rp (z + 8) true = rp 7 true ++ rp (z + 1) true := by
    rw [rp, rp, List.replicate_append_replicate]; congr 1; omega
  have e' : rp (z + 7) true = rp 6 true ++ rp (z + 1) true := by
    rw [rp, rp, List.replicate_append_replicate]; congr 1; omega
  have s1 : Rt (A (b :: l) (false :: (rp (z + 8) true ++ X)))
      (C q (false :: false :: b :: l ++ [true]) (rp (z + 7) true ++ X)) := by
    rw [A_cons, e, e']
    simpa [cf, hl, List.append_assoc, -List.replicate_append_replicate] using this
  simpa using s1.trans (scanR hq _ _ _)

theorem sR_head {vs : List ℕ} (h : vs ≠ []) : ∃ R, sR vs = false :: R := by
  cases vs with
  | nil => exact absurd rfl h
  | cons v vs => exact ⟨_, rfl⟩

/-- from state 40 over the ones of the gap to the incremented path -/
theorem finish (p : List Bool) (hf : fine 0 p) (k : ℕ) {vs : List ℕ} (h : vs ≠ []) :
    ∃ z, k + 2 ≤ z ∧ Rp (Z 40 (rp (k + 1) true ++ false :: false :: p ++ [true]) (sR vs))
      (A (incr p) (rp z false ++ true :: sR vs)) := by
  obtain ⟨R, hR⟩ := sR_head h
  obtain ⟨z, hz, h1⟩ := inc4 p 2 k R hf
  refine ⟨z, by omega, ?_⟩
  rw [hR]
  refine .trans_right ?_ h1
  have := back40 k (false :: p ++ [true]) (false :: R)
  refine Relation.ReflTransGen.trans (by simpa using this) ?_
  refine goL (w := false) (q' := 4) (by decide +kernel) ?_
  exact .refl

structure S where
  (np tw ws ac p1 p2 s1 s2 pl : ℕ)

def S.get (m : S) : ℕ → ℕ
  | 0 => m.np | 1 => m.tw | 2 => m.ws | 3 => m.ac | 4 => m.p1 | 5 => m.p2
  | 6 => m.s1 | 7 => m.s2 | 8 => m.pl | _ => 0
def S.inc (m : S) : ℕ → S
  | 0 => { m with np := m.np + 1 } | 1 => { m with tw := m.tw + 1 } | 2 => { m with ws := m.ws + 1 }
  | 3 => { m with ac := m.ac + 1 } | 4 => { m with p1 := m.p1 + 1 } | 5 => { m with p2 := m.p2 + 1 }
  | 6 => { m with s1 := m.s1 + 1 } | 7 => { m with s2 := m.s2 + 1 } | 8 => { m with pl := m.pl + 1 }
  | _ => m
def S.dec (m : S) : ℕ → S
  | 0 => { m with np := m.np - 1 } | 1 => { m with tw := m.tw - 1 } | 2 => { m with ws := m.ws - 1 }
  | 3 => { m with ac := m.ac - 1 } | 4 => { m with p1 := m.p1 - 1 } | 5 => { m with p2 := m.p2 - 1 }
  | 6 => { m with s1 := m.s1 - 1 } | 7 => { m with s2 := m.s2 - 1 } | 8 => { m with pl := m.pl - 1 }
  | _ => m
def vr (m : S) : List ℕ := [m.ws, m.pl, m.tw, m.p1, m.ac, m.s2, m.np, m.p2, m.s1]

theorem vr_inc (m : S) (e : List ℕ) : ∀ r < 9, incL (phys r) (vr m ++ e) = vr (m.inc r) ++ e := by
  intro r hr; interval_cases r <;> rfl
theorem vr_dec (m : S) (e : List ℕ) : ∀ r < 9, decL (phys r) (vr m ++ e) = vr (m.dec r) ++ e := by
  intro r hr; interval_cases r <;> rfl
theorem vr_get (m : S) (e : List ℕ) : ∀ r < 9, (vr m ++ e).getD (phys r) 0 = m.get r := by
  intro r hr; interval_cases r <;> rfl
theorem phys_lt : ∀ r < 9, phys r < 9 := by decide

/-- machine configurations that represent path `p` and registers `m` -/
def St (p : List Bool) (m : S) (c : Cn) : Prop :=
  ∃ z e, 64 ≤ p.length + z ∧ e ≠ [] ∧ c = A p (rp z false ++ true :: sR (vr m ++ e))

inductive X | n | b (k : ℕ) | c (k : ℕ)
def ex : X → List Bool → List Bool
  | .n, p => incr p
  | .b k, p => incr (strip false k p)
  | .c k, p => strip true k p

def Sem (e : E) (m : S) (x : X) (m' : S) : Prop :=
  ∀ p, W p e → ∀ c, St p m c → ∃ c', Rp c c' ∧ St (ex x p) m' c'

theorem sem_I (r : ℕ) (m : S) : Sem (.I r) m .n (m.inc r) := by
  rintro p hW c ⟨z, e, hz, he, rfl⟩
  obtain ⟨n, hn⟩ | ⟨b, l, n, rfl, h, hc⟩ := W_leaf hW
  · simp at hn
  simp only [chk, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨hr, c1⟩, c2⟩, c3⟩ := hc
  obtain ⟨hb, hf⟩ := WI_bounds h
  obtain ⟨z, rfl⟩ : ∃ y, z = y + 8 := ⟨z - 8, by simp at hz; omega⟩
  have hlen : phys r < (vr m ++ e).length := by
    have := phys_lt r hr; simp [vr]; omega
  have r1 := pass12 h (phys_lt r hr) c1 c2 z _ hlen
  have r2 := pass3 h (by decide +kernel) c3 z (sM (phys r) (vr m ++ e))
  have r3 := boxI (phys r) (vr m ++ e) hlen (rp (z + 7) true ++ false :: false :: b :: l ++ [true])
  rw [vr_inc m e r hr] at r3
  obtain ⟨z', hz', r4⟩ := finish (b :: l) (fine_mono _ (by omega) (fine1b b hf)) (z + 6)
    (vs := vr (m.inc r) ++ e ++ [1]) (by simp)
  refine ⟨_, r1.trans (.trans_right (r2.trans r3) r4), z', e ++ [1], ?_, by simp, ?_⟩
  · simp only [ex, incr_length]; omega
  · simp [ex]

theorem sem_D (r : ℕ) (m : S) (h0 : m.get r ≠ 0) : Sem (.D r) m .n (m.dec r) := by
  rintro p hW c ⟨z, e, hz, he, rfl⟩
  obtain ⟨n, hn⟩ | ⟨b, l, n, rfl, h, hc⟩ := W_leaf hW
  · simp at hn
  simp only [chk, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨hr, -⟩, c1⟩, c2⟩, c3⟩ := hc
  obtain ⟨hb, hf⟩ := WI_bounds h
  obtain ⟨z, rfl⟩ : ∃ y, z = y + 8 := ⟨z - 8, by simp at hz; omega⟩
  have hlen : phys r < (vr m ++ e).length := by
    have := phys_lt r hr; simp [vr]; omega
  have r1 := pass12 h (phys_lt r hr) c1 c2 z _ hlen
  have r2 := pass3 h (by decide +kernel) c3 z (sM (phys r) (vr m ++ e))
  have r3 := boxP (phys r) (vr m ++ e) hlen (by rwa [vr_get m e r hr])
    (rp (z + 7) true ++ false :: false :: b :: l ++ [true])
  rw [vr_dec m e r hr] at r3
  obtain ⟨z', hz', r4⟩ := finish (b :: l) (fine_mono _ (by omega) (fine1b b hf)) (z + 7)
    (vs := vr (m.dec r) ++ e) (by simp [vr])
  refine ⟨_, r1.trans (.trans_right (r2.trans r3) r4), z', e, ?_, he, ?_⟩
  · simp only [ex, incr_length]; omega
  · simp [ex]

theorem sem_D0 (r : ℕ) (m : S) (h0 : m.get r = 0) : Sem (.D r) m (.b 1) m := by
  rintro p hW c ⟨z, e, hz, he, rfl⟩
  obtain ⟨n, hn⟩ | ⟨b, l, n, rfl, h, hc⟩ := W_leaf hW
  · simp at hn
  simp only [chk, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨hr, hb'⟩, c1⟩, c2⟩, c3⟩ := hc
  have : b = false := by simpa using hb'
  subst this
  obtain ⟨hb, hf⟩ := WI_bounds h
  obtain ⟨z, rfl⟩ : ∃ y, z = y + 8 := ⟨z - 8, by simp at hz; omega⟩
  have hel : 0 < e.length := List.length_pos_iff.mpr he
  have hlen : phys r + 1 < (vr m ++ e).length := by
    have := phys_lt r hr; simp [vr]; omega
  have r1 := pass12 h (phys_lt r hr) c1 c2 z (vr m ++ e) (by omega)
  have r2 := pass3 h (by decide +kernel) c3 z (sM (phys r) (vr m ++ e))
  have r3 := boxZ (phys r) (vr m ++ e) hlen (by rwa [vr_get m e r hr])
    (rp (z + 7) true ++ false :: false :: false :: l ++ [true])
  obtain ⟨R, hR⟩ := sR_head (vs := vr m ++ e) (by simp [vr])
  obtain ⟨z', hz', r4⟩ := inc4 l 2 (z + 7) R (fine_mono _ (by omega) hf)
  have r5 : Rt (Z 97 (rp (z + 7) true ++ false :: false :: false :: l ++ [true]) (sR (vr m ++ e)))
      (Z 4 (l ++ [true]) (rp 2 false ++ (rp (z + 7 + 1) true ++ false :: R))) := by
    rw [← hR]
    have := scanL (q := 97) (b := true) (w := true) (by decide +kernel) (z + 7)
      (false :: false :: false :: l ++ [true]) (sR (vr m ++ e))
    refine Relation.ReflTransGen.trans (by simpa using this) ?_
    refine goL (w := true) (q' := 113) (by decide +kernel) ?_
    refine goL (w := false) (q' := 40) (by decide +kernel) ?_
    exact goL (w := false) (q' := 4) (by decide +kernel) .refl
  refine ⟨_, r1.trans (.trans_right (r2.trans (r3.trans r5)) r4), z', e, ?_, he, ?_⟩
  · simp only [ex, strip, incr_length]; simp at hz ⊢; omega
  · simp [ex, strip, hR]

theorem sem_B (k : ℕ) (m : S) : Sem (.B k) m (.b k) m := by
  rintro p hW c ⟨z, e, hz, he, rfl⟩
  obtain ⟨n, hn⟩ | ⟨b, l, n, rfl, h, hc⟩ := W_leaf hW
  · simp at hn
  simp only [chk] at hc
  split at hc
  · rename_i s hs
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨c1, c2⟩ := hc
    obtain ⟨hb, hf⟩ := WI_bounds h
    obtain ⟨z, rfl⟩ : ∃ y, z = y + 8 := ⟨z - 8, by simp at hz; omega⟩
    obtain ⟨L, hl, r1⟩ := local_run h c1
    have hst : strip false k (b :: l) = s ++ L := by rw [hl]; exact sw_strip _ _ _ _ _ hs
    obtain ⟨R, hR⟩ := sR_head (vs := vr m ++ e) (by simp [vr])
    have hfs : fine 0 (s ++ L) := by
      have hsuf : ∀ (l : List Bool) (k : ℕ), ∃ a, l = a ++ strip false k l := by
        intro l
        induction l with
        | nil => intro k; exact ⟨[], by cases k <;> rfl⟩
        | cons x l ih =>
          intro k
          cases k with
          | zero => exact ⟨[], rfl⟩
          | succ k =>
            simp only [strip]; split
            · obtain ⟨a, ha⟩ := ih k; exact ⟨x :: a, by rw [List.cons_append, ← ha]⟩
            · obtain ⟨a, ha⟩ := ih (k + 1); exact ⟨x :: a, by rw [List.cons_append, ← ha]⟩
      obtain ⟨a, ha⟩ := hsuf (b :: l) k
      rw [← hst]
      refine fine_app a _ (k := 1) ?_
      rw [← ha]; exact fine1b b hf
    obtain ⟨z', hz', r4⟩ := inc4 (s ++ L) (9 + (lbk n).length - s.length + z) 0 R hfs
    have r2 := r1 (rp z false ++ true :: sR (vr m ++ e))
    refine ⟨_, .trans_right ?_ r4, z', e, ?_, he, ?_⟩
    · have e1 : rp (z + 8) false = z8 ++ rp z false := by
        rw [z8, rp, rp, List.replicate_append_replicate, Nat.add_comm]
      have e2 : rp (9 + (lbk n).length - s.length + z) false =
        rp (9 + (lbk n).length - s.length) false ++ rp z false := by
          rw [rp, rp, List.replicate_append_replicate]
      rw [A_cons, e1, e2, ← hR]
      simpa [cf, -List.replicate_append_replicate] using r2
    · simp only [ex, incr_length, hst]
      have := congrArg List.length hl
      simp at this hz ⊢; omega
    · simp only [ex, hst, hR]
  · simp at hc

theorem sem_K (k : ℕ) (m : S) : Sem (.K k) m (.c k) m := by
  rintro p hW c ⟨z, e, hz, he, rfl⟩
  obtain ⟨n, hn⟩ | ⟨b, l, n, rfl, h, hc⟩ := W_leaf hW
  · simp at hn
  simp only [chk] at hc
  split at hc
  · rename_i s hs
    simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨i, -, c1, c2⟩ := hc
    obtain ⟨hb, hf⟩ := WI_bounds h
    obtain ⟨z, rfl⟩ : ∃ y, z = y + 8 := ⟨z - 8, by simp at hz; omega⟩
    obtain ⟨L, hl, r1⟩ := local_run h c1
    have hst : strip true k (b :: l) = s ++ L := by rw [hl]; exact sw_strip _ _ _ _ _ hs
    have hfs : fine 0 (s ++ L) := by
      have hsuf : ∀ (l : List Bool) (k : ℕ), ∃ a, l = a ++ strip true k l := by
        intro l
        induction l with
        | nil => intro k; exact ⟨[], by cases k <;> rfl⟩
        | cons x l ih =>
          intro k
          cases k with
          | zero => exact ⟨[], rfl⟩
          | succ k =>
            simp only [strip]; split
            · obtain ⟨a, ha⟩ := ih k; exact ⟨x :: a, by rw [List.cons_append, ← ha]⟩
            · obtain ⟨a, ha⟩ := ih (k + 1); exact ⟨x :: a, by rw [List.cons_append, ← ha]⟩
      obtain ⟨a, ha⟩ := hsuf (b :: l) k
      rw [← hst]
      refine fine_app a _ (k := 1) ?_
      rw [← ha]; exact fine1b b hf
    have r2 := r1 (rp z false ++ true :: sR (vr m ++ e))
    have r3 := ret1 (rp i false ++ (s ++ L))
      (rp (9 + (lbk n).length - s.length - i) false ++ (rp z false ++ true :: sR (vr m ++ e)))
      (fine1_zeros _ _ (fine_fine1 _ hfs))
    refine ⟨_, .trans_right ?_ r3, 9 + (lbk n).length - s.length + z, e, ?_, he, ?_⟩
    · have e1 : rp (z + 8) false = z8 ++ rp z false := by
        rw [z8, rp, rp, List.replicate_append_replicate, Nat.add_comm]
      rw [A_cons, e1]
      simpa [cf, -List.replicate_append_replicate] using r2
    · simp only [ex, hst]
      have := congrArg List.length hl
      simp at this hz ⊢; omega
    · simp only [ex, hst]
      have e3 : rp (9 + (lbk n).length - s.length + z) false =
          rp i false ++ (rp (9 + (lbk n).length - s.length - i) false ++ rp z false) := by
        rw [rp, rp, rp, List.replicate_append_replicate, List.replicate_append_replicate]
        congr 1; omega
      rw [e3]
      simp [A, List.reverse_append, -List.replicate_append_replicate]
  · simp at hc

end K230
end T3

section T4
namespace K230
open Relation

theorem St_car {p n m c} (h : W p (.N n)) : St p m c → St (false :: p) m c := by
  rintro ⟨z, e, hz, he, rfl⟩
  have := (WI_bounds (W_inv h n rfl)).1
  obtain ⟨z, rfl⟩ : ∃ y, z = y + 1 := ⟨z - 1, by omega⟩
  exact ⟨z, e, by simp; omega, he, by simp [A, List.replicate_succ]⟩
theorem St_zero {p m c} : St (false :: p) m c → St p m c := by
  rintro ⟨z, e, hz, he, rfl⟩
  exact ⟨z + 1, e, by simp at hz; omega, he, by simp [A, List.replicate_succ]⟩

section rules
variable {n : ℕ} {a b : E} {m m1 m2 m3 : S}

theorem car_b1 (ha : (nd n).1 = a) (h : Sem a m (.b 1) m1) : Sem (.N n) m .n m1 := by
  intro p hW c hc
  obtain ⟨c', h1, h2⟩ := h _ (ha ▸ hW.car) c (St_car hW hc)
  exact ⟨c', h1, by simpa [ex, strip] using h2⟩
theorem car_b (k : ℕ) (ha : (nd n).1 = a) (h : Sem a m (.b (k + 2)) m1) : Sem (.N n) m (.b (k + 1)) m1 := by
  intro p hW c hc
  obtain ⟨c', h1, h2⟩ := h _ (ha ▸ hW.car) c (St_car hW hc)
  exact ⟨c', h1, by simpa [ex, strip] using h2⟩
theorem car_c (k : ℕ) (ha : (nd n).1 = a) (h : Sem a m (.c (k + 1)) m1) : Sem (.N n) m (.c (k + 1)) m1 := by
  intro p hW c hc
  obtain ⟨c', h1, h2⟩ := h _ (ha ▸ hW.car) c (St_car hW hc)
  exact ⟨c', h1, by simpa [ex, strip] using h2⟩
theorem cdr_n (ha : (nd n).1 = a) (hb : (nd n).2 = b) (h : Sem a m .n m1) (k : Sem b m1 .n m2) :
    Sem (.N n) m .n m2 := by
  intro p hW c hc
  obtain ⟨c', h1, h2⟩ := h _ (ha ▸ hW.car) c (St_car hW hc)
  obtain ⟨c'', h3, h4⟩ := k _ (hb ▸ hW.cdr) c' h2
  exact ⟨c'', h1.trans h3, St_zero h4⟩
theorem cdr_b (j : ℕ) (ha : (nd n).1 = a) (hb : (nd n).2 = b) (h : Sem a m .n m1)
    (k : Sem b m1 (.b (j + 1)) m2) : Sem (.N n) m (.b (j + 1)) m2 := by
  intro p hW c hc
  obtain ⟨c', h1, h2⟩ := h _ (ha ▸ hW.car) c (St_car hW hc)
  obtain ⟨c'', h3, h4⟩ := k _ (hb ▸ hW.cdr) c' h2
  exact ⟨c'', h1.trans h3, by simpa [ex, strip, incr] using h4⟩
theorem cdr_c (j : ℕ) (ha : (nd n).1 = a) (hb : (nd n).2 = b) (h : Sem a m .n m1)
    (k : Sem b m1 (.c (j + 2)) m2) : Sem (.N n) m (.c (j + 1)) m2 := by
  intro p hW c hc
  obtain ⟨c', h1, h2⟩ := h _ (ha ▸ hW.car) c (St_car hW hc)
  obtain ⟨c'', h3, h4⟩ := k _ (hb ▸ hW.cdr) c' h2
  exact ⟨c'', h1.trans h3, by simpa [ex, strip, incr] using h4⟩
theorem cdr_l {x} (ha : (nd n).1 = a) (hb : (nd n).2 = b) (h : Sem a m .n m1)
    (k : Sem b m1 (.c 1) m2) (l : Sem (.N n) m2 x m3) : Sem (.N n) m x m3 := by
  intro p hW c hc
  obtain ⟨c', h1, h2⟩ := h _ (ha ▸ hW.car) c (St_car hW hc)
  obtain ⟨c'', h3, h4⟩ := k _ (hb ▸ hW.cdr) c' h2
  obtain ⟨c3, h5, h6⟩ := l _ hW c'' (by simpa [ex, strip, incr] using h4)
  exact ⟨c3, h1.trans (h3.trans h5), h6⟩
end rules

theorem loop {n r : ℕ} {b : E} (ha : (nd n).1 = .D r) (hb : (nd n).2 = b) (g Q : S → S)
    (hg : ∀ m : S, Sem b m (.c 1) (g m)) (hr : ∀ m : S, (g (m.dec r)).get r = m.get r - 1)
    (h0 : ∀ m : S, m.get r = 0 → Q m = m) (hS : ∀ m : S, m.get r ≠ 0 → Q (g (m.dec r)) = Q m) :
    ∀ m : S, Sem (.N n) m .n (Q m) := by
  have key : ∀ (k : ℕ) (m : S), m.get r = k → Sem (.N n) m .n (Q m) := by
    intro k
    induction k with
    | zero => intro m hm; rw [h0 m hm]; exact car_b1 ha (sem_D0 r m hm)
    | succ k ih =>
      intro m hm
      have := ih (g (m.dec r)) (by rw [hr, hm]; rfl)
      rw [hS m (by omega)] at this
      exact cdr_l ha hb (sem_D r m (by omega)) (hg _) this
  exact fun m => key _ m rfl

theorem b1 (m : S) : Sem (.N 1) m (.c 2) (m.inc 6) := cdr_c 1 (show (nd 1).1 = _ from rfl) (show (nd 1).2 = _ from rfl) (sem_I 6 _) (sem_K 3 _)
theorem b9 (m : S) : Sem (.N 9) m (.c 1) (m.inc 6) := cdr_c 0 (show (nd 9).1 = _ from rfl) (show (nd 9).2 = _ from rfl) (sem_I 6 _) (sem_K 2 _)
theorem b15 (m : S) : Sem (.N 15) m (.c 1) (m.inc 8) := cdr_c 0 (show (nd 15).1 = _ from rfl) (show (nd 15).2 = _ from rfl) (sem_I 8 _) (sem_K 2 _)
theorem b18 (m : S) : Sem (.N 18) m (.c 1) (m.inc 3) := cdr_c 0 (show (nd 18).1 = _ from rfl) (show (nd 18).2 = _ from rfl) (sem_I 3 _) (sem_K 2 _)
theorem b21 (m : S) : Sem (.N 21) m (.c 1) (m.inc 4) := cdr_c 0 (show (nd 21).1 = _ from rfl) (show (nd 21).2 = _ from rfl) (sem_I 4 _) (sem_K 2 _)
theorem b25 (m : S) : Sem (.N 25) m (.c 1) (m.inc 1) := cdr_c 0 (show (nd 25).1 = _ from rfl) (show (nd 25).2 = _ from rfl) (sem_I 1 _) (sem_K 2 _)
theorem b34 (m : S) : Sem (.N 34) m (.c 1) (m.inc 2) := cdr_c 0 (show (nd 34).1 = _ from rfl) (show (nd 34).2 = _ from rfl) (sem_I 2 _) (sem_K 2 _)
theorem b43 (m : S) : Sem (.N 43) m (.c 1) (m.inc 5) := cdr_c 0 (show (nd 43).1 = _ from rfl) (show (nd 43).2 = _ from rfl) (sem_I 5 _) (sem_K 2 _)
theorem b39 (m : S) : Sem (.N 39) m (.c 1) ((m.inc 1).inc 6) := cdr_c 0 (show (nd 39).1 = _ from rfl) (show (nd 39).2 = _ from rfl) (sem_I 1 _) (b1 _)
theorem b2 (m : S) : Sem (.N 2) m (.c 1) ((m.inc 8).inc 6) := cdr_c 0 (show (nd 2).1 = _ from rfl) (show (nd 2).2 = _ from rfl) (sem_I 8 _) (b1 _)
theorem b27 (m : S) : Sem (.N 27) m (.c 1) ((m.inc 7).inc 6) := cdr_c 0 (show (nd 27).1 = _ from rfl) (show (nd 27).2 = _ from rfl) (sem_I 7 _) (b1 _)
theorem n51 (m : S) : Sem (.N 51) m .n ((m.inc 1).inc 1) := cdr_n (show (nd 51).1 = _ from rfl) (show (nd 51).2 = _ from rfl) (sem_I 1 _) (sem_I 1 _)
theorem n52 (m : S) : Sem (.N 52) m .n ((((m.inc 1).inc 1).inc 1).inc 1) := cdr_n (show (nd 52).1 = _ from rfl) (show (nd 52).2 = _ from rfl) (n51 _) (n51 _)
theorem b53 (m : S) : Sem (.N 53) m (.c 1) ((((m.inc 1).inc 1).inc 1).inc 1) := cdr_c 0 (show (nd 53).1 = _ from rfl) (show (nd 53).2 = _ from rfl) (n52 _) (sem_K 2 _)
theorem n3 (m : S) : Sem (.N 3) m .n { m with pl := m.pl + m.np, s1 := m.s1 + m.np, np := 0 } :=
  loop (show (nd 3).1 = _ from rfl) (show (nd 3).2 = _ from rfl) (fun m => (m.inc 8).inc 6) (fun m => { m with pl := m.pl + m.np, s1 := m.s1 + m.np, np := 0 }) b2
    (by intro m; rfl) (by rintro ⟨⟩ h; simp [S.get] at h; simp [h])
    (by rintro ⟨⟩ h; simp [S.get] at h; simp [S.inc, S.dec]; try omega) m
theorem n10 (m : S) : Sem (.N 10) m .n { m with s1 := m.s1 + m.s2, s2 := 0 } :=
  loop (show (nd 10).1 = _ from rfl) (show (nd 10).2 = _ from rfl) (fun m => m.inc 6) (fun m => { m with s1 := m.s1 + m.s2, s2 := 0 }) b9
    (by intro m; rfl) (by rintro ⟨⟩ h; simp [S.get] at h; simp [h])
    (by rintro ⟨⟩ h; simp [S.get] at h; simp [S.inc, S.dec]; try omega) m
theorem n16 (m : S) : Sem (.N 16) m .n { m with pl := m.pl + m.s2, s2 := 0 } :=
  loop (show (nd 16).1 = _ from rfl) (show (nd 16).2 = _ from rfl) (fun m => m.inc 8) (fun m => { m with pl := m.pl + m.s2, s2 := 0 }) b15
    (by intro m; rfl) (by rintro ⟨⟩ h; simp [S.get] at h; simp [h])
    (by rintro ⟨⟩ h; simp [S.get] at h; simp [S.inc, S.dec]; try omega) m
theorem n19 (m : S) : Sem (.N 19) m .n { m with ac := m.ac + m.s1, s1 := 0 } :=
  loop (show (nd 19).1 = _ from rfl) (show (nd 19).2 = _ from rfl) (fun m => m.inc 3) (fun m => { m with ac := m.ac + m.s1, s1 := 0 }) b18
    (by intro m; rfl) (by rintro ⟨⟩ h; simp [S.get] at h; simp [h])
    (by rintro ⟨⟩ h; simp [S.get] at h; simp [S.inc, S.dec]; try omega) m
theorem n22 (m : S) : Sem (.N 22) m .n { m with p1 := m.p1 + m.s1, s1 := 0 } :=
  loop (show (nd 22).1 = _ from rfl) (show (nd 22).2 = _ from rfl) (fun m => m.inc 4) (fun m => { m with p1 := m.p1 + m.s1, s1 := 0 }) b21
    (by intro m; rfl) (by rintro ⟨⟩ h; simp [S.get] at h; simp [h])
    (by rintro ⟨⟩ h; simp [S.get] at h; simp [S.inc, S.dec]; try omega) m
theorem n24 (m : S) : Sem (.N 24) m .n { m with s1 := m.s1 + m.tw, tw := 0 } :=
  loop (show (nd 24).1 = _ from rfl) (show (nd 24).2 = _ from rfl) (fun m => m.inc 6) (fun m => { m with s1 := m.s1 + m.tw, tw := 0 }) b9
    (by intro m; rfl) (by rintro ⟨⟩ h; simp [S.get] at h; simp [h])
    (by rintro ⟨⟩ h; simp [S.get] at h; simp [S.inc, S.dec]; try omega) m
theorem n26 (m : S) : Sem (.N 26) m .n { m with tw := m.tw + m.ws, ws := 0 } :=
  loop (show (nd 26).1 = _ from rfl) (show (nd 26).2 = _ from rfl) (fun m => m.inc 1) (fun m => { m with tw := m.tw + m.ws, ws := 0 }) b25
    (by intro m; rfl) (by rintro ⟨⟩ h; simp [S.get] at h; simp [h])
    (by rintro ⟨⟩ h; simp [S.get] at h; simp [S.inc, S.dec]; try omega) m
theorem n28 (m : S) : Sem (.N 28) m .n { m with s2 := m.s2 + m.tw, s1 := m.s1 + m.tw, tw := 0 } :=
  loop (show (nd 28).1 = _ from rfl) (show (nd 28).2 = _ from rfl) (fun m => (m.inc 7).inc 6) (fun m => { m with s2 := m.s2 + m.tw, s1 := m.s1 + m.tw, tw := 0 }) b27
    (by intro m; rfl) (by rintro ⟨⟩ h; simp [S.get] at h; simp [h])
    (by rintro ⟨⟩ h; simp [S.get] at h; simp [S.inc, S.dec]; try omega) m
theorem n29 (m : S) : Sem (.N 29) m .n { m with tw := m.tw + m.s1, s1 := 0 } :=
  loop (show (nd 29).1 = _ from rfl) (show (nd 29).2 = _ from rfl) (fun m => m.inc 1) (fun m => { m with tw := m.tw + m.s1, s1 := 0 }) b25
    (by intro m; rfl) (by rintro ⟨⟩ h; simp [S.get] at h; simp [h])
    (by rintro ⟨⟩ h; simp [S.get] at h; simp [S.inc, S.dec]; try omega) m
theorem n35 (m : S) : Sem (.N 35) m .n { m with ws := m.ws + m.s2, s2 := 0 } :=
  loop (show (nd 35).1 = _ from rfl) (show (nd 35).2 = _ from rfl) (fun m => m.inc 2) (fun m => { m with ws := m.ws + m.s2, s2 := 0 }) b34
    (by intro m; rfl) (by rintro ⟨⟩ h; simp [S.get] at h; simp [h])
    (by rintro ⟨⟩ h; simp [S.get] at h; simp [S.inc, S.dec]; try omega) m
theorem n40 (m : S) : Sem (.N 40) m .n { m with tw := m.tw + m.p1, s1 := m.s1 + m.p1, p1 := 0 } :=
  loop (show (nd 40).1 = _ from rfl) (show (nd 40).2 = _ from rfl) (fun m => (m.inc 1).inc 6) (fun m => { m with tw := m.tw + m.p1, s1 := m.s1 + m.p1, p1 := 0 }) b39
    (by intro m; rfl) (by rintro ⟨⟩ h; simp [S.get] at h; simp [h])
    (by rintro ⟨⟩ h; simp [S.get] at h; simp [S.inc, S.dec]; try omega) m
theorem n42 (m : S) : Sem (.N 42) m .n { m with tw := m.tw + m.p2, s1 := m.s1 + m.p2, p2 := 0 } :=
  loop (show (nd 42).1 = _ from rfl) (show (nd 42).2 = _ from rfl) (fun m => (m.inc 1).inc 6) (fun m => { m with tw := m.tw + m.p2, s1 := m.s1 + m.p2, p2 := 0 }) b39
    (by intro m; rfl) (by rintro ⟨⟩ h; simp [S.get] at h; simp [h])
    (by rintro ⟨⟩ h; simp [S.get] at h; simp [S.inc, S.dec]; try omega) m
theorem n44 (m : S) : Sem (.N 44) m .n { m with p2 := m.p2 + m.s1, s1 := 0 } :=
  loop (show (nd 44).1 = _ from rfl) (show (nd 44).2 = _ from rfl) (fun m => m.inc 5) (fun m => { m with p2 := m.p2 + m.s1, s1 := 0 }) b43
    (by intro m; rfl) (by rintro ⟨⟩ h; simp [S.get] at h; simp [h])
    (by rintro ⟨⟩ h; simp [S.get] at h; simp [S.inc, S.dec]; try omega) m
theorem n60 (m : S) : Sem (.N 60) m .n { m with tw := m.tw + m.ac, s1 := m.s1 + m.ac, ac := 0 } :=
  loop (show (nd 60).1 = _ from rfl) (show (nd 60).2 = _ from rfl) (fun m => (m.inc 1).inc 6) (fun m => { m with tw := m.tw + m.ac, s1 := m.s1 + m.ac, ac := 0 }) b39
    (by intro m; rfl) (by rintro ⟨⟩ h; simp [S.get] at h; simp [h])
    (by rintro ⟨⟩ h; simp [S.get] at h; simp [S.inc, S.dec]; try omega) m
theorem n145 (m : S) : Sem (.N 145) m .n { m with s2 := m.s2 + m.ac, s1 := m.s1 + m.ac, ac := 0 } :=
  loop (show (nd 145).1 = _ from rfl) (show (nd 145).2 = _ from rfl) (fun m => (m.inc 7).inc 6) (fun m => { m with s2 := m.s2 + m.ac, s1 := m.s1 + m.ac, ac := 0 }) b27
    (by intro m; rfl) (by rintro ⟨⟩ h; simp [S.get] at h; simp [h])
    (by rintro ⟨⟩ h; simp [S.get] at h; simp [S.inc, S.dec]; try omega) m
theorem n160 (m : S) : Sem (.N 160) m .n { m with p2 := m.p2 + m.p1, p1 := 0 } :=
  loop (show (nd 160).1 = _ from rfl) (show (nd 160).2 = _ from rfl) (fun m => m.inc 5) (fun m => { m with p2 := m.p2 + m.p1, p1 := 0 }) b43
    (by intro m; rfl) (by rintro ⟨⟩ h; simp [S.get] at h; simp [h])
    (by rintro ⟨⟩ h; simp [S.get] at h; simp [S.inc, S.dec]; try omega) m
theorem n158 (m : S) : Sem (.N 158) m .n { m with tw := 0 } :=
  loop (show (nd 158).1 = _ from rfl) (show (nd 158).2 = _ from rfl) (fun m => m) (fun m => { m with tw := 0 }) (fun m => sem_K 1 m)
    (by intro m; rfl) (by rintro ⟨⟩ h; simp [S.get] at h; simp [h])
    (by rintro ⟨⟩ h; simp [S.get] at h; simp [S.inc, S.dec]; try omega) m
theorem n154 (m : S) : Sem (.N 154) m .n { m with p2 := 0 } :=
  loop (show (nd 154).1 = _ from rfl) (show (nd 154).2 = _ from rfl) (fun m => m) (fun m => { m with p2 := 0 }) (fun m => sem_K 1 m)
    (by intro m; rfl) (by rintro ⟨⟩ h; simp [S.get] at h; simp [h])
    (by rintro ⟨⟩ h; simp [S.get] at h; simp [S.inc, S.dec]; try omega) m
theorem n54 (m : S) : Sem (.N 54) m .n { m with tw := m.tw + 4 * m.s2, s2 := 0 } :=
  loop (show (nd 54).1 = _ from rfl) (show (nd 54).2 = _ from rfl) (fun m => (((m.inc 1).inc 1).inc 1).inc 1) (fun m => { m with tw := m.tw + 4 * m.s2, s2 := 0 }) b53
    (by intro m; rfl) (by rintro ⟨⟩ h; simp [S.get] at h; simp [h])
    (by rintro ⟨⟩ h; simp [S.get] at h; simp [S.inc, S.dec]; try omega) m

end K230
end T4

section T5
namespace K230
open Relation

/-! pairing -/
def tri : ℕ → ℕ
  | 0 => 0
  | n + 1 => n + 1 + tri n
def P (a b : ℕ) : ℕ := tri (a + b) + b
def uS : ℕ × ℕ → ℕ × ℕ
  | (a + 1, b) => (a, b + 1)
  | (0, b) => (b + 1, 0)
def unP (z : ℕ) : ℕ × ℕ := uS^[z] (0, 0)

theorem P_uS (x : ℕ × ℕ) : P (uS x).1 (uS x).2 = P x.1 x.2 + 1 := by
  rcases x with ⟨_ | a, b⟩
  · simp [uS, P, tri]; omega
  · simp only [uS, P]; rw [show a + (b + 1) = a + 1 + b by omega]; omega
theorem unP_succ (z : ℕ) : unP (z + 1) = uS (unP z) := Function.iterate_succ_apply' _ _ _
theorem P_unP (z : ℕ) : P (unP z).1 (unP z).2 = z := by
  induction z with
  | zero => rfl
  | succ z ih => rw [unP_succ, P_uS, ih]
theorem uS_pred (a b : ℕ) (h : P a b ≠ 0) : ∃ x, uS x = (a, b) := by
  cases b with
  | succ b => exact ⟨(a + 1, b), rfl⟩
  | zero => cases a with
    | zero => simp [P, tri] at h
    | succ a => exact ⟨(0, a), rfl⟩
theorem unP_P : ∀ (n a b : ℕ), P a b = n → unP n = (a, b) := by
  intro n
  induction n with
  | zero =>
    intro a b h
    have hb : b = 0 := by unfold P at h; omega
    subst hb
    cases a with
    | zero => rfl
    | succ a => simp [P, tri] at h
  | succ n ih =>
    intro a b h
    obtain ⟨x, hx⟩ := uS_pred a b (by omega)
    have h1 := P_uS x
    rw [hx] at h1
    rw [unP_succ, ih x.1 x.2 (by simp only at h1; omega), hx]
theorem unP_P' (a b : ℕ) : unP (P a b) = (a, b) := unP_P _ _ _ rfl

/-! unpairing loops -/
theorem n8z (m : S) (h : m.s1 = 0) : Sem (.N 8) m .n m := car_b1 (show (nd 8).1 = _ from rfl) (sem_D0 6 m h)
theorem n8s (m : S) (h : m.s1 ≠ 0) : Sem (.N 8) m (.b 1) (m.dec 6) :=
  cdr_b 0 (show (nd 8).1 = _ from rfl) (show (nd 8).2 = _ from rfl) (sem_D 6 m h) (sem_B 1 _)
def uu (m : S) : S := { m with s1 := (uS (m.s1, m.s2)).1, s2 := (uS (m.s1, m.s2)).2 }
theorem n11 (m : S) : Sem (.N 11) (m.inc 7) .n (uu m) := by
  rcases m with ⟨a0, a1, a2, a3, a4, a5, _ | a6, a7, a8⟩
  · have h1 := n10 ((⟨a0, a1, a2, a3, a4, a5, 0, a7, a8⟩ : S).inc 7)
    have h2 := cdr_n (show (nd 11).1 = _ from rfl) (show (nd 11).2 = _ from rfl) (n8z ((⟨a0, a1, a2, a3, a4, a5, 0, a7, a8⟩ : S).inc 7) rfl) h1
    simpa [uu, uS, S.inc] using h2
  · exact car_b1 (show (nd 11).1 = _ from rfl) (n8s _ (by simp [S.inc]))
theorem b13 (m : S) : Sem (.N 13) m (.c 1) (uu m) :=
  cdr_c 0 (show (nd 13).1 = _ from rfl) (show (nd 13).2 = _ from rfl) (sem_I 7 m) (cdr_c 1 (show (nd 12).1 = _ from rfl) (show (nd 12).2 = _ from rfl) (n11 m) (sem_K 3 _))
theorem n14 (m : S) : Sem (.N 14) m .n { m with
    pl := 0, s1 := (uS^[m.pl] (m.s1, m.s2)).1, s2 := (uS^[m.pl] (m.s1, m.s2)).2 } :=
  loop (show (nd 14).1 = _ from rfl) (show (nd 14).2 = _ from rfl) uu (fun m => { m with
    pl := 0, s1 := (uS^[m.pl] (m.s1, m.s2)).1, s2 := (uS^[m.pl] (m.s1, m.s2)).2 }) b13
    (by intro m; rfl) (by rintro ⟨⟩ h; simp [S.get] at h; simp [h])
    (by
      rintro ⟨a0, a1, a2, a3, a4, a5, a6, a7, _ | a8⟩ h
      · simp [S.get] at h
      · simp [S.dec, uu, Function.iterate_succ_apply]) m
theorem n49 (m : S) : Sem (.N 49) m .n { m with
    ws := 0, s1 := (uS^[m.ws] (m.s1, m.s2)).1, s2 := (uS^[m.ws] (m.s1, m.s2)).2 } :=
  loop (show (nd 49).1 = _ from rfl) (show (nd 49).2 = _ from rfl) uu (fun m => { m with
    ws := 0, s1 := (uS^[m.ws] (m.s1, m.s2)).1, s2 := (uS^[m.ws] (m.s1, m.s2)).2 }) b13
    (by intro m; rfl) (by rintro ⟨⟩ h; simp [S.get] at h; simp [h])
    (by
      rintro ⟨a0, a1, _ | a2, a3, a4, a5, a6, a7, a8⟩ h
      · simp [S.get] at h
      · simp [S.dec, uu, Function.iterate_succ_apply]) m

/-! the pairing loop -/
theorem n33 : ∀ (k : ℕ) (m : S), m.s1 + m.tw = k →
    Sem (.N 33) m .n { m with tw := 0, s1 := 0, s2 := m.s2 + P m.s1 m.tw } := by
  intro k
  induction k with
  | zero =>
    rintro ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8⟩ h
    have h1 : a6 = 0 := by simp at h; omega
    have h2 : a1 = 0 := by simp at h; omega
    subst h1; subst h2
    have h3 := n28 ⟨a0, 0, a2, a3, a4, a5, 0, a7, a8⟩
    have h4 := cdr_n (show (nd 33).1 = _ from rfl) (show (nd 33).2 = _ from rfl) h3 (car_b1 (show (nd 32).1 = _ from rfl) (sem_D0 6 _ rfl))
    simpa [P, tri] using h4
  | succ k ih =>
    rintro ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8⟩ h
    simp only at h
    have h3 := n28 ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8⟩
    have h5 := ih ⟨a0, k, a2, a3, a4, a5, 0, a7 + a1 + 1, a8⟩ (by simp)
    simp only [h] at h3
    have h4 : Sem (.N 32) ⟨a0, 0, a2, a3, a4, a5, k + 1, a7 + a1, a8⟩ (.c 1)
        ⟨a0, k, a2, a3, a4, a5, 0, a7 + a1 + 1, a8⟩ := by
      refine cdr_c 0 (show (nd 32).1 = _ from rfl) (show (nd 32).2 = _ from rfl) (sem_D 6 _ (by simp [S.get])) ?_
      refine cdr_c 1 (show (nd 31).1 = _ from rfl) (show (nd 31).2 = _ from rfl) (cdr_n (show (nd 30).1 = _ from rfl) (show (nd 30).2 = _ from rfl) (sem_I 7 _) ?_) (sem_K 3 _)
      show Sem (.N 29) _ .n _
      have := n29 (((⟨a0, 0, a2, a3, a4, a5, k + 1, a7 + a1, a8⟩ : S).dec 6).inc 7)
      simpa [S.dec, S.inc] using this
    have h6 := cdr_l (show (nd 33).1 = _ from rfl) (show (nd 33).2 = _ from rfl) h3 h4 h5
    have e : a7 + a1 + 1 + P 0 k = a7 + P a6 a1 := by
      unfold P; rw [h, Nat.zero_add]; simp only [tri]; omega
    simp only [e] at h6
    exact h6

/-! the equality test -/
theorem n153 : ∀ (k : ℕ) (m : S), m.s1 = k → Sem (.N 153) m .n
    { m with s1 := 0, p2 := if k ≤ m.p2 then m.p2 - k else k - m.p2 } := by
  intro k
  induction k with
  | zero =>
    rintro ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8⟩ h
    simp only at h; subst h
    have := car_b1 (n := 153) (show (nd 153).1 = _ from rfl) (sem_D0 6 ⟨a0, a1, a2, a3, a4, a5, 0, a7, a8⟩ rfl)
    simpa using this
  | succ k ih =>
    rintro ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8⟩ h
    simp only at h; subst h
    have h1 := sem_D 6 ⟨a0, a1, a2, a3, a4, a5, k + 1, a7, a8⟩ (by simp [S.get])
    cases a5 with
    | zero =>
      have h2 : Sem (.N 152) ⟨a0, a1, a2, a3, a4, 0, k, a7, a8⟩ .n
          ⟨a0, a1, a2, a3, a4, k + 1, 0, a7, a8⟩ := by
        refine cdr_n (show (nd 152).1 = _ from rfl) (show (nd 152).2 = _ from rfl) (car_b1 (show (nd 150).1 = _ from rfl) (sem_D0 5 _ rfl)) ?_
        refine cdr_n (show (nd 151).1 = _ from rfl) (show (nd 151).2 = _ from rfl) (n44 _) ?_
        show Sem (.I 5) _ .n _
        have := sem_I 5 ⟨a0, a1, a2, a3, a4, 0 + k, 0, a7, a8⟩
        simpa [S.inc] using this
      have := cdr_n (show (nd 153).1 = _ from rfl) (show (nd 153).2 = _ from rfl) h1 h2
      simpa using this
    | succ a5 =>
      have h2 : Sem (.N 152) ⟨a0, a1, a2, a3, a4, a5 + 1, k, a7, a8⟩ (.c 1)
          ⟨a0, a1, a2, a3, a4, a5, k, a7, a8⟩ :=
        car_c 0 (show (nd 152).1 = _ from rfl) (cdr_c 0 (show (nd 150).1 = _ from rfl) (show (nd 150).2 = _ from rfl) (sem_D 5 _ (by simp [S.get])) (sem_K 2 _))
      have := cdr_l (show (nd 153).1 = _ from rfl) (show (nd 153).2 = _ from rfl) h1 h2 (ih _ rfl)
      simpa using this

theorem eq157 (m : S) (h : m.s1 = m.p2) : Sem (.N 157) m .n { m with s1 := 0, p2 := 0 } := by
  have h1 := n153 _ m rfl
  rw [h] at h1
  simp only [le_refl, if_true, Nat.sub_self] at h1
  exact cdr_n (show (nd 157).1 = _ from rfl) (show (nd 157).2 = _ from rfl) h1 (car_b1 (show (nd 156).1 = _ from rfl) (sem_D0 5 _ rfl))
theorem ne157 (m : S) (h : m.s1 ≠ m.p2) : Sem (.N 157) m (.b 1) { m with s1 := 0, p2 := 0 } := by
  have h1 := n153 _ m rfl
  refine cdr_b 0 (show (nd 157).1 = _ from rfl) (show (nd 157).2 = _ from rfl) h1 (cdr_b 0 (show (nd 156).1 = _ from rfl) (show (nd 156).2 = _ from rfl) (sem_D 5 _ ?_)
    (cdr_b 0 (show (nd 155).1 = _ from rfl) (show (nd 155).2 = _ from rfl) (n154 _) (sem_B 1 _)))
  simp only [S.get]; split <;> omega

/-! straight-line code on clean registers -/
def Cl (e : E) (f : S → S) : Prop := ∀ m, m.s1 = 0 → m.s2 = 0 →
  Sem e m .n (f m) ∧ (f m).s1 = 0 ∧ (f m).s2 = 0
def Cs (e : E) (f : S → S) : Prop := ∀ m, m.s1 = 0 → m.s2 = 0 → Sem e m .n (f m)

theorem Cl.seq {n a b f g} (ha : (nd n).1 = a) (hb : (nd n).2 = b) (h : Cl a f) (k : Cl b g) :
    Cl (.N n) (fun m => g (f m)) := fun m h1 h2 =>
  ⟨cdr_n ha hb (h m h1 h2).1 (k _ (h m h1 h2).2.1 (h m h1 h2).2.2).1,
    (k _ (h m h1 h2).2.1 (h m h1 h2).2.2).2⟩
theorem Cl.tail {n a b f g} (ha : (nd n).1 = a) (hb : (nd n).2 = b) (h : Cl a f) (k : Cs b g) :
    Cs (.N n) (fun m => g (f m)) := fun m h1 h2 =>
  cdr_n ha hb (h m h1 h2).1 (k _ (h m h1 h2).2.1 (h m h1 h2).2.2)

def fI (m : S) : S := { m with tw := m.tw + 1 }
def f51 (m : S) : S := { m with tw := m.tw + 2 }
def f38 (m : S) : S := { m with ws := P m.tw m.ws, tw := 0 }
def f41 (m : S) : S := { m with tw := m.tw + m.p1 }
def f45 (m : S) : S := { m with tw := m.tw + m.p2 }
def f61 (m : S) : S := { m with tw := m.tw + m.ac }
def f56 (m : S) : S := { m with tw := 4 * P (unP m.ws).1 m.tw, ws := (unP m.ws).2 }
def f20 (m : S) : S := { m with ac := m.ac + (unP m.pl).1, pl := (unP m.pl).2 }
def f23 (m : S) : S := { m with p1 := m.p1 + (unP m.pl).1, pl := (unP m.pl).2 }
def f59 (m : S) : S := { m with p2 := m.p2 + (unP m.pl).1, pl := (unP m.pl).2 }
def f64 (m : S) : S := { m with tw := m.tw + (unP m.pl).1, pl := (unP m.pl).2 }
def f173 (m : S) : S := { m with p2 := m.p2 + (unP m.ws).1, ws := (unP m.ws).2 }

theorem cI : Cl (.I 1) fI := fun m h1 h2 => ⟨sem_I 1 m, h1, h2⟩
theorem c51 : Cl (.N 51) f51 := fun m h1 h2 => ⟨n51 m, h1, h2⟩
theorem c38 : Cl (.N 38) f38 := by
  rintro ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8⟩ h1 h2
  simp only at h1 h2; subst h1; subst h2
  refine ⟨?_, rfl, rfl⟩
  have := cdr_n (show (nd 38).1 = _ from rfl) (show (nd 38).2 = _ from rfl) (n24 _) (cdr_n (show (nd 37).1 = _ from rfl) (show (nd 37).2 = _ from rfl) (n26 _) (cdr_n (show (nd 36).1 = _ from rfl) (show (nd 36).2 = _ from rfl) (n33 _ _ rfl) (n35 _)))
    (m := ⟨a0, a1, a2, a3, a4, a5, 0, 0, a8⟩)
  simpa [f38] using this
theorem c41 : Cl (.N 41) f41 := by
  rintro ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8⟩ h1 h2
  simp only at h1 h2; subst h1; subst h2
  refine ⟨?_, rfl, rfl⟩
  have := cdr_n (show (nd 41).1 = _ from rfl) (show (nd 41).2 = _ from rfl) (n40 _) (n22 _) (m := ⟨a0, a1, a2, a3, a4, a5, 0, 0, a8⟩)
  simpa [f41] using this
theorem c45 : Cl (.N 45) f45 := by
  rintro ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8⟩ h1 h2
  simp only at h1 h2; subst h1; subst h2
  refine ⟨?_, rfl, rfl⟩
  have := cdr_n (show (nd 45).1 = _ from rfl) (show (nd 45).2 = _ from rfl) (n42 _) (n44 _) (m := ⟨a0, a1, a2, a3, a4, a5, 0, 0, a8⟩)
  simpa [f45] using this
theorem c61 : Cl (.N 61) f61 := by
  rintro ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8⟩ h1 h2
  simp only at h1 h2; subst h1; subst h2
  refine ⟨?_, rfl, rfl⟩
  have := cdr_n (show (nd 61).1 = _ from rfl) (show (nd 61).2 = _ from rfl) (n60 _) (n19 _) (m := ⟨a0, a1, a2, a3, a4, a5, 0, 0, a8⟩)
  simpa [f61] using this
theorem n50 (m : S) (h1 : m.s1 = 0) (h2 : m.s2 = 0) :
    Sem (.N 50) m .n { m with s1 := (unP m.ws).1, ws := (unP m.ws).2 } := by
  rcases m with ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8⟩
  simp only at h1 h2; subst h1; subst h2
  have := cdr_n (show (nd 50).1 = _ from rfl) (show (nd 50).2 = _ from rfl) (n49 _) (n35 _) (m := ⟨a0, a1, a2, a3, a4, a5, 0, 0, a8⟩)
  simpa [unP] using this
theorem n17 (m : S) (h1 : m.s1 = 0) (h2 : m.s2 = 0) :
    Sem (.N 17) m .n { m with s1 := (unP m.pl).1, pl := (unP m.pl).2 } := by
  rcases m with ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8⟩
  simp only at h1 h2; subst h1; subst h2
  have := cdr_n (show (nd 17).1 = _ from rfl) (show (nd 17).2 = _ from rfl) (n14 _) (n16 _) (m := ⟨a0, a1, a2, a3, a4, a5, 0, 0, a8⟩)
  simpa [unP] using this
theorem c56 : Cl (.N 56) f56 := by
  rintro ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8⟩ h1 h2
  simp only at h1 h2; subst h1; subst h2
  refine ⟨?_, rfl, rfl⟩
  have := cdr_n (show (nd 56).1 = _ from rfl) (show (nd 56).2 = _ from rfl) (n50 _ rfl rfl) (cdr_n (show (nd 55).1 = _ from rfl) (show (nd 55).2 = _ from rfl) (n33 _ _ rfl) (n54 _))
    (m := ⟨a0, a1, a2, a3, a4, a5, 0, 0, a8⟩)
  simpa [f56] using this
theorem c20 : Cl (.N 20) f20 := by
  rintro ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8⟩ h1 h2
  simp only at h1 h2; subst h1; subst h2
  refine ⟨?_, rfl, rfl⟩
  have := cdr_n (show (nd 20).1 = _ from rfl) (show (nd 20).2 = _ from rfl) (n17 _ rfl rfl) (n19 _) (m := ⟨a0, a1, a2, a3, a4, a5, 0, 0, a8⟩)
  simpa [f20] using this
theorem c23 : Cl (.N 23) f23 := by
  rintro ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8⟩ h1 h2
  simp only at h1 h2; subst h1; subst h2
  refine ⟨?_, rfl, rfl⟩
  have := cdr_n (show (nd 23).1 = _ from rfl) (show (nd 23).2 = _ from rfl) (n17 _ rfl rfl) (n22 _) (m := ⟨a0, a1, a2, a3, a4, a5, 0, 0, a8⟩)
  simpa [f23] using this
theorem c59 : Cl (.N 59) f59 := by
  rintro ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8⟩ h1 h2
  simp only at h1 h2; subst h1; subst h2
  refine ⟨?_, rfl, rfl⟩
  have := cdr_n (show (nd 59).1 = _ from rfl) (show (nd 59).2 = _ from rfl) (n17 _ rfl rfl) (n44 _) (m := ⟨a0, a1, a2, a3, a4, a5, 0, 0, a8⟩)
  simpa [f59] using this
theorem c64 : Cl (.N 64) f64 := by
  rintro ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8⟩ h1 h2
  simp only at h1 h2; subst h1; subst h2
  refine ⟨?_, rfl, rfl⟩
  have := cdr_n (show (nd 64).1 = _ from rfl) (show (nd 64).2 = _ from rfl) (n17 _ rfl rfl) (n29 _) (m := ⟨a0, a1, a2, a3, a4, a5, 0, 0, a8⟩)
  simpa [f64] using this
theorem c173 : Cl (.N 173) f173 := by
  rintro ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8⟩ h1 h2
  simp only at h1 h2; subst h1; subst h2
  refine ⟨?_, rfl, rfl⟩
  have := cdr_n (show (nd 173).1 = _ from rfl) (show (nd 173).2 = _ from rfl) (n50 _ rfl rfl) (n44 _) (m := ⟨a0, a1, a2, a3, a4, a5, 0, 0, a8⟩)
  simpa [f173] using this

def f145 (m : S) : S := { m with s2 := m.s2 + m.ac, s1 := m.s1 + m.ac, ac := 0 }
theorem t145 : Cs (.N 145) f145 := fun m _ _ => n145 m
def f163 (m : S) : S :=
  { m with tw := if m.s1 = m.p2 ∨ m.s2 = m.p1 then 0 else m.tw, s1 := 0, s2 := 0, p1 := 0, p2 := 0 }
theorem n159 (m : S) : Sem (.N 159) m .n
    { m with tw := if m.s1 = m.p2 then 0 else m.tw, s1 := 0, p2 := 0 } := by
  by_cases h : m.s1 = m.p2
  · rw [if_pos h]; exact cdr_n (show (nd 159).1 = _ from rfl) (show (nd 159).2 = _ from rfl) (eq157 m h) (n158 _)
  · rw [if_neg h]; exact car_b1 (show (nd 159).1 = _ from rfl) (ne157 m h)
theorem n163 (m : S) : Sem (.N 163) m .n (f163 m) := by
  have := cdr_n (show (nd 163).1 = _ from rfl) (show (nd 163).2 = _ from rfl) (cdr_n (show (nd 162).1 = _ from rfl) (show (nd 162).2 = _ from rfl) (n159 m) (cdr_n (show (nd 161).1 = _ from rfl) (show (nd 161).2 = _ from rfl) (n10 _) (n160 _))) (n159 _)
  refine cast ?_ this
  congr 1
  rcases m with ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8⟩
  simp only [f163, S.mk.injEq, Nat.zero_add]
  by_cases h1 : a6 = a5 <;> by_cases h2 : a7 = a4 <;> simp [h1, h2]

end K230
end T5

section T6
namespace K230
open Relation
def f46 (m : S) : S := f45 (f38 m)
theorem c46 : Cl (.N 46) f46 := Cl.seq (f := f38) (g := f45) (show (nd 46).1 = _ from rfl) (show (nd 46).2 = _ from rfl) c38 c45
def f47 (m : S) : S := f46 (f41 m)
theorem c47 : Cl (.N 47) f47 := Cl.seq (f := f41) (g := f46) (show (nd 47).1 = _ from rfl) (show (nd 47).2 = _ from rfl) c41 c46
def f48 (m : S) : S := f47 (f38 m)
theorem c48 : Cl (.N 48) f48 := Cl.seq (f := f38) (g := f47) (show (nd 48).1 = _ from rfl) (show (nd 48).2 = _ from rfl) c38 c47
def f57 (m : S) : S := f51 (f56 m)
theorem c57 : Cl (.N 57) f57 := Cl.seq (f := f56) (g := f51) (show (nd 57).1 = _ from rfl) (show (nd 57).2 = _ from rfl) c56 c51
def f58 (m : S) : S := f57 (f48 m)
theorem c58 : Cl (.N 58) f58 := Cl.seq (f := f48) (g := f57) (show (nd 58).1 = _ from rfl) (show (nd 58).2 = _ from rfl) c48 c57
def f62 (m : S) : S := f61 (f38 m)
theorem c62 : Cl (.N 62) f62 := Cl.seq (f := f38) (g := f61) (show (nd 62).1 = _ from rfl) (show (nd 62).2 = _ from rfl) c38 c61
def f63 (m : S) : S := f38 (f62 m)
theorem c63 : Cl (.N 63) f63 := Cl.seq (f := f62) (g := f38) (show (nd 63).1 = _ from rfl) (show (nd 63).2 = _ from rfl) c62 c38
def f65 (m : S) : S := f56 (f64 m)
theorem c65 : Cl (.N 65) f65 := Cl.seq (f := f64) (g := f56) (show (nd 65).1 = _ from rfl) (show (nd 65).2 = _ from rfl) c64 c56
def f66 (m : S) : S := f65 (f63 m)
theorem c66 : Cl (.N 66) f66 := Cl.seq (f := f63) (g := f65) (show (nd 66).1 = _ from rfl) (show (nd 66).2 = _ from rfl) c63 c65
def f67 (m : S) : S := f41 (f38 m)
theorem c67 : Cl (.N 67) f67 := Cl.seq (f := f38) (g := f41) (show (nd 67).1 = _ from rfl) (show (nd 67).2 = _ from rfl) c38 c41
def f68 (m : S) : S := f56 (f67 m)
theorem c68 : Cl (.N 68) f68 := Cl.seq (f := f67) (g := f56) (show (nd 68).1 = _ from rfl) (show (nd 68).2 = _ from rfl) c67 c56
def f69 (m : S) : S := f68 (f66 m)
theorem c69 : Cl (.N 69) f69 := Cl.seq (f := f66) (g := f68) (show (nd 69).1 = _ from rfl) (show (nd 69).2 = _ from rfl) c66 c68
def f70 (m : S) : S := f69 (f59 m)
theorem c70 : Cl (.N 70) f70 := Cl.seq (f := f59) (g := f69) (show (nd 70).1 = _ from rfl) (show (nd 70).2 = _ from rfl) c59 c69
def f71 (m : S) : S := f62 (f67 m)
theorem c71 : Cl (.N 71) f71 := Cl.seq (f := f67) (g := f62) (show (nd 71).1 = _ from rfl) (show (nd 71).2 = _ from rfl) c67 c62
def f72 (m : S) : S := f56 (f71 m)
theorem c72 : Cl (.N 72) f72 := Cl.seq (f := f71) (g := f56) (show (nd 72).1 = _ from rfl) (show (nd 72).2 = _ from rfl) c71 c56
def f73 (m : S) : S := f62 (f46 m)
theorem c73 : Cl (.N 73) f73 := Cl.seq (f := f46) (g := f62) (show (nd 73).1 = _ from rfl) (show (nd 73).2 = _ from rfl) c46 c62
def f74 (m : S) : S := f56 (f56 m)
theorem c74 : Cl (.N 74) f74 := Cl.seq (f := f56) (g := f56) (show (nd 74).1 = _ from rfl) (show (nd 74).2 = _ from rfl) c56 c56
def f75 (m : S) : S := f74 (f73 m)
theorem c75 : Cl (.N 75) f75 := Cl.seq (f := f73) (g := f74) (show (nd 75).1 = _ from rfl) (show (nd 75).2 = _ from rfl) c73 c74
def f76 (m : S) : S := fI (f56 m)
theorem c76 : Cl (.N 76) f76 := Cl.seq (f := f56) (g := fI) (show (nd 76).1 = _ from rfl) (show (nd 76).2 = _ from rfl) c56 cI
def f77 (m : S) : S := f76 (f67 m)
theorem c77 : Cl (.N 77) f77 := Cl.seq (f := f67) (g := f76) (show (nd 77).1 = _ from rfl) (show (nd 77).2 = _ from rfl) c67 c76
def f78 (m : S) : S := f77 (f62 m)
theorem c78 : Cl (.N 78) f78 := Cl.seq (f := f62) (g := f77) (show (nd 78).1 = _ from rfl) (show (nd 78).2 = _ from rfl) c62 c77
def f79 (m : S) : S := f45 (f63 m)
theorem c79 : Cl (.N 79) f79 := Cl.seq (f := f63) (g := f45) (show (nd 79).1 = _ from rfl) (show (nd 79).2 = _ from rfl) c63 c45
def f80 (m : S) : S := f76 (f79 m)
theorem c80 : Cl (.N 80) f80 := Cl.seq (f := f79) (g := f76) (show (nd 80).1 = _ from rfl) (show (nd 80).2 = _ from rfl) c79 c76
def f81 (m : S) : S := f80 (f51 m)
theorem c81 : Cl (.N 81) f81 := Cl.seq (f := f51) (g := f80) (show (nd 81).1 = _ from rfl) (show (nd 81).2 = _ from rfl) c51 c80
def f82 (m : S) : S := f81 (f78 m)
theorem c82 : Cl (.N 82) f82 := Cl.seq (f := f78) (g := f81) (show (nd 82).1 = _ from rfl) (show (nd 82).2 = _ from rfl) c78 c81
def f83 (m : S) : S := f82 (f56 m)
theorem c83 : Cl (.N 83) f83 := Cl.seq (f := f56) (g := f82) (show (nd 83).1 = _ from rfl) (show (nd 83).2 = _ from rfl) c56 c82
def f84 (m : S) : S := f83 (f75 m)
theorem c84 : Cl (.N 84) f84 := Cl.seq (f := f75) (g := f83) (show (nd 84).1 = _ from rfl) (show (nd 84).2 = _ from rfl) c75 c83
def f85 (m : S) : S := f84 (f72 m)
theorem c85 : Cl (.N 85) f85 := Cl.seq (f := f72) (g := f84) (show (nd 85).1 = _ from rfl) (show (nd 85).2 = _ from rfl) c72 c84
def f86 (m : S) : S := f85 (f70 m)
theorem c86 : Cl (.N 86) f86 := Cl.seq (f := f70) (g := f85) (show (nd 86).1 = _ from rfl) (show (nd 86).2 = _ from rfl) c70 c85
def f87 (m : S) : S := fI (f58 m)
theorem c87 : Cl (.N 87) f87 := Cl.seq (f := f58) (g := fI) (show (nd 87).1 = _ from rfl) (show (nd 87).2 = _ from rfl) c58 cI
def f88 (m : S) : S := f67 (f74 m)
theorem c88 : Cl (.N 88) f88 := Cl.seq (f := f74) (g := f67) (show (nd 88).1 = _ from rfl) (show (nd 88).2 = _ from rfl) c74 c67
def f89 (m : S) : S := f88 (f87 m)
theorem c89 : Cl (.N 89) f89 := Cl.seq (f := f87) (g := f88) (show (nd 89).1 = _ from rfl) (show (nd 89).2 = _ from rfl) c87 c88
def f90 (m : S) : S := f89 (f51 m)
theorem c90 : Cl (.N 90) f90 := Cl.seq (f := f51) (g := f89) (show (nd 90).1 = _ from rfl) (show (nd 90).2 = _ from rfl) c51 c89
def f91 (m : S) : S := f57 (f71 m)
theorem c91 : Cl (.N 91) f91 := Cl.seq (f := f71) (g := f57) (show (nd 91).1 = _ from rfl) (show (nd 91).2 = _ from rfl) c71 c57
def f92 (m : S) : S := fI (f38 m)
theorem c92 : Cl (.N 92) f92 := Cl.seq (f := f38) (g := fI) (show (nd 92).1 = _ from rfl) (show (nd 92).2 = _ from rfl) c38 cI
def f93 (m : S) : S := f56 (f92 m)
theorem c93 : Cl (.N 93) f93 := Cl.seq (f := f92) (g := f56) (show (nd 93).1 = _ from rfl) (show (nd 93).2 = _ from rfl) c92 c56
def f94 (m : S) : S := f93 (f57 m)
theorem c94 : Cl (.N 94) f94 := Cl.seq (f := f57) (g := f93) (show (nd 94).1 = _ from rfl) (show (nd 94).2 = _ from rfl) c57 c93
def f95 (m : S) : S := f94 (f93 m)
theorem c95 : Cl (.N 95) f95 := Cl.seq (f := f93) (g := f94) (show (nd 95).1 = _ from rfl) (show (nd 95).2 = _ from rfl) c93 c94
def f96 (m : S) : S := f62 (f95 m)
theorem c96 : Cl (.N 96) f96 := Cl.seq (f := f95) (g := f62) (show (nd 96).1 = _ from rfl) (show (nd 96).2 = _ from rfl) c95 c62
def f97 (m : S) : S := f96 (f91 m)
theorem c97 : Cl (.N 97) f97 := Cl.seq (f := f91) (g := f96) (show (nd 97).1 = _ from rfl) (show (nd 97).2 = _ from rfl) c91 c96
def f98 (m : S) : S := f97 (f90 m)
theorem c98 : Cl (.N 98) f98 := Cl.seq (f := f90) (g := f97) (show (nd 98).1 = _ from rfl) (show (nd 98).2 = _ from rfl) c90 c97
def f99 (m : S) : S := f76 (f48 m)
theorem c99 : Cl (.N 99) f99 := Cl.seq (f := f48) (g := f76) (show (nd 99).1 = _ from rfl) (show (nd 99).2 = _ from rfl) c48 c76
def f100 (m : S) : S := f73 (f88 m)
theorem c100 : Cl (.N 100) f100 := Cl.seq (f := f88) (g := f73) (show (nd 100).1 = _ from rfl) (show (nd 100).2 = _ from rfl) c88 c73
def f101 (m : S) : S := f100 (f99 m)
theorem c101 : Cl (.N 101) f101 := Cl.seq (f := f99) (g := f100) (show (nd 101).1 = _ from rfl) (show (nd 101).2 = _ from rfl) c99 c100
def f102 (m : S) : S := f56 (f57 m)
theorem c102 : Cl (.N 102) f102 := Cl.seq (f := f57) (g := f56) (show (nd 102).1 = _ from rfl) (show (nd 102).2 = _ from rfl) c57 c56
def f103 (m : S) : S := f87 (f102 m)
theorem c103 : Cl (.N 103) f103 := Cl.seq (f := f102) (g := f87) (show (nd 103).1 = _ from rfl) (show (nd 103).2 = _ from rfl) c102 c87
def f104 (m : S) : S := f103 (f91 m)
theorem c104 : Cl (.N 104) f104 := Cl.seq (f := f91) (g := f103) (show (nd 104).1 = _ from rfl) (show (nd 104).2 = _ from rfl) c91 c103
def f105 (m : S) : S := f104 (f46 m)
theorem c105 : Cl (.N 105) f105 := Cl.seq (f := f46) (g := f104) (show (nd 105).1 = _ from rfl) (show (nd 105).2 = _ from rfl) c46 c104
def f106 (m : S) : S := f80 (f78 m)
theorem c106 : Cl (.N 106) f106 := Cl.seq (f := f78) (g := f80) (show (nd 106).1 = _ from rfl) (show (nd 106).2 = _ from rfl) c78 c80
def f107 (m : S) : S := f100 (f106 m)
theorem c107 : Cl (.N 107) f107 := Cl.seq (f := f106) (g := f100) (show (nd 107).1 = _ from rfl) (show (nd 107).2 = _ from rfl) c106 c100
def f108 (m : S) : S := f107 (f105 m)
theorem c108 : Cl (.N 108) f108 := Cl.seq (f := f105) (g := f107) (show (nd 108).1 = _ from rfl) (show (nd 108).2 = _ from rfl) c105 c107
def f109 (m : S) : S := f108 (f51 m)
theorem c109 : Cl (.N 109) f109 := Cl.seq (f := f51) (g := f108) (show (nd 109).1 = _ from rfl) (show (nd 109).2 = _ from rfl) c51 c108
def f110 (m : S) : S := f57 (f56 m)
theorem c110 : Cl (.N 110) f110 := Cl.seq (f := f56) (g := f57) (show (nd 110).1 = _ from rfl) (show (nd 110).2 = _ from rfl) c56 c57
def f111 (m : S) : S := f110 (f109 m)
theorem c111 : Cl (.N 111) f111 := Cl.seq (f := f109) (g := f110) (show (nd 111).1 = _ from rfl) (show (nd 111).2 = _ from rfl) c109 c110
def f112 (m : S) : S := f111 (f102 m)
theorem c112 : Cl (.N 112) f112 := Cl.seq (f := f102) (g := f111) (show (nd 112).1 = _ from rfl) (show (nd 112).2 = _ from rfl) c102 c111
def f113 (m : S) : S := f112 (f101 m)
theorem c113 : Cl (.N 113) f113 := Cl.seq (f := f101) (g := f112) (show (nd 113).1 = _ from rfl) (show (nd 113).2 = _ from rfl) c101 c112
def f114 (m : S) : S := f113 (f83 m)
theorem c114 : Cl (.N 114) f114 := Cl.seq (f := f83) (g := f113) (show (nd 114).1 = _ from rfl) (show (nd 114).2 = _ from rfl) c83 c113
def f115 (m : S) : S := f88 (f91 m)
theorem c115 : Cl (.N 115) f115 := Cl.seq (f := f91) (g := f88) (show (nd 115).1 = _ from rfl) (show (nd 115).2 = _ from rfl) c91 c88
def f116 (m : S) : S := f115 (f58 m)
theorem c116 : Cl (.N 116) f116 := Cl.seq (f := f58) (g := f115) (show (nd 116).1 = _ from rfl) (show (nd 116).2 = _ from rfl) c58 c115
def f117 (m : S) : S := f96 (f87 m)
theorem c117 : Cl (.N 117) f117 := Cl.seq (f := f87) (g := f96) (show (nd 117).1 = _ from rfl) (show (nd 117).2 = _ from rfl) c87 c96
def f118 (m : S) : S := f117 (f116 m)
theorem c118 : Cl (.N 118) f118 := Cl.seq (f := f116) (g := f117) (show (nd 118).1 = _ from rfl) (show (nd 118).2 = _ from rfl) c116 c117
def f119 (m : S) : S := f118 (f114 m)
theorem c119 : Cl (.N 119) f119 := Cl.seq (f := f114) (g := f118) (show (nd 119).1 = _ from rfl) (show (nd 119).2 = _ from rfl) c114 c118
def f120 (m : S) : S := f119 (f98 m)
theorem c120 : Cl (.N 120) f120 := Cl.seq (f := f98) (g := f119) (show (nd 120).1 = _ from rfl) (show (nd 120).2 = _ from rfl) c98 c119
def f121 (m : S) : S := f76 (f73 m)
theorem c121 : Cl (.N 121) f121 := Cl.seq (f := f73) (g := f76) (show (nd 121).1 = _ from rfl) (show (nd 121).2 = _ from rfl) c73 c76
def f122 (m : S) : S := f121 (f62 m)
theorem c122 : Cl (.N 122) f122 := Cl.seq (f := f62) (g := f121) (show (nd 122).1 = _ from rfl) (show (nd 122).2 = _ from rfl) c62 c121
def f123 (m : S) : S := f121 (f46 m)
theorem c123 : Cl (.N 123) f123 := Cl.seq (f := f46) (g := f121) (show (nd 123).1 = _ from rfl) (show (nd 123).2 = _ from rfl) c46 c121
def f124 (m : S) : S := f71 (f123 m)
theorem c124 : Cl (.N 124) f124 := Cl.seq (f := f123) (g := f71) (show (nd 124).1 = _ from rfl) (show (nd 124).2 = _ from rfl) c123 c71
def f125 (m : S) : S := f124 (f56 m)
theorem c125 : Cl (.N 125) f125 := Cl.seq (f := f56) (g := f124) (show (nd 125).1 = _ from rfl) (show (nd 125).2 = _ from rfl) c56 c124
def f126 (m : S) : S := f106 (f71 m)
theorem c126 : Cl (.N 126) f126 := Cl.seq (f := f71) (g := f106) (show (nd 126).1 = _ from rfl) (show (nd 126).2 = _ from rfl) c71 c106
def f127 (m : S) : S := f73 (f73 m)
theorem c127 : Cl (.N 127) f127 := Cl.seq (f := f73) (g := f73) (show (nd 127).1 = _ from rfl) (show (nd 127).2 = _ from rfl) c73 c73
def f128 (m : S) : S := f121 (f127 m)
theorem c128 : Cl (.N 128) f128 := Cl.seq (f := f127) (g := f121) (show (nd 128).1 = _ from rfl) (show (nd 128).2 = _ from rfl) c127 c121
def f129 (m : S) : S := f128 (f110 m)
theorem c129 : Cl (.N 129) f129 := Cl.seq (f := f110) (g := f128) (show (nd 129).1 = _ from rfl) (show (nd 129).2 = _ from rfl) c110 c128
def f130 (m : S) : S := f93 (f56 m)
theorem c130 : Cl (.N 130) f130 := Cl.seq (f := f56) (g := f93) (show (nd 130).1 = _ from rfl) (show (nd 130).2 = _ from rfl) c56 c93
def f131 (m : S) : S := f130 (f93 m)
theorem c131 : Cl (.N 131) f131 := Cl.seq (f := f93) (g := f130) (show (nd 131).1 = _ from rfl) (show (nd 131).2 = _ from rfl) c93 c130
def f132 (m : S) : S := f95 (f131 m)
theorem c132 : Cl (.N 132) f132 := Cl.seq (f := f131) (g := f95) (show (nd 132).1 = _ from rfl) (show (nd 132).2 = _ from rfl) c131 c95
def f133 (m : S) : S := f132 (f129 m)
theorem c133 : Cl (.N 133) f133 := Cl.seq (f := f129) (g := f132) (show (nd 133).1 = _ from rfl) (show (nd 133).2 = _ from rfl) c129 c132
def f134 (m : S) : S := f133 (f126 m)
theorem c134 : Cl (.N 134) f134 := Cl.seq (f := f126) (g := f133) (show (nd 134).1 = _ from rfl) (show (nd 134).2 = _ from rfl) c126 c133
def f135 (m : S) : S := f134 (f125 m)
theorem c135 : Cl (.N 135) f135 := Cl.seq (f := f125) (g := f134) (show (nd 135).1 = _ from rfl) (show (nd 135).2 = _ from rfl) c125 c134
def f136 (m : S) : S := f132 (f110 m)
theorem c136 : Cl (.N 136) f136 := Cl.seq (f := f110) (g := f132) (show (nd 136).1 = _ from rfl) (show (nd 136).2 = _ from rfl) c110 c132
def f137 (m : S) : S := f136 (f136 m)
theorem c137 : Cl (.N 137) f137 := Cl.seq (f := f136) (g := f136) (show (nd 137).1 = _ from rfl) (show (nd 137).2 = _ from rfl) c136 c136
def f138 (m : S) : S := f137 (f110 m)
theorem c138 : Cl (.N 138) f138 := Cl.seq (f := f110) (g := f137) (show (nd 138).1 = _ from rfl) (show (nd 138).2 = _ from rfl) c110 c137
def f139 (m : S) : S := f138 (f135 m)
theorem c139 : Cl (.N 139) f139 := Cl.seq (f := f135) (g := f138) (show (nd 139).1 = _ from rfl) (show (nd 139).2 = _ from rfl) c135 c138
def f140 (m : S) : S := f139 (f122 m)
theorem c140 : Cl (.N 140) f140 := Cl.seq (f := f122) (g := f139) (show (nd 140).1 = _ from rfl) (show (nd 140).2 = _ from rfl) c122 c139
def f141 (m : S) : S := f103 (f99 m)
theorem c141 : Cl (.N 141) f141 := Cl.seq (f := f99) (g := f103) (show (nd 141).1 = _ from rfl) (show (nd 141).2 = _ from rfl) c99 c103
def f142 (m : S) : S := f141 (f62 m)
theorem c142 : Cl (.N 142) f142 := Cl.seq (f := f62) (g := f141) (show (nd 142).1 = _ from rfl) (show (nd 142).2 = _ from rfl) c62 c141
def f143 (m : S) : S := f142 (f99 m)
theorem c143 : Cl (.N 143) f143 := Cl.seq (f := f99) (g := f142) (show (nd 143).1 = _ from rfl) (show (nd 143).2 = _ from rfl) c99 c142
def f144 (m : S) : S := f87 (f62 m)
theorem c144 : Cl (.N 144) f144 := Cl.seq (f := f62) (g := f87) (show (nd 144).1 = _ from rfl) (show (nd 144).2 = _ from rfl) c62 c87
def f146 (m : S) : S := f145 (f131 m)
theorem t146 : Cs (.N 146) f146 := Cl.tail (f := f131) (g := f145) (show (nd 146).1 = _ from rfl) (show (nd 146).2 = _ from rfl) c131 t145
def f147 (m : S) : S := f146 (f131 m)
theorem t147 : Cs (.N 147) f147 := Cl.tail (f := f131) (g := f146) (show (nd 147).1 = _ from rfl) (show (nd 147).2 = _ from rfl) c131 t146
def f148 (m : S) : S := f147 (f102 m)
theorem t148 : Cs (.N 148) f148 := Cl.tail (f := f102) (g := f147) (show (nd 148).1 = _ from rfl) (show (nd 148).2 = _ from rfl) c102 t147
def f149 (m : S) : S := f148 (f144 m)
theorem t149 : Cs (.N 149) f149 := Cl.tail (f := f144) (g := f148) (show (nd 149).1 = _ from rfl) (show (nd 149).2 = _ from rfl) c144 t148
def f164 (m : S) : S := f163 (f149 m)
theorem t164 : Cs (.N 164) f164 := fun m h1 h2 =>
  cdr_n (show (nd 164).1 = _ from rfl) (show (nd 164).2 = _ from rfl) (t149 m h1 h2) (n163 _)
def f165 (m : S) : S := f164 (f143 m)
theorem t165 : Cs (.N 165) f165 := Cl.tail (f := f143) (g := f164) (show (nd 165).1 = _ from rfl) (show (nd 165).2 = _ from rfl) c143 t164
def f166 (m : S) : S := f165 (f140 m)
theorem t166 : Cs (.N 166) f166 := Cl.tail (f := f140) (g := f165) (show (nd 166).1 = _ from rfl) (show (nd 166).2 = _ from rfl) c140 t165
def f167 (m : S) : S := f166 (f120 m)
theorem t167 : Cs (.N 167) f167 := Cl.tail (f := f120) (g := f166) (show (nd 167).1 = _ from rfl) (show (nd 167).2 = _ from rfl) c120 t166
def f168 (m : S) : S := f167 (f86 m)
theorem t168 : Cs (.N 168) f168 := Cl.tail (f := f86) (g := f167) (show (nd 168).1 = _ from rfl) (show (nd 168).2 = _ from rfl) c86 t167
def f169 (m : S) : S := f168 (f58 m)
theorem t169 : Cs (.N 169) f169 := Cl.tail (f := f58) (g := f168) (show (nd 169).1 = _ from rfl) (show (nd 169).2 = _ from rfl) c58 t168

end K230
end T6

section T7
namespace K230

theorem fst_le (z : ℕ) : (unP z).1 ≤ z := by
  have := P_unP z
  have h : ∀ n, n ≤ tri n := fun n => by cases n <;> simp [tri]
  have := h ((unP z).1 + (unP z).2)
  unfold P at *; omega
theorem snd_le (z : ℕ) : (unP z).2 ≤ z := by
  have := P_unP z
  unfold P at *; omega

noncomputable def ev (n : ℕ) (e : ℕ → ZFSet.{0}) : Prop :=
  if h : n = 0 then True else
  if n % 4 = 0 then ev (unP (n / 4)).1 e → ev (unP (n / 4)).2 e
  else if n % 4 = 1 then e (unP (n / 4)).1 ∈ e (unP (n / 4)).2
  else if n % 4 = 2 then ∀ x, ev (unP (n / 4)).2 (Function.update e (unP (n / 4)).1 x)
  else e (unP (n / 4)).1 = e (unP (n / 4)).2
termination_by n
decreasing_by
  · have := fst_le (n / 4); omega
  · have := snd_le (n / 4); omega
  · have := snd_le (n / 4); omega

theorem ev0 (e) : ev 0 e := by rw [ev]; simp
theorem ev_im (a b : ℕ) (e) : ev (4 * P a b) e ↔ (ev a e → ev b e) := by
  by_cases h : P a b = 0
  · have h1 := unP_P' a b
    rw [h] at h1
    have h2 : a = 0 := by simpa [unP] using (congrArg Prod.fst h1).symm
    have h3 : b = 0 := by simpa [unP] using (congrArg Prod.snd h1).symm
    subst h2; subst h3
    simp [h, ev0]
  · rw [ev, dif_neg (by omega), if_pos (by omega), Nat.mul_div_cancel_left _ (by norm_num), unP_P']
theorem ev_el (a b : ℕ) (e) : ev (4 * P a b + 1) e ↔ e a ∈ e b := by
  rw [ev, dif_neg (by omega), if_neg (by omega), if_pos (by omega),
    show (4 * P a b + 1) / 4 = P a b by omega, unP_P']
theorem ev_al (a b : ℕ) (e) : ev (4 * P a b + 2) e ↔ ∀ x, ev b (Function.update e a x) := by
  rw [ev, dif_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
    show (4 * P a b + 2) / 4 = P a b by omega, unP_P']
theorem ev_eq (a b : ℕ) (e) : ev (4 * P a b + 3) e ↔ e a = e b := by
  rw [ev, dif_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    show (4 * P a b + 3) / 4 = P a b by omega, unP_P']
theorem ev1 (e) : ev 1 e ↔ False := by
  have := ev_el 0 0 e
  rw [show 4 * P 0 0 + 1 = 1 from rfl] at this
  rw [this]; simp [ZFSet.mem_irrefl]

theorem fresh : ∀ (n : ℕ) (e e' : ℕ → ZFSet.{0}), (∀ i, i < n → e i = e' i) → (ev n e ↔ ev n e') := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro e e' h
  by_cases h0 : n = 0
  · subst h0; simp [ev0]
  have h1 := fst_le (n / 4)
  have h2 := snd_le (n / 4)
  rw [ev, dif_neg h0]
  conv_rhs => rw [ev, dif_neg h0]
  have a1 := ih (unP (n / 4)).1 (by omega) e e' (fun i hi => h i (by omega))
  have a2 := ih (unP (n / 4)).2 (by omega) e e' (fun i hi => h i (by omega))
  have a3 := h (unP (n / 4)).1 (by omega)
  have a4 := h (unP (n / 4)).2 (by omega)
  rw [a1, a2, a3, a4]
  have a5 : ∀ x, ev (unP (n / 4)).2 (Function.update e (unP (n / 4)).1 x) ↔
      ev (unP (n / 4)).2 (Function.update e' (unP (n / 4)).1 x) := fun x =>
    ih _ (by omega) _ _ (fun i hi => by
      by_cases hh : i = (unP (n / 4)).1
      · subst hh; simp
      · simp [Function.update_of_ne hh, h i (by omega)])
  simp only [a5]

def Good (n : ℕ) : Prop := ∀ e, ev n e
theorem good0 : Good 0 := ev0
theorem ngood1 : ¬ Good 1 := fun h => (ev1 (fun _ => ∅)).1 (h _)
theorem good_mp {a b : ℕ} (h : Good (4 * P a b)) (k : Good a) : Good b := fun e => (ev_im a b e).1 (h e) (k e)
theorem good_gen (a : ℕ) {b : ℕ} (k : Good b) : Good (4 * P a b + 2) := fun e => (ev_al a b e).2 fun _ => k _

theorem r8 (a b c u : ℕ) : Good (4*P (4*P (4*P c u) a) (4*P (4*P a c) (4*P b c))) := by
  intro e; simp only [ev_im]; tauto
theorem r7 (a b c : ℕ) : Good (4*P (4*P c a+3) (4*P (4*P c b+3) (4*P a b+3))) := by
  intro e; simp only [ev_im, ev_eq]; intro h1 h2; rw [← h1, ← h2]
theorem r6 (a c : ℕ) : Good (4*P (4*P (4*P a (4*P (4*P a c+2) 1)+2) 1) c) := by
  intro e; simp only [ev_im, ev_al, ev1]
  intro h
  by_contra hc
  exact h fun x hx => hc (by simpa using hx (e a))
theorem r5 (a b c : ℕ) : Good (4*P (4*P c a+3) (4*P (4*P c b+1) (4*P a b+1))) := by
  intro e; simp only [ev_im, ev_eq, ev_el]; intro h1 h2; rwa [← h1]
theorem r4 (a b c : ℕ) : Good (4*P (4*P a (4*P b c+2)+2) (4*P b (4*P a c+2)+2)) := by
  intro e; simp only [ev_im, ev_al]
  intro h x y
  by_cases hh : a = b
  · subst hh; simpa using h x y
  · rw [Function.update_comm (Ne.symm hh)]; exact h y x
theorem r3 (a b c : ℕ) : Good (4*P (4*P a b+3) (4*P (4*P c a+1) (4*P c b+1))) := by
  intro e; simp only [ev_im, ev_eq, ev_el]; intro h1 h2; rwa [← h1]
theorem r2 (a b c : ℕ) : Good (4*P (4*P a (4*P b c)+2) (4*P (4*P a b+2) (4*P a c+2))) := by
  intro e; simp only [ev_im, ev_al]; intro h1 h2 x; exact h1 x (h2 x)
theorem r1 (a b : ℕ) : Good (4*P (4*P a (4*P (4*P a b+3) 1)+2) 1) := by
  intro e; simp only [ev_im, ev_al, ev_eq, ev1]
  intro h
  by_cases hh : a = b
  · subst hh; exact h ∅ rfl
  · exact h (e b) (by simp [Function.update_of_ne (Ne.symm hh)])

/-! the collection bundle -/
theorem coll (F : ZFSet.{0} → ZFSet.{0} → Prop) (a0 b0 : ZFSet.{0}) : ∃ C : ZFSet.{0},
    (F a0 b0 → b0 ∈ C) ∧ ∀ y, y ∈ C → ∃ x', F x' y ∧ ∀ x, x ⊆ y → ∀ y', F x y' → ∃ y'', F x y'' ∧ y'' ∈ C := by
  classical
  let f : ZFSet.{0} → ZFSet.{0} := fun x => if h : ∃ y, F x y then h.choose else ∅
  have hf : ∀ x y, F x y → F x (f x) := fun x y h => by
    have h' : ∃ y, F x y := ⟨y, h⟩
    simp only [f, dif_pos h']; exact h'.choose_spec
  let _ : ZFSet.Definable₁ f := Classical.allZFSetDefinable _
  let c : ℕ → ZFSet.{0} := fun n => Nat.rec {b0} (fun _ z => ZFSet.image f (ZFSet.powerset (ZFSet.sUnion z))) n
  have hc : ∀ n, c (n + 1) = ZFSet.image f (ZFSet.powerset (ZFSet.sUnion (c n))) := fun _ => rfl
  refine ⟨ZFSet.sep (fun y => ∃ x, F x y) (ZFSet.sUnion (ZFSet.range c)), ?_, ?_⟩
  · intro h
    rw [ZFSet.mem_sep, ZFSet.mem_sUnion]
    exact ⟨⟨c 0, ZFSet.mem_range.2 ⟨0, rfl⟩, by simp [c]⟩, a0, h⟩
  · intro y hy
    rw [ZFSet.mem_sep, ZFSet.mem_sUnion] at hy
    obtain ⟨⟨z, hz, hyz⟩, x', hx'⟩ := hy
    obtain ⟨n, rfl⟩ := ZFSet.mem_range.1 hz
    refine ⟨x', hx', fun x hx y' hy' => ⟨f x, hf x y' hy', ?_⟩⟩
    rw [ZFSet.mem_sep, ZFSet.mem_sUnion]
    refine ⟨⟨c (n + 1), ZFSet.mem_range.2 ⟨n + 1, rfl⟩, ?_⟩, x, hf x y' hy'⟩
    rw [hc, ZFSet.mem_image]
    exact ⟨x, ZFSet.mem_powerset.2 fun w hw => ZFSet.mem_sUnion.2 ⟨y, hyz, hx hw⟩, rfl⟩

theorem ev_n (a : ℕ) (e) : ev (4 * P a 1) e ↔ ¬ ev a e := by rw [ev_im, ev1]
def wa (a b : ℕ) : ℕ := 4 * P (4 * P a (4 * P b 1)) 1
def wex (a b : ℕ) : ℕ := 4 * P (4 * P a (4 * P b 1) + 2) 1
theorem ev_and (a b : ℕ) (e) : ev (wa a b) e ↔ (ev a e ∧ ev b e) := by
  rw [wa, ev_n, ev_im, ev_n]; tauto
theorem ev_ex (a b : ℕ) (e) : ev (wex a b) e ↔ ∃ x, ev b (Function.update e a x) := by
  rw [wex, ev_n, ev_al]; simp only [ev_n, not_forall, not_not]

theorem kpart (a b c : ℕ) (ha : c ≠ a) (hb : c ≠ b) :
    Good (wex c (wa (4*P c (4*P b c+1))
      (4*P b (4*P (4*P b c+1)
        (wex a (wa c (4*P a (4*P (4*P c (4*P (4*P c a+1) (4*P c b+1))+2)
          (4*P b (4*P c (wex b (wa c (4*P b c+1))))+2))+2))))+2))) := by
  intro e
  have fr : ∀ (e' : ℕ → ZFSet.{0}) (z : ZFSet.{0}), ev c (Function.update e' c z) ↔ ev c e' :=
    fun e' z => fresh c _ _ fun i hi => Function.update_of_ne (by omega) _ _
  simp only [ev_ex, ev_and, ev_im, ev_al, ev_el]
  classical
  by_cases hab : a = b
  · subst hab
    refine ⟨if ev c e then {e a} else ∅, ?_⟩
    simp only [Function.update_comm ha, Function.update_idem, fr, Function.update_self,
      Function.update_of_ne ha, Function.update_of_ne (Ne.symm ha)]
    by_cases h : ev c e
    · simp only [h, if_true, ZFSet.mem_singleton, true_implies, true_and]
      rintro y rfl
      exact ⟨e a, by simpa using h, fun x _ y _ => ⟨e a, by simpa using h, rfl⟩⟩
    · simp [h, ZFSet.notMem_empty]
  · obtain ⟨C, h1, h2⟩ := coll (fun x y => ev c (Function.update (Function.update e a x) b y)) (e a) (e b)
    have hba : b ≠ a := Ne.symm hab
    have cm : ∀ (e' : ℕ → ZFSet.{0}) x y, Function.update (Function.update e' b y) a x =
        Function.update (Function.update e' a x) b y := fun e' x y => Function.update_comm hba _ _ _
    refine ⟨C, ?_⟩
    simp only [Function.update_comm ha, Function.update_comm hb, Function.update_idem, fr,
      Function.update_self, Function.update_of_ne ha, Function.update_of_ne (Ne.symm ha),
      Function.update_of_ne hb, Function.update_of_ne (Ne.symm hb), cm,
      Function.update_of_ne hab, Function.update_of_ne hba]
    refine ⟨fun h => h1 (by simpa using h), fun y hy => ?_⟩
    obtain ⟨x', h3, h4⟩ := h2 y hy
    exact ⟨x', h3, fun x hx y' hy' => h4 x (fun w hw => hx w hw) y' hy'⟩

theorem vac (a b c : ℕ) (ha : c ≠ a) (hb : c ≠ b) :
    Good (wa (4*P (4*P a b+1) (4*P c (4*P a b+1)+2)) (4*P (4*P a b+3) (4*P c (4*P a b+3)+2))) := by
  intro e
  simp only [ev_and, ev_im, ev_al, ev_el, ev_eq, Function.update_of_ne (Ne.symm ha),
    Function.update_of_ne (Ne.symm hb)]
  exact ⟨fun h _ => h, fun h _ => h⟩
theorem good_and {a b : ℕ} (h : Good a) (k : Good b) : Good (wa a b) := fun e => (ev_and a b e).2 ⟨h e, k e⟩

end K230
end T7

section TB
namespace K230
open Relation

/-! the bootstrap, on tapes packed into numbers -/
def bw (q R : ℕ) : ℕ :=
  Nat.mod (Nat.shiftRight hx (Nat.mul (nat_lit 10) (Nat.add (Nat.mul (nat_lit 2) q)
    (Nat.mod R (nat_lit 2))))) (nat_lit 1024)
def bone (q L R : ℕ) : Option (ℕ × ℕ × ℕ) :=
  Bool.rec none
    ((fun w => Bool.rec
      (some (Nat.div w (nat_lit 4), Nat.div L (nat_lit 2),
        Nat.add (Nat.mul (nat_lit 2) (Nat.add (Nat.mul (nat_lit 2) (Nat.div R (nat_lit 2)))
          (Nat.mod (Nat.div w (nat_lit 2)) (nat_lit 2)))) (Nat.mod L (nat_lit 2))))
      (some (Nat.div w (nat_lit 4),
        Nat.add (Nat.mul (nat_lit 2) L) (Nat.mod (Nat.div w (nat_lit 2)) (nat_lit 2)),
        Nat.div R (nat_lit 2)))
      (Nat.beq (Nat.mod w (nat_lit 2)) (nat_lit 1))) (bw q R))
    (Nat.ble (Nat.succ q) (nat_lit 230))
def brun (n : ℕ) : ℕ → ℕ → ℕ → Option (ℕ × ℕ × ℕ) :=
  Nat.rec bone (fun _ ih q L R =>
    Option.rec none (fun c => Prod.rec (fun q c => Prod.rec (fun L R => ih q L R) c) c) (ih q L R)) n

def nt (L R : ℕ) : ℤ → Fin 2
  | .ofNat n => bf (R.testBit n)
  | .negSucc n => bf (L.testBit n)
def Nc (q L R : ℕ) : Cn := (Fin.ofNat 231 q, nt L R)
def ofL : List Bool → ℕ
  | [] => 0
  | b :: l => 2 * ofL l + b.toNat

theorem ofL_tb : ∀ (l : List Bool) (n : ℕ), (ofL l).testBit n = l.getD n false
  | [], n => by simp [ofL]
  | b :: l, 0 => by cases b <;> simp [ofL, Nat.testBit_zero] <;> omega
  | b :: l, n + 1 => by
    rw [Nat.testBit_succ, show ofL (b :: l) / 2 = ofL l by cases b <;> simp [ofL] <;> omega, ofL_tb l n]
    simp

theorem ofL_surj (n : ℕ) : ∃ l, ofL l = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | h
    · exact ⟨[], rfl⟩
    · obtain ⟨l, hl⟩ := ih (n / 2) (by omega)
      refine ⟨Nat.beq (n % 2) 1 :: l, ?_⟩
      rcases Nat.mod_two_eq_zero_or_one n with e | e
      · rw [e]; show 2 * ofL l + 0 = n; omega
      · rw [e]; show 2 * ofL l + 1 = n; omega

theorem Nc_ofL (q l r) : Nc q (ofL l) (ofL r) = C q l r := by
  unfold Nc C; congr 1; funext i
  rcases i with n | n <;> simp only [nt, tp, ofL_tb]

theorem bone_sound {q L R q' L' R'} (h : bone q L R = some (q', L', R')) :
    Rs (Nc q L R) (Nc q' L' R') := by
  obtain ⟨l, rfl⟩ := ofL_surj L
  obtain ⟨r, hr⟩ := ofL_surj (R / 2)
  obtain ⟨b, hb⟩ : ∃ b : Bool, R % 2 = b.toNat := by
    rcases Nat.mod_two_eq_zero_or_one R with e | e
    · exact ⟨false, e⟩
    · exact ⟨true, e⟩
  have hR : R = ofL (b :: r) := by simp only [ofL, hr, ← hb]; omega
  have hw : bw q R = wd q b := by
    show (hx >>> (10 * (2 * q + R % 2))) % 1024 = _
    rw [hb]; cases b <;> rfl
  have hw2 : wd q b / 2 % 2 = (wr q b).toNat := by
    unfold wr; rcases Nat.mod_two_eq_zero_or_one (wd q b / 2) with e | e <;> rw [e] <;> rfl
  unfold bone at h
  rw [hw] at h
  cases hq : Nat.ble (Nat.succ q) 230 with
  | false => rw [hq] at h; simp at h
  | true =>
    have hq' : q < 230 := Nat.le_of_ble_eq_true hq
    rw [hq] at h
    cases hm : Nat.beq (Nat.mod (wd q b) 2) 1 with
    | true =>
      simp only [hm, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      have h1 := step_R hq' (b := b) hm l r
      rw [← Nc_ofL, ← Nc_ofL, ← hR] at h1
      simp only [ofL, hr, ← hw2] at h1
      exact h1
    | false =>
      simp only [hm, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      have h1 := step_L hq' (b := b) hm l r
      have h2 : ∃ x l', Z (nx q b) l (wr q b :: r) = C (nx q b) l' (x :: wr q b :: r) ∧
          ofL l / 2 = ofL l' ∧ ofL l % 2 = x.toNat := by
        cases l with
        | nil => exact ⟨false, [], rfl, rfl, rfl⟩
        | cons x l => exact ⟨x, l, rfl, by cases x <;> simp [ofL] <;> omega,
            by cases x <;> simp [ofL] <;> omega⟩
      obtain ⟨x, l', e1, e2, e3⟩ := h2
      rw [e1, ← Nc_ofL, ← Nc_ofL, ← hR, ← e2] at h1
      simp only [ofL, hr, ← hw2, ← e3] at h1
      exact h1

theorem brun_sound : ∀ (n : ℕ) {q L R q' L' R'}, brun n q L R = some (q', L', R') →
    Rt (Nc q L R) (Nc q' L' R')
  | 0, _, _, _, _, _, _, h => .single (bone_sound h)
  | n + 1, q, L, R, q', L', R', h => by
    have e : brun (n + 1) q L R = Option.rec none
      (fun c => Prod.rec (fun q c => Prod.rec (fun L R => brun n q L R) c) c) (brun n q L R) := rfl
    rw [e] at h
    cases h1 : brun n q L R with
    | none => rw [h1] at h; simp at h
    | some c =>
      obtain ⟨q1, L1, R1⟩ := c
      rw [h1] at h
      exact (brun_sound n h1).trans (brun_sound n h)

def bootR : List Bool := rp 181 false ++ true :: sR ([0, 0, 0, 3, 0, 0, 3, 0, 0] ++ List.replicate 167 1)

private theorem bt0 : brun 11 (0) (0x0) (0x0) = some (94, 0x68febd, 0x25ad) := by decide +kernel
private theorem bt1 : brun 11 (94) (0x68febd) (0x25ad) = some (75, 0x0, 0x36dad7575038e00) := by decide +kernel
private theorem bt2 : brun 11 (75) (0x0) (0x36dad7575038e00) = some (75, 0x0, 0x36db16dd55fcd8e00) := by decide +kernel
private theorem bt3 : brun 11 (75) (0x0) (0x36db16dd55fcd8e00) = some (2, 0x1d9ff, 0xdb6db6b5c55f) := by decide +kernel
private theorem bt4 : brun 11 (2) (0x1d9ff) (0xdb6db6b5c55f) = some (10, 0x7a5000, 0x36db6db56aeab) := by decide +kernel
private theorem bt5 : brun 11 (10) (0x7a5000) (0x36db6db56aeab) = some (38, 0x7a5, 0x36db6db6d5abaa8019) := by decide +kernel
private theorem bt6 : brun 11 (38) (0x7a5) (0x36db6db6d5abaa8019) = some (10, 0x2a000, 0xdb6db6db555d57ff) := by decide +kernel
private theorem bt7 : brun 11 (10) (0x2a000) (0xdb6db6db555d57ff) = some (54, 0xb8ffff, 0x36db6db6db6ad5d6bf) := by decide +kernel
private theorem bt8 : brun 11 (54) (0xb8ffff) (0x36db6db6db6ad5d6bf) = some (97, 0xc60, 0x36db6db6db6dabb5d57ffff) := by decide +kernel
private theorem bt9 : brun 11 (97) (0xc60) (0x36db6db6db6dabb5d57ffff) = some (35, 0xd7fff, 0x36db6db6db6db6babaa800) := by decide +kernel
private theorem bt10 : brun 11 (35) (0xd7fff) (0x36db6db6db6db6babaa800) = some (2, 0x3af, 0xdb6db6db6db6dabadd57fffff) := by decide +kernel
private theorem bt11 : brun 11 (2) (0x3af) (0xdb6db6db6db6dabadd57fffff) = some (75, 0x0, 0xdb6db6db6db6dababaa800005abc) := by decide +kernel
private theorem bt12 : brun 11 (75) (0x0) (0xdb6db6db6db6dababaa800005abc) = some (35, 0x53ffffff, 0xdb6db6db6db6dababaa8) := by decide +kernel
private theorem bt13 : brun 11 (35) (0x53ffffff) (0xdb6db6db6db6dababaa8) = some (2, 0x5, 0xdb6db6db6db6db6d55d4bfffffff2) := by decide +kernel
private theorem bt14 : brun 11 (2) (0x5) (0xdb6db6db6db6db6d55d4bfffffff2) = some (2, 0x0, 0xdb6db6db6db6db6db75abaebfffffffba) := by decide +kernel
private theorem bt15 : brun 11 (2) (0x0) (0xdb6db6db6db6db6db75abaebfffffffba) = some (1, 0x17, 0x36db6db6db6db6db6db57abaea00000000) := by decide +kernel
private theorem bt16 : brun 11 (1) (0x17) (0x36db6db6db6db6db6db57abaea00000000) = some (33, 0x634f, 0xdb6db6db6db6db6db6dabdaeb5ffffff) := by decide +kernel
private theorem bt17 : brun 11 (33) (0x634f) (0xdb6db6db6db6db6db6dabdaeb5ffffff) = some (34, 0x0, 0x36db6db6db6db6db6db6daf1755ffffffff9180) := by decide +kernel
private theorem bt18 : brun 11 (34) (0x0) (0x36db6db6db6db6db6db6daf1755ffffffff9180) = some (2, 0x667fffff, 0xdb6db6db6db6db6db6db6af5745fff) := by decide +kernel
private theorem bt19 : brun 11 (2) (0x667fffff) (0xdb6db6db6db6db6db6db6af5745fff) = some (2, 0x1c4fffffffff5, 0x36db6db6db6db6db6db6db578ba) := by decide +kernel
private theorem bt20 : brun 11 (2) (0x1c4fffffffff5) (0x36db6db6db6db6db6db6db578ba) = some (1, 0x1c6e0000000, 0x36db6db6db6db6db6db6db6daf57550) := by decide +kernel
private theorem bt21 : brun 11 (1) (0x1c6e0000000) (0x36db6db6db6db6db6db6db6daf57550) = some (35, 0x1dbfffff, 0x36db6db6db6db6db6db6db6d5eaeaa0000) := by decide +kernel
private theorem bt22 : brun 11 (35) (0x1dbfffff) (0x36db6db6db6db6db6db6db6d5eaeaa0000) = some (1, 0x1f0800000, 0x36db6db6db6db6db6db6db6dabd5eaa000) := by decide +kernel
private theorem bt23 : brun 11 (1) (0x1f0800000) (0x36db6db6db6db6db6db6db6dabd5eaa000) = some (48, 0x1f11ffffffff, 0x36db6db6db6db6db6db6db6dabd5eab) := by decide +kernel
private theorem bt24 : brun 11 (48) (0x1f11ffffffff) (0x36db6db6db6db6db6db6db6dabd5eab) = some (54, 0x7c43ffffffff, 0xdb6db6db6db6db6db6db6db6db5eadab) := by decide +kernel
private theorem bt25 : brun 11 (54) (0x7c43ffffffff) (0xdb6db6db6db6db6db6db6db6db5eadab) = some (1, 0x7c50000000, 0xdb6db6db6db6db6db6db6db6db6ebd575400) := by decide +kernel
private theorem bt26 : brun 11 (1) (0x7c50000000) (0xdb6db6db6db6db6db6db6db6db6ebd575400) = some (1, 0x7c6, 0xdb6db6db6db6db6db6db6db6db6dbd7aaf54000000000) := by decide +kernel
private theorem bt27 : brun 11 (1) (0x7c6) (0xdb6db6db6db6db6db6db6db6db6dbd7aaf54000000000) = some (48, 0x7c73ffffff, 0xdb6db6db6db6db6db6db6db6db6db6bd5bd5fff) := by decide +kernel
private theorem bt28 : brun 11 (48) (0x7c73ffffff) (0xdb6db6db6db6db6db6db6db6db6db6bd5bd5fff) = some (35, 0x7c6fffffff, 0xdb6db6db6db6db6db6db6db6db6db6d5eaf7aa000) := by decide +kernel
private theorem bt29 : brun 11 (35) (0x7c6fffffff) (0xdb6db6db6db6db6db6db6db6db6db6d5eaf7aa000) = some (35, 0x7ccbf, 0xdb6db6db6db6db6db6db6db6db6db6d5eaf75400000000) := by decide +kernel
private theorem bt30 : brun 11 (35) (0x7ccbf) (0xdb6db6db6db6db6db6db6db6db6db6d5eaf75400000000) = some (10, 0x1f320000, 0x36db6db6db6db6db6db6db6db6db6db6daf6bdabffffff) := by decide +kernel
private theorem bt31 : brun 11 (10) (0x1f320000) (0x36db6db6db6db6db6db6db6db6db6db6daf6bdabffffff) = some (2, 0x1f30ff, 0x36db6db6db6db6db6db6db6db6db6db6db75eebd2bffffffff) := by decide +kernel
private theorem bt32 : brun 11 (2) (0x1f30ff) (0x36db6db6db6db6db6db6db6db6db6db6db75eebd2bffffffff) = some (35, 0x1f31, 0x36db6db6db6db6db6db6db6db6db6db6db6debdebd540000000000) := by decide +kernel
private theorem bt33 : brun 11 (35) (0x1f31) (0x36db6db6db6db6db6db6db6db6db6db6db6debdebd540000000000) = some (3, 0x1f, 0x36db6db6db6db6db6db6db6db6db6db6db6dbaf7d7aaffffffffffd6c) := by decide +kernel
private theorem bt34 : brun 11 (3) (0x1f) (0x36db6db6db6db6db6db6db6db6db6db6db6dbaf7d7aaffffffffffd6c) = some (35, 0x7cdb7fffffff, 0xdb6db6db6db6db6db6db6db6db6db6db6db6d5efaf6a800) := by decide +kernel
private theorem bt35 : brun 11 (35) (0x7cdb7fffffff) (0xdb6db6db6db6db6db6db6db6db6db6db6db6d5efaf6a800) = some (15, 0x0, 0xdb6db6db6db6db6db6db6db6db6db6db6db6dabdf5ed500000000000133e0) := by decide +kernel
private theorem bt36 : brun 11 (15) (0x0) (0xdb6db6db6db6db6db6db6db6db6db6db6db6dabdf5ed500000000000133e0) = some (75, 0x0, 0x36db6db6db6db6db6db6db6db6db6db6db6db6db5efd7b57fffffffffff8cf8) := by decide +kernel
private theorem bt37 : brun 11 (75) (0x0) (0x36db6db6db6db6db6db6db6db6db6db6db6db6db5efd7b57fffffffffff8cf8) = some (54, 0x7ccc7ffffffffffd57afef5db6db6db6db, 0xdb6db6db6db6db6db6db6db6db6db6) := by decide +kernel
private theorem bt38 : brun 11 (54) (0x7ccc7ffffffffffd57afef5db6db6db6db) (0xdb6db6db6db6db6db6db6db6db6db6) = some (0, 0x7cd87ffffffffffeabd7fbd6db6db6db6db6db6db6db6db6db6db6db6db6db6d, 0x0) := by decide +kernel
private theorem bt39 : brun 11 (0) (0x7cd87ffffffffffeabd7fbd6db6db6db6db6db6db6db6db6db6db6db6db6db6d) (0x0) = some (35, 0x7cdaffff, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6af7faf6a80000000) := by decide +kernel
private theorem bt40 : brun 11 (35) (0x7cdaffff) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6af7faf6a80000000) = some (54, 0x7cc8ffffff, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6d5effaf55ffffff) := by decide +kernel
private theorem bt41 : brun 11 (54) (0x7cc8ffffff) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6d5effaf55ffffff) = some (3, 0x7cd3ffffffffffffaaf5ff7, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6da5) := by decide +kernel
private theorem bt42 : brun 11 (3) (0x7cd3ffffffffffffaaf5ff7) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6da5) = some (1, 0x7cdc0000000, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db57bff5eaa00000) := by decide +kernel
private theorem bt43 : brun 11 (1) (0x7cdc0000000) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db57bff5eaa00000) = some (35, 0x1f3c7ffffffffff, 0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6d5effaf5500) := by decide +kernel
private theorem bt44 : brun 11 (35) (0x1f3c7ffffffffff) (0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6d5effaf5500) = some (2, 0x7cf5, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d5effaf757ffffffffffff) := by decide +kernel
private theorem bt45 : brun 11 (2) (0x7cf5) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d5effaf757ffffffffffff) = some (2, 0x1f3bfffff, 0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d5effaf7d5ffffffff) := by decide +kernel
private theorem bt46 : brun 11 (2) (0x1f3bfffff) (0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d5effaf7d5ffffffff) = some (0, 0x7cf27ffffffffffff57f7aff7ab6db6db6db6db6d, 0xdb6db6db6db6db6db6db6db6db6db6db6) := by decide +kernel
private theorem bt47 : brun 11 (0) (0x7cf27ffffffffffff57f7aff7ab6db6db6db6db6d) (0xdb6db6db6db6db6db6db6db6db6db6db6) = some (0, 0x1f3d9ffffffffffffd5ff7aff7ab6db6d, 0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6) := by decide +kernel
private theorem bt48 : brun 11 (0) (0x1f3d9ffffffffffffd5ff7aff7ab6db6d) (0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6) = some (40, 0x7cf07ffffffffffffabff7afef56db6db6db6db6db6db6db6db6d, 0xdb6db6db6db6db6db6db6db6d) := by decide +kernel
private theorem bt49 : brun 11 (40) (0x7cf07ffffffffffffabff7afef56db6db6db6db6db6db6db6db6d) (0xdb6db6db6db6db6db6db6db6d) = some (0, 0x7cf47ffffffffffffabffdebfbd5b6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d, 0x0) := by decide +kernel
private theorem bt50 : brun 11 (0) (0x7cf47ffffffffffffabffdebfbd5b6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d) (0x0) = some (40, 0x7ce3fffffffffffffd5fff7, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db57bf5) := by decide +kernel
private theorem bt51 : brun 11 (40) (0x7ce3fffffffffffffd5fff7) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db57bf5) = some (54, 0x1f3c9fffffffffffff57fff7afdeadb6db6db6db6db6db6db6db6db6db6db6db6db, 0x36db6db6db6db6db6) := by decide +kernel
private theorem bt52 : brun 11 (54) (0x1f3c9fffffffffffff57fff7afdeadb6db6db6db6db6db6db6db6db6db6db6db6db) (0x36db6db6db6db6db6) = some (0, 0x1f3d9fffffffffffff57fffdebf7ab6db6db6db6db6db6db6db6d, 0x36db6db6db6db6db6db6db6db6db6db6) := by decide +kernel
private theorem bt53 : brun 11 (0) (0x1f3d9fffffffffffff57fffdebf7ab6db6db6db6db6db6db6db6d) (0x36db6db6db6db6db6db6db6db6db6db6) = some (54, 0x7cf07ffffffffffffeaffffdebef56db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db, 0xdb6db6) := by decide +kernel
private theorem bt54 : brun 11 (54) (0x7cf07ffffffffffffeaffffdebef56db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db) (0xdb6db6) = some (0, 0x7cf47ffffffffffffeafffff7afbd5, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6) := by decide +kernel
private theorem bt55 : brun 11 (0) (0x7cf47ffffffffffffeafffff7afbd5) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6) = some (2, 0x1f3bf, 0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d5efaf7ffffd5fffffffffffff) := by decide +kernel
private theorem bt56 : brun 11 (2) (0x1f3bf) (0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d5efaf7ffffd5fffffffffffff) = some (2, 0x7cf2fffffffffff, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6af7af7ffffcafff) := by decide +kernel
private theorem bt57 : brun 11 (2) (0x7cf2fffffffffff) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6af7af7ffffcafff) = some (1, 0x7cf60000000000000, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dabdebdfffffea8) := by decide +kernel
private theorem bt58 : brun 11 (1) (0x7cf60000000000000) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dabdebdfffffea8) = some (1, 0x7cf00000, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db57baf7fffffd50000000000) := by decide +kernel
private theorem bt59 : brun 11 (1) (0x7cf00000) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db57baf7fffffd50000000000) = some (40, 0x1f3c9fffffffffffffeaffffffef5deadb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d, 0x36db6db6db6db6db6d) := by decide +kernel
private theorem bt60 : brun 11 (40) (0x1f3c9fffffffffffffeaffffffef5deadb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d) (0x36db6db6db6db6db6d) = some (64, 0x1f3d9ffff, 0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6af75effffffe57fffffffff) := by decide +kernel
private theorem bt61 : brun 11 (64) (0x1f3d9ffff) (0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6af75effffffe57fffffffff) = some (112, 0x7, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db57b5efffffff2bffffffffffffff0f3) := by decide +kernel
private theorem bt62 : brun 11 (112) (0x7) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db57b5efffffff2bffffffffffffff0f3) = some (10, 0x7cf40000, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d5ed7bfffffffabffffffffff) := by decide +kernel
private theorem bt63 : brun 11 (10) (0x7cf40000) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d5ed7bfffffffabffffffffff) = some (0, 0x1f3d9ffffffffffffff57fffffffdeb7ab6db6db6db6db6db6db6db6db6db6db6db6db6db6db6, 0x36db6db6db6db6db6db6db6d) := by decide +kernel
private theorem bt64 : brun 11 (0) (0x1f3d9ffffffffffffff57fffffffdeb7ab6db6db6db6db6db6db6db6db6db6db6db6db6db6db6) (0x36db6db6db6db6db6db6db6d) = some (0, 0x1f3c1ffffffffffffffabffffffff7abd5b6db6db6db6db6db6db6, 0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d) := by decide +kernel
private theorem bt65 : brun 11 (0) (0x1f3c1ffffffffffffffabffffffff7abd5b6db6db6db6db6db6db6) (0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d) = some (143, 0x1f, 0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db57abdffffffffd5000000000000000bc) := by decide +kernel
private theorem bt66 : brun 11 (143) (0x1f) (0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db57abdffffffffd5000000000000000bc) = some (94, 0x1f3d9ffffffffffffffabffffffffef57ab6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db, 0x36db) := by decide +kernel
private theorem bt67 : brun 11 (94) (0x1f3d9ffffffffffffffabffffffffef57ab6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db) (0x36db) = some (1, 0x1f600000000000, 0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d5eaf7ffffffffaa00000) := by decide +kernel
private theorem bt68 : brun 11 (1) (0x1f600000000000) (0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d5eaf7ffffffffaa00000) = some (54, 0x7d1ff, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d7abdffffffffd5ffffffffffffff) := by decide +kernel
private theorem bt69 : brun 11 (54) (0x7d1ff) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d7abdffffffffd5ffffffffffffff) = some (0, 0x7d1fff, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dd7abdffffffff95fffffffffffff) := by decide +kernel
private theorem bt70 : brun 11 (0) (0x7d1fff) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dd7abdffffffff95fffffffffffff) = some (25, 0x1f4ffffffffffffff, 0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6f5eaf7fffffffeafff) := by decide +kernel
private theorem bt71 : brun 11 (25) (0x1f4ffffffffffffff) (0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6f5eaf7fffffffeafff) = some (2, 0x7d7ffffffffffffffff, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db7d7abdffffffff57) := by decide +kernel
private theorem bt72 : brun 11 (2) (0x7d7ffffffffffffffff) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db7d7abdffffffff57) = some (1, 0x7dc00000000, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6fd7abdfffffffea800000000) := by decide +kernel
private theorem bt73 : brun 11 (1) (0x7dc00000000) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6fd7abdfffffffea800000000) = some (54, 0x7d8fffffffffffffffffabff, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dfd7abdfffff) := by decide +kernel
private theorem bt74 : brun 11 (54) (0x7d8fffffffffffffffffabff) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dfd7abdfffff) = some (54, 0x1f63fffffffffffffffff57ffffffef57aff6db6db6db6db6db6db6db6db6db6db6db6db6db6db, 0x36db6db6db6db6db6db6db6db6db6db6db6) := by decide +kernel
private theorem bt75 : brun 11 (54) (0x1f63fffffffffffffffff57ffffffef57aff6db6db6db6db6db6db6db6db6db6db6db6db6db6db) (0x36db6db6db6db6db6db6db6db6db6db6db6) = some (0, 0x1f63fffffffffffffffffabffffffef57affb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d, 0x36db6db6db6db6db6db6db6) := by decide +kernel
private theorem bt76 : brun 11 (0) (0x1f63fffffffffffffffffabffffffef57affb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d) (0x36db6db6db6db6db6db6db6) = some (64, 0x7d8ffffffffffffffffff57fffff, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db7f97abdf) := by decide +kernel
private theorem bt77 : brun 11 (64) (0x7d8ffffffffffffffffff57fffff) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db7f97abdf) = some (51, 0x7d9ffffffffffffffffffabffffffbd5e, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6ffd) := by decide +kernel
private theorem bt78 : brun 11 (51) (0x7d9ffffffffffffffffffabffffffbd5e) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6ffd) = some (35, 0x1f6ffffff, 0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db7ff5eaf7fffffea8000000000000) := by decide +kernel
private theorem bt79 : brun 11 (35) (0x1f6ffffff) (0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db7ff5eaf7fffffea8000000000000) = some (66, 0x7d1ffffffffffffffffffea, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dbffd7abdffffff) := by decide +kernel
private theorem bt80 : brun 11 (66) (0x7d1ffffffffffffffffffea) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dbffd7abdffffff) = some (2, 0x7d7, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db7ffd7abdffffff57ffffffffffffffffff) := by decide +kernel
private theorem bt81 : brun 11 (2) (0x7d7) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db7ffd7abdffffff57ffffffffffffffffff) = some (10, 0x7dc0000000000, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6fffd7abdfffffeafffffffff) := by decide +kernel
private theorem bt82 : brun 11 (10) (0x7dc0000000000) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6fffd7abdfffffeafffffffff) = some (54, 0x7d8fffffffffffffffffffabfffffbd5ebfffb6db6db6db6db6db6db6db6db6db6db6db6db6db6db, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6) := by decide +kernel
private theorem bt83 : brun 11 (54) (0x7d8fffffffffffffffffffabfffffbd5ebfffb6db6db6db6db6db6db6db6db6db6db6db6db6db6db) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6) = some (94, 0x7d8fffffffffffffffffffd5fffffbd5ebfffdb6db6db6db6db6db6db6db6db6db, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db) := by decide +kernel
private theorem bt84 : brun 11 (94) (0x7d8fffffffffffffffffffd5fffffbd5ebfffdb6db6db6db6db6db6db6db6db6db) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db) = some (2, 0x7d9fffffffffffffffffffeaff, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dbfff97abdfff) := by decide +kernel
private theorem bt85 : brun 11 (2) (0x7d9fffffffffffffffffffeaff) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dbfff97abdfff) = some (1, 0x1f6000, 0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dffff5eaf7ffffaa00000000000000000) := by decide +kernel
private theorem bt86 : brun 11 (1) (0x1f6000) (0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dffff5eaf7ffffaa00000000000000000) = some (2, 0x7d3fffffffffffff, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6ffffd7abdffffcafffffff) := by decide +kernel
private theorem bt87 : brun 11 (2) (0x7d3fffffffffffff) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6ffffd7abdffffcafffffff) = some (1, 0x7dc00000000000, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dffffd7abdffffd5000000000) := by decide +kernel
private theorem bt88 : brun 11 (1) (0x7dc00000000000) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dffffd7abdffffd5000000000) = some (40, 0x1f63ffffffffffffffffffff57fffef57afffff6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d, 0x36db6db6db6db6db6db6db6db6db6db6db6db6d) := by decide +kernel
private theorem bt89 : brun 11 (40) (0x1f63ffffffffffffffffffff57fffef57afffff6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d) (0x36db6db6db6db6db6db6db6db6db6db6db6db6d) = some (94, 0x1f63ffffffffffffffffffffabfffef57afffffb6db6db, 0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db) := by decide +kernel
private theorem bt90 : brun 11 (94) (0x1f63ffffffffffffffffffffabfffef57afffffb6db6db) (0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db) = some (2, 0x0, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db7ffffd7abdfffeafffffffffffffffffffffdbe) := by decide +kernel
private theorem bt91 : brun 11 (2) (0x0) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db7ffffd7abdfffeafffffffffffffffffffffdbe) = some (0, 0x7d1fffffffffffffffffff, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6fffffd7abdfffcaff) := by decide +kernel
private theorem bt92 : brun 11 (0) (0x7d1fffffffffffffffffff) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6fffffd7abdfffcaff) = some (75, 0x0, 0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db7fffff5eaf7fff540000000000000000000002f8) := by decide +kernel
private theorem bt93 : brun 11 (75) (0x0) (0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db7fffff5eaf7fff540000000000000000000002f8) = some (40, 0x1f63fffffffffffffffffffff57ffef57affffff6db6db6db6db6db6db6db6db6db6db6db6db6d, 0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d) := by decide +kernel
private theorem bt94 : brun 11 (40) (0x1f63fffffffffffffffffffff57ffef57affffff6db6db6db6db6db6db6db6db6db6db6db6db6d) (0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d) = some (0, 0x1f63fffffffffffffffffffffabffef57affffffb6, 0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d) := by decide +kernel
private theorem bt95 : brun 11 (0) (0x1f63fffffffffffffffffffffabffef57affffffb6) (0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d) = some (2, 0x7dbfffffffffffffffffffff, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db7fffffd7abdffeaf) := by decide +kernel
private theorem bt96 : brun 11 (2) (0x7dbfffffffffffffffffffff) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db7fffffd7abdffeaf) = some (2, 0x7d3fffffffff, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6ffffffd7abdffcafffffffffffff) := by decide +kernel
private theorem bt97 : brun 11 (2) (0x7d3fffffffff) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6ffffffd7abdffcafffffffffffff) = some (10, 0x1f7000000, 0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db7ffffff5eaf7ff57ffffffffffffffff) := by decide +kernel
private theorem bt98 : brun 11 (10) (0x1f7000000) (0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db7ffffff5eaf7ff57ffffffffffffffff) = some (94, 0x7d8ffffffffffffffffffffffd5ffbd5ebffffffdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db, 0xdb6db6db6db6db6db) := by decide +kernel
private theorem bt99 : brun 11 (94) (0x7d8ffffffffffffffffffffffd5ffbd5ebffffffdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db) (0xdb6db6db6db6db6db) = some (33, 0x7d9ffffffffffffffffffffffeaff, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dbffffffd7abd) := by decide +kernel
private theorem bt100 : brun 11 (33) (0x7d9ffffffffffffffffffffffeaff) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dbffffffd7abd) = some (54, 0x1f47ffffffffffffffffffff, 0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dfffffff5eaf7fabff) := by decide +kernel
private theorem bt101 : brun 11 (54) (0x1f47ffffffffffffffffffff) (0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dfffffff5eaf7fabff) = some (1, 0x7dc0000, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6fffffffd7abdfea8000000000000000000) := by decide +kernel
private theorem bt102 : brun 11 (1) (0x7dc0000) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6fffffffd7abdfea8000000000000000000) = some (40, 0x7d8fffffffffffffffffffffffabfbd5ebfffffffb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d, 0xdb6db6d) := by decide +kernel
private theorem bt103 : brun 11 (40) (0x7d8fffffffffffffffffffffffabfbd5ebfffffffb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d) (0xdb6db6d) = some (2, 0x1f67ffffffffffffffffffffff, 0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db7ffffffe5eaf7eaf) := by decide +kernel
private theorem bt104 : brun 11 (2) (0x1f67ffffffffffffffffffffff) (0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db7ffffffe5eaf7eaf) = some (54, 0x7d1ffffffffffffffffffff, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dbfffffffd7abdf57fff) := by decide +kernel
private theorem bt105 : brun 11 (54) (0x7d1ffffffffffffffffffff) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dbfffffffd7abdf57fff) = some (1, 0x7dc00000000000000, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db7fffffffd7abdf54000000000) := by decide +kernel
private theorem bt106 : brun 11 (1) (0x7dc00000000000000) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db7fffffffd7abdf54000000000) = some (0, 0x7d8ffffffffffffffffffffffff57bd5ebffffffff6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6, 0xdb6db6db6db6d) := by decide +kernel
private theorem bt107 : brun 11 (0) (0x7d8ffffffffffffffffffffffff57bd5ebffffffff6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6) (0xdb6db6db6db6d) = some (60, 0x7d9ffffff, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6ffffffffd7abdd5ffffffffffffffffff) := by decide +kernel
private theorem bt108 : brun 11 (60) (0x7d9ffffff) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6ffffffffd7abdd5ffffffffffffffffff) = some (2, 0x7d3fff, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dffffffffd7abd95fffffffffffffffffffff) := by decide +kernel
private theorem bt109 : brun 11 (2) (0x7d3fff) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dffffffffd7abd95fffffffffffffffffffff) = some (54, 0x1f63ffffffffffffffffff, 0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6fffffffff5eaf6affffff) := by decide +kernel
private theorem bt110 : brun 11 (54) (0x1f63ffffffffffffffffff) (0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6fffffffff5eaf6affffff) = some (94, 0x1f63ffffffffffffffffffffffffaaf57afffffffffb6db6db6db6db6db6db, 0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db) := by decide +kernel
private theorem bt111 : brun 11 (94) (0x1f63ffffffffffffffffffffffffaaf57afffffffffb6db6db6db6db6db6db) (0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db) = some (1, 0x1f800, 0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dfffffffff5eaf5500000000000000000000000) := by decide +kernel
private theorem bt112 : brun 11 (1) (0x1f800) (0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dfffffffff5eaf5500000000000000000000000) = some (15, 0x0, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db7ffffffffaf57aa800000000000000000000000067e0) := by decide +kernel
private theorem bt113 : brun 11 (15) (0x0) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db7ffffffffaf57aa800000000000000000000000067e0) = some (0, 0x1f9a3fffffffffffffffffffffffeabd5edffffffffdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6, 0x36db6db6db6db6db6d) := by decide +kernel
private theorem bt114 : brun 11 (0) (0x1f9a3fffffffffffffffffffffffeabd5edffffffffdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6) (0x36db6db6db6db6db6d) = some (2, 0x1f9afffffffffffffffffffffff, 0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dbffffffff6f57aaff) := by decide +kernel
private theorem bt115 : brun 11 (2) (0x1f9afffffffffffffffffffffff) (0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dbffffffff6f57aaff) = some (75, 0x0, 0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db7fffffffeef57aafffffffffffffffffffffffff99f80) := by decide +kernel
private theorem bt116 : brun 11 (75) (0x0) (0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db7fffffffeef57aafffffffffffffffffffffffff99f80) = some (54, 0x1f9a3ffffffffffffffffffffffffaaf57bdffffffff6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db, 0x36db6db6db6db6db6db6db6db6db6db6db6) := by decide +kernel
private theorem bt117 : brun 11 (54) (0x1f9a3ffffffffffffffffffffffffaaf57bdffffffff6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db) (0x36db6db6db6db6db6db6db6db6db6db6db6) = some (55, 0x7e69ffffffff, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dbfffffffdef57aafffffffffffffffff) := by decide +kernel
private theorem bt118 : brun 11 (55) (0x7e69ffffffff) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dbfffffffdef57aafffffffffffffffff) = some (36, 0x7e63fffffffffffffffffffffffff55eaf, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db7fffffffbe) := by decide +kernel
private theorem bt119 : brun 11 (36) (0x7e63fffffffffffffffffffffffff55eaf) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db7fffffffbe) = some (40, 0x7e68fffffffffffffffffffffffffaaf57bf7fffffff6db6db6db6db6db6db6db6db6db6db6db6db6db6d, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d) := by decide +kernel
private theorem bt120 : brun 11 (40) (0x7e68fffffffffffffffffffffffffaaf57bf7fffffff6db6db6db6db6db6db6db6db6db6db6db6db6db6d) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d) = some (55, 0x1f9a7ffffffffffffffffffffffff, 0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dbfffffff7ef57aaf) := by decide +kernel
private theorem bt121 : brun 11 (55) (0x1f9a7ffffffffffffffffffffffff) (0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dbfffffff7ef57aaf) = some (2, 0x7e63fffffffffffffffffffffffffd, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dfffffff3fbd5ea) := by decide +kernel
private theorem bt122 : brun 11 (2) (0x7e63fffffffffffffffffffffffffd) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dfffffff3fbd5ea) = some (54, 0x1f9a3fffffffffffffffffffffffffaaf57bfdfffffff6db6db6db6db6db6db6db6db6db6db6db6db6db6db, 0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6) := by decide +kernel
private theorem bt123 : brun 11 (54) (0x1f9a3fffffffffffffffffffffffffaaf57bfdfffffff6db6db6db6db6db6db6db6db6db6db6db6db6db6db) (0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6) = some (55, 0x7e69fffffffffffffff, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dbffffffdfef57aafffffffffff) := by decide +kernel
private theorem bt124 : brun 11 (55) (0x7e69fffffffffffffff) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dbffffffdfef57aafffffffffff) = some (60, 0x7e63fffffffffffffffffffffff, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db7ffffffbfef57aafff) := by decide +kernel
private theorem bt125 : brun 11 (60) (0x7e63fffffffffffffffffffffff) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db7ffffffbfef57aafff) = some (54, 0x7e68ffffffffffffffffffffffffffaaf57bff7ffffff6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db, 0xdb6db6db6db6db6db6db6db6db6db6db6db6) := by decide +kernel
private theorem bt126 : brun 11 (54) (0x7e68ffffffffffffffffffffffffffaaf57bff7ffffff6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db) (0xdb6db6db6db6db6db6db6db6db6db6db6db6) = some (2, 0x1f9afffffffff, 0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dbffffff7fef57aaffffffffffffffffff) := by decide +kernel
private theorem bt127 : brun 11 (2) (0x1f9afffffffff) (0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dbffffff7fef57aaffffffffffffffffff) = some (2, 0x1f99ffffffff, 0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db7fffffeffef57aafffffffffffffffffff) := by decide +kernel
private theorem bt128 : brun 11 (2) (0x1f99ffffffff) (0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db7fffffeffef57aafffffffffffffffffff) = some (0, 0x7e68ffffffffffffffffffffffffffeabd5efff7fffffdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d, 0xdb6db6db6db6db6) := by decide +kernel
private theorem bt129 : brun 11 (0) (0x7e68ffffffffffffffffffffffffffeabd5efff7fffffdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d) (0xdb6db6db6db6db6) = some (1, 0x7e680000, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dbfffffdffef57aa80000000000000000000000) := by decide +kernel
private theorem bt130 : brun 11 (1) (0x7e680000) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dbfffffdffef57aa80000000000000000000000) = some (1, 0x1f9b, 0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dfffffefffbd5eaa000000000000000000000000000) := by decide +kernel
private theorem bt131 : brun 11 (1) (0x1f9b) (0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dfffffefffbd5eaa000000000000000000000000000) = some (0, 0x1f9a3ffffffffffffffffffffffffffeabd5efffdfffffdb6db6db6db6db6, 0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d) := by decide +kernel
private theorem bt132 : brun 11 (0) (0x1f9a3ffffffffffffffffffffffffffeabd5efffdfffffdb6db6db6db6db6) (0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d) = some (54, 0x1f987fffffffffffffffffffffffffff55eaf7, 0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dbfffff7ff) := by decide +kernel
private theorem bt133 : brun 11 (54) (0x1f987fffffffffffffffffffffffffff55eaf7) (0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dbfffff7ff) = some (54, 0x1f9a3fffffffffffffffffffffffffff55eaf7fff, 0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db7ffffe) := by decide +kernel
private theorem bt134 : brun 11 (54) (0x1f9a3fffffffffffffffffffffffffff55eaf7fff) (0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db7ffffe) = some (16, 0x7e69fffffffffffffffffffffffffffeabd5e, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dfffff7fff) := by decide +kernel
private theorem bt135 : brun 11 (16) (0x7e69fffffffffffffffffffffffffffeabd5e) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dfffff7fff) = some (60, 0x1f98fffffffffffffffff, 0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6fffffbfffdeaf55fffffffffff) := by decide +kernel
private theorem bt136 : brun 11 (60) (0x1f98fffffffffffffffff) (0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6fffffbfffdeaf55fffffffffff) = some (0, 0x1f9a3fffffffffffffffffffffffffffd57abdffff7ffffb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d, 0x36) := by decide +kernel
private theorem bt137 : brun 11 (0) (0x1f9a3fffffffffffffffffffffffffffd57abdffff7ffffb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d) (0x36) = some (1, 0x7e680000000000000, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db7ffff7fffdeaf55000000000000000) := by decide +kernel
private theorem bt138 : brun 11 (1) (0x7e680000000000000) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db7ffff7fffdeaf55000000000000000) = some (1, 0x7e6c00000000000000000000000000, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6ffffeffffdeaf5500) := by decide +kernel
private theorem bt139 : brun 11 (1) (0x7e6c00000000000000000000000000) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6ffffeffffdeaf5500) = some (64, 0x7e68ffffffffff, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6ffffdffff3d5eabffffffffffffffffff) := by decide +kernel
private theorem bt140 : brun 11 (64) (0x7e68ffffffffff) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6ffffdffff3d5eabffffffffffffffffff) = some (2, 0x7e63fffffffffffffff, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dffff3ffffbd5eabfffffffffffff) := by decide +kernel
private theorem bt141 : brun 11 (2) (0x7e63fffffffffffffff) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dffff3ffffbd5eabfffffffffffff) = some (54, 0x1f9a3ffffffffffffffffffffffffffffaaf57bffffdffff6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6, 0x36db6db6db6db6db6db6db6db6db6db) := by decide +kernel
private theorem bt142 : brun 11 (54) (0x1f9a3ffffffffffffffffffffffffffffaaf57bffffdffff6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6) (0x36db6db6db6db6db6db6db6db6db6db) = some (75, 0x0, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dbfffdffffef57aa80000000000000000000000000000167e00) := by decide +kernel
private theorem bt143 : brun 11 (75) (0x0) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dbfffdffffef57aa80000000000000000000000000000167e00) = some (1, 0x1f9b000000000000000000, 0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dfffefffffbd5eaa00000000000) := by decide +kernel
private theorem bt144 : brun 11 (1) (0x1f9b000000000000000000) (0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dfffefffffbd5eaa00000000000) = some (64, 0x1f9a3ffffff, 0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dfffdffffe7abd57ffffffffffffffffffffff) := by decide +kernel
private theorem bt145 : brun 11 (64) (0x1f9a3ffffff) (0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dfffdffffe7abd57ffffffffffffffffffffff) = some (3, 0x1f98fffffffffffffffffffffffffffffea, 0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dbfff3fffff7abd) := by decide +kernel
private theorem bt146 : brun 11 (3) (0x1f98fffffffffffffffffffffffffffffea) (0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dbfff3fffff7abd) = some (54, 0x1f9a3fffffffffffffffffffffffffffff55eaf7fffff7ffedb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db, 0x36db6) := by decide +kernel
private theorem bt147 : brun 11 (54) (0x1f9a3fffffffffffffffffffffffffffff55eaf7fffff7ffedb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db) (0x36db6) = some (10, 0x7e6800000000000000000000000000, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dfff7fffff7abd57fff) := by decide +kernel
private theorem bt148 : brun 11 (10) (0x7e6800000000000000000000000000) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dfff7fffff7abd57fff) = some (54, 0x1f9a3ffffff, 0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6fffbfffffdeaf55fffffffffffffffffffffff) := by decide +kernel
private theorem bt149 : brun 11 (54) (0x1f9a3ffffff) (0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6fffbfffffdeaf55fffffffffffffffffffffff) = some (55, 0x7e69fffffffffffffffffffffffffff, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dbffdfffffef57aafff) := by decide +kernel
private theorem bt150 : brun 11 (55) (0x7e69fffffffffffffffffffffffffff) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dbffdfffffef57aafff) = some (2, 0x7e67fffffffff, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db7ffbfffffef57aafffffffffffffffffffff) := by decide +kernel
private theorem bt151 : brun 11 (2) (0x7e67fffffffff) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db7ffbfffffef57aafffffffffffffffffffff) = some (0, 0x1f9a3fffffffffffffffffffffffffffffeabd5effffffdffdb6db6db6db6db6db6db6db6db6db6db6db6d, 0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6) := by decide +kernel
private theorem bt152 : brun 11 (0) (0x1f9a3fffffffffffffffffffffffffffffeabd5effffffdffdb6db6db6db6db6db6db6db6db6db6db6db6d) (0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6) = some (0, 0x1f987ffffffffffffffff, 0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dbff3ffffff7abd57fffffffffffff) := by decide +kernel
private theorem bt153 : brun 11 (0) (0x1f987ffffffffffffffff) (0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dbff3ffffff7abd57fffffffffffff) = some (54, 0x1f9a3ffffffffffffffffffffffffffffff55eaf7ffffff7fedb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db, 0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6) := by decide +kernel
private theorem bt154 : brun 11 (54) (0x1f9a3ffffffffffffffffffffffffffffff55eaf7ffffff7fedb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db) (0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6) = some (1, 0x1f9a0000000, 0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db7fdffffffdeaf55000000000000000000000000) := by decide +kernel
private theorem bt155 : brun 11 (1) (0x1f9a0000000) (0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db7fdffffffdeaf55000000000000000000000000) = some (10, 0x7e6c0000000, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dbfefffffff7abd57fffffffffffffffffffffff) := by decide +kernel
private theorem bt156 : brun 11 (10) (0x7e6c0000000) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dbfefffffff7abd57fffffffffffffffffffffff) = some (55, 0x7e69ffffffffffffffffffffffffff, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dbfdffffffef57aafffff) := by decide +kernel
private theorem bt157 : brun 11 (55) (0x7e69ffffffffffffffffffffffffff) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dbfdffffffef57aafffff) = some (2, 0x7e67ffffffffffffffffffffffff, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db7fbffffffef57aafffffff) := by decide +kernel
private theorem bt158 : brun 11 (2) (0x7e67ffffffffffffffffffffffff) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db7fbffffffef57aafffffff) = some (0, 0x1f9a3ffffffffffffffffffffffffffffffeabd5efffffffdfdb6db6d, 0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6) := by decide +kernel
private theorem bt159 : brun 11 (0) (0x1f9a3ffffffffffffffffffffffffffffffeabd5efffffffdfdb6db6d) (0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6) = some (2, 0x1f98fffffffffffffffff, 0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dbf3fffffff7abd57ffffffffffffff) := by decide +kernel
private theorem bt160 : brun 11 (2) (0x1f98fffffffffffffffff) (0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dbf3fffffff7abd57ffffffffffffff) = some (0, 0x7e68fffffffffffffffffffffffffffffffd57abdfffffffdfb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d, 0xdb6db6db6) := by decide +kernel
private theorem bt161 : brun 11 (0) (0x7e68fffffffffffffffffffffffffffffffd57abdfffffffdfb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d) (0xdb6db6db6) = some (54, 0x7e61ffffffffffffffffff, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6df7fffffff7abd57fffffffffffff) := by decide +kernel
private theorem bt162 : brun 11 (54) (0x7e61ffffffffffffffffff) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6df7fffffff7abd57fffffffffffff) = some (54, 0x1f9a3fffffffffffffffffffffffffffffffaaf57bfffffffdf6db6db6db6db6db6db6db6db6db6db6db6, 0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db) := by decide +kernel
private theorem bt163 : brun 11 (54) (0x1f9a3fffffffffffffffffffffffffffffffaaf57bfffffffdf6db6db6db6db6db6db6db6db6db6db6db6) (0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db) = some (112, 0x7, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dbdfffffffef57aa80000000000000000000000000000000167) := by decide +kernel
private theorem bt164 : brun 11 (112) (0x7) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dbdfffffffef57aa80000000000000000000000000000000167) = some (10, 0x1f9b00000000, 0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6deffffffffbd5eabffffffffffffffffffffffff) := by decide +kernel
private theorem bt165 : brun 11 (10) (0x1f9b00000000) (0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6deffffffffbd5eabffffffffffffffffffffffff) = some (55, 0x1f9a7ffffff, 0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6ddffffffff7abd57fffffffffffffffffffffffff) := by decide +kernel
private theorem bt166 : brun 11 (55) (0x1f9a7ffffff) (0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6ddffffffff7abd57fffffffffffffffffffffffff) = some (35, 0x7e67fff, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6effffffffdeaf5500000000000000000000000000000) := by decide +kernel
private theorem bt167 : brun 11 (35) (0x7e67fff) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6effffffffdeaf5500000000000000000000000000000) = some (77, 0x7e, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dffffffff3d5eabffffffffffffffffffffffffffffffff96) := by decide +kernel
private theorem bt168 : brun 11 (77) (0x7e) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dffffffff3d5eabffffffffffffffffffffffffffffffff96) = some (60, 0x1f98fff, 0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6ffffffffef57aaffffffffffffffffffffffffffffff) := by decide +kernel
private theorem bt169 : brun 11 (60) (0x1f98fff) (0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6ffffffffef57aaffffffffffffffffffffffffffffff) = some (94, 0x7e68ffffffffffffffffffffffffffffffffeabd5efffffffff5b6db6db6db6db6db6db6db, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db) := by decide +kernel
private theorem bt170 : brun 11 (94) (0x7e68ffffffffffffffffffffffffffffffffeabd5efffffffff5b6db6db6db6db6db6db6db) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db) = some (2, 0x7e63fffffffffffffffffffffff, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d8fffffffff7abd57fffffffff) := by decide +kernel
private theorem bt171 : brun 11 (2) (0x7e63fffffffffffffffffffffff) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d8fffffffff7abd57fffffffff) = some (0, 0x7e73ffffffffffffffffffffffffffffffffeabd5efffffffffadb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d, 0xdb6db6db6db6db6db6db6db6db6db6db6db6) := by decide +kernel
private theorem bt172 : brun 11 (0) (0x7e73ffffffffffffffffffffffffffffffffeabd5efffffffffadb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d) (0xdb6db6db6db6db6db6db6db6db6db6db6db6) = some (54, 0x7e8ffffffffffffffffffffff, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db5ffffffffef57aaffffffffffff) := by decide +kernel
private theorem bt173 : brun 11 (54) (0x7e8ffffffffffffffffffffff) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db5ffffffffef57aaffffffffffff) = some (75, 0x0, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db5ffffffffdeaf55ffffffffffffffffffffffffffffffffff37e0) := by decide +kernel
private theorem bt174 : brun 11 (75) (0x0) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db5ffffffffdeaf55ffffffffffffffffffffffffffffffffff37e0) = some (54, 0x1fb0, 0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d7fffffffdeaf55ffffffffffffffffffffffffffffffffff) := by decide +kernel
private theorem bt175 : brun 11 (54) (0x1fb0) (0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d7fffffffdeaf55ffffffffffffffffffffffffffffffffff) = some (137, 0x1fb, 0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d7fffffffbd5eabffffffffffffffffffffffffffffffffffc) := by decide +kernel
private theorem bt176 : brun 11 (137) (0x1fb) (0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d7fffffffbd5eabffffffffffffffffffffffffffffffffffc) = some (54, 0x1fb0fffff, 0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d7ffffffef57aaffffffffffffffffffffffffffffff) := by decide +kernel
private theorem bt177 : brun 11 (54) (0x1fb0fffff) (0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d7ffffffef57aaffffffffffffffffffffffffffffff) = some (2, 0x7ecffff, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db5fffffff7abd57fffffffffffffffffffffffffffffff) := by decide +kernel
private theorem bt178 : brun 11 (2) (0x7ecffff) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db5fffffff7abd57fffffffffffffffffffffffffffffff) = some (54, 0x1fb0ffffffffffffffffffffffffffff, 0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d7ffffff7abd57fffffff) := by decide +kernel
private theorem bt179 : brun 11 (54) (0x1fb0ffffffffffffffffffffffffffff) (0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d7ffffff7abd57fffffff) = some (1, 0x7ecffffffffffffffffffffffffffffffffffff, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db5ffffffbd5eab) := by decide +kernel
private theorem bt180 : brun 11 (1) (0x7ecffffffffffffffffffffffffffffffffffff) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db5ffffffbd5eab) = some (0, 0x7ec3ffffffffffffff, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db5fffffe7abd57fffffffffffffffffffff) := by decide +kernel
private theorem bt181 : brun 11 (0) (0x7ec3ffffffffffffff) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db5fffffe7abd57fffffffffffffffffffff) = some (143, 0x1f, 0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d7fffff7abd540000000000000000000000000000000000002d) := by decide +kernel
private theorem bt182 : brun 11 (143) (0x1f) (0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d7fffff7abd540000000000000000000000000000000000002d) = some (2, 0x7ec7fffffffffffffffffffffffffffffff, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db5fffff3d5eabfffff) := by decide +kernel
private theorem bt183 : brun 11 (2) (0x7ec7fffffffffffffffffffffffffffffff) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db5fffff3d5eabfffff) = some (10, 0x7ed000000000000000000, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db5ffffef57aaffffffffffffffffffff) := by decide +kernel
private theorem bt184 : brun 11 (10) (0x7ed000000000000000000) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db5ffffef57aaffffffffffffffffffff) = some (2, 0x7ecffffffffff, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db5ffffdeaf55ffffffffffffffffffffffffffff) := by decide +kernel
private theorem bt185 : brun 11 (2) (0x7ecffffffffff) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db5ffffdeaf55ffffffffffffffffffffffffffff) = some (0, 0x1fb0fffffffffffffffffffffff, 0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d7fffcf57aafffffffffffffff) := by decide +kernel
private theorem bt186 : brun 11 (0) (0x1fb0fffffffffffffffffffffff) (0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d7fffcf57aafffffffffffffff) = some (1, 0x7ed0000, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db5fffef57aa80000000000000000000000000000000000) := by decide +kernel
private theorem bt187 : brun 11 (1) (0x7ed0000) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db5fffef57aa80000000000000000000000000000000000) = some (55, 0x1fb1fffffffffffffffffffffff, 0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d7fff7abd57fffffffffffffff) := by decide +kernel
private theorem bt188 : brun 11 (55) (0x1fb1fffffffffffffffffffffff) (0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d7fff7abd57fffffffffffffff) = some (54, 0x1fb0ffffffffffffffffffffffffffffffff, 0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d7ffdeaf55fffffff) := by decide +kernel
private theorem bt189 : brun 11 (54) (0x1fb0ffffffffffffffffffffffffffffffff) (0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d7ffdeaf55fffffff) = some (143, 0x1f, 0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d7ffbd5eaa0000000000000000000000000000000000000000d) := by decide +kernel
private theorem bt190 : brun 11 (143) (0x1f) (0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d7ffbd5eaa0000000000000000000000000000000000000000d) = some (55, 0x1fb1fffffffffffffffffffffffffffffffffff, 0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d7ff7abd57ffff) := by decide +kernel
private theorem bt191 : brun 11 (55) (0x1fb1fffffffffffffffffffffffffffffffffff) (0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d7ff7abd57ffff) = some (54, 0x1fb0ffffffffffffffffffffffffffffffff, 0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d7fdeaf55ffffffff) := by decide +kernel
private theorem bt192 : brun 11 (54) (0x1fb0ffffffffffffffffffffffffffffffff) (0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d7fdeaf55ffffffff) = some (112, 0x7, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db5fef57aa80000000000000000000000000000000000000000b7) := by decide +kernel
private theorem bt193 : brun 11 (112) (0x7) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db5fef57aa80000000000000000000000000000000000000000b7) = some (55, 0x1fb1fffffffffffffff, 0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d7f7abd57fffffffffffffffffffffffff) := by decide +kernel
private theorem bt194 : brun 11 (55) (0x1fb1fffffffffffffff) (0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d7f7abd57fffffffffffffffffffffffff) = some (0, 0x1fb0fffffffffffffffffffffffffffff, 0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d7cf57aaffffffffffff) := by decide +kernel
private theorem bt195 : brun 11 (0) (0x1fb0fffffffffffffffffffffffffffff) (0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d7cf57aaffffffffffff) = some (1, 0x7ed0000000000000000000000000000000000, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db5ef57aa80000000) := by decide +kernel
private theorem bt196 : brun 11 (1) (0x7ed0000000000000000000000000000000000) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db5ef57aa80000000) = some (2, 0x7ecffffffffffffffffffffffffff, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db5deaf55ffffffffffffffff) := by decide +kernel
private theorem bt197 : brun 11 (2) (0x7ecffffffffffffffffffffffffff) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db5deaf55ffffffffffffffff) = some (2, 0x7ec7fffffffffffffffffffff, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db53d5eabffffffffffffffffffff) := by decide +kernel
private theorem bt198 : brun 11 (2) (0x7ec7fffffffffffffffffffff) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db53d5eabffffffffffffffffffff) = some (97, 0x7ec3fffffffffffffffffffff, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db57abd57ffffffffffffffffffff) := by decide +kernel
private theorem bt199 : brun 9 (97) (0x7ec3fffffffffffffffffffff) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db57abd57ffffffffffffffffffff) = some (6, 0x20000000, 0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d5eaf5500000000000000000000000000000000000000) := by decide +kernel
private theorem bt200 : brun 8 (6) (0x20000000) (0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d5eaf5500000000000000000000000000000000000000) = some (1, 0x80000000000000000000, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db57abd540000000000000000000000000) := by decide +kernel
private theorem bt201 : brun 6 (1) (0x80000000000000000000) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db57abd540000000000000000000000000) = some (1, 0x8000, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db57abd5400000000000000000000000000000000000000000) := by decide +kernel
private theorem bt202 : brun 5 (1) (0x8000) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db57abd5400000000000000000000000000000000000000000) = some (75, 0x0, 0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d5eaf550000000000000000000000000000000000000000000004) := by decide +kernel
private theorem bt203 : brun 1 (75) (0x0) (0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d5eaf550000000000000000000000000000000000000000000004) = some (75, 0x0, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db57abd54000000000000000000000000000000000000000000001) := by decide +kernel
private theorem bt204 : brun 0 (75) (0x0) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db57abd54000000000000000000000000000000000000000000001) = some (84, 0x1, 0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dabd5eaa000000000000000000000000000000000000000000000) := by decide +kernel

private theorem bootR_eq : ofL bootR = 0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dabd5eaa000000000000000000000000000000000000000000000 := by decide +kernel
theorem boot : Rt ((0, fun _ => 0) : Cn) (C 84 [true] bootR) := by
  have e0 : ((0, fun _ => 0) : Cn) = Nc 0 0 0 := by
    unfold Nc; congr 1; funext i; rcases i with n | n <;> simp [nt, bf]
  rw [e0]
  refine (brun_sound _ bt0).trans ?_
  refine (brun_sound _ bt1).trans ?_
  refine (brun_sound _ bt2).trans ?_
  refine (brun_sound _ bt3).trans ?_
  refine (brun_sound _ bt4).trans ?_
  refine (brun_sound _ bt5).trans ?_
  refine (brun_sound _ bt6).trans ?_
  refine (brun_sound _ bt7).trans ?_
  refine (brun_sound _ bt8).trans ?_
  refine (brun_sound _ bt9).trans ?_
  refine (brun_sound _ bt10).trans ?_
  refine (brun_sound _ bt11).trans ?_
  refine (brun_sound _ bt12).trans ?_
  refine (brun_sound _ bt13).trans ?_
  refine (brun_sound _ bt14).trans ?_
  refine (brun_sound _ bt15).trans ?_
  refine (brun_sound _ bt16).trans ?_
  refine (brun_sound _ bt17).trans ?_
  refine (brun_sound _ bt18).trans ?_
  refine (brun_sound _ bt19).trans ?_
  refine (brun_sound _ bt20).trans ?_
  refine (brun_sound _ bt21).trans ?_
  refine (brun_sound _ bt22).trans ?_
  refine (brun_sound _ bt23).trans ?_
  refine (brun_sound _ bt24).trans ?_
  refine (brun_sound _ bt25).trans ?_
  refine (brun_sound _ bt26).trans ?_
  refine (brun_sound _ bt27).trans ?_
  refine (brun_sound _ bt28).trans ?_
  refine (brun_sound _ bt29).trans ?_
  refine (brun_sound _ bt30).trans ?_
  refine (brun_sound _ bt31).trans ?_
  refine (brun_sound _ bt32).trans ?_
  refine (brun_sound _ bt33).trans ?_
  refine (brun_sound _ bt34).trans ?_
  refine (brun_sound _ bt35).trans ?_
  refine (brun_sound _ bt36).trans ?_
  refine (brun_sound _ bt37).trans ?_
  refine (brun_sound _ bt38).trans ?_
  refine (brun_sound _ bt39).trans ?_
  refine (brun_sound _ bt40).trans ?_
  refine (brun_sound _ bt41).trans ?_
  refine (brun_sound _ bt42).trans ?_
  refine (brun_sound _ bt43).trans ?_
  refine (brun_sound _ bt44).trans ?_
  refine (brun_sound _ bt45).trans ?_
  refine (brun_sound _ bt46).trans ?_
  refine (brun_sound _ bt47).trans ?_
  refine (brun_sound _ bt48).trans ?_
  refine (brun_sound _ bt49).trans ?_
  refine (brun_sound _ bt50).trans ?_
  refine (brun_sound _ bt51).trans ?_
  refine (brun_sound _ bt52).trans ?_
  refine (brun_sound _ bt53).trans ?_
  refine (brun_sound _ bt54).trans ?_
  refine (brun_sound _ bt55).trans ?_
  refine (brun_sound _ bt56).trans ?_
  refine (brun_sound _ bt57).trans ?_
  refine (brun_sound _ bt58).trans ?_
  refine (brun_sound _ bt59).trans ?_
  refine (brun_sound _ bt60).trans ?_
  refine (brun_sound _ bt61).trans ?_
  refine (brun_sound _ bt62).trans ?_
  refine (brun_sound _ bt63).trans ?_
  refine (brun_sound _ bt64).trans ?_
  refine (brun_sound _ bt65).trans ?_
  refine (brun_sound _ bt66).trans ?_
  refine (brun_sound _ bt67).trans ?_
  refine (brun_sound _ bt68).trans ?_
  refine (brun_sound _ bt69).trans ?_
  refine (brun_sound _ bt70).trans ?_
  refine (brun_sound _ bt71).trans ?_
  refine (brun_sound _ bt72).trans ?_
  refine (brun_sound _ bt73).trans ?_
  refine (brun_sound _ bt74).trans ?_
  refine (brun_sound _ bt75).trans ?_
  refine (brun_sound _ bt76).trans ?_
  refine (brun_sound _ bt77).trans ?_
  refine (brun_sound _ bt78).trans ?_
  refine (brun_sound _ bt79).trans ?_
  refine (brun_sound _ bt80).trans ?_
  refine (brun_sound _ bt81).trans ?_
  refine (brun_sound _ bt82).trans ?_
  refine (brun_sound _ bt83).trans ?_
  refine (brun_sound _ bt84).trans ?_
  refine (brun_sound _ bt85).trans ?_
  refine (brun_sound _ bt86).trans ?_
  refine (brun_sound _ bt87).trans ?_
  refine (brun_sound _ bt88).trans ?_
  refine (brun_sound _ bt89).trans ?_
  refine (brun_sound _ bt90).trans ?_
  refine (brun_sound _ bt91).trans ?_
  refine (brun_sound _ bt92).trans ?_
  refine (brun_sound _ bt93).trans ?_
  refine (brun_sound _ bt94).trans ?_
  refine (brun_sound _ bt95).trans ?_
  refine (brun_sound _ bt96).trans ?_
  refine (brun_sound _ bt97).trans ?_
  refine (brun_sound _ bt98).trans ?_
  refine (brun_sound _ bt99).trans ?_
  refine (brun_sound _ bt100).trans ?_
  refine (brun_sound _ bt101).trans ?_
  refine (brun_sound _ bt102).trans ?_
  refine (brun_sound _ bt103).trans ?_
  refine (brun_sound _ bt104).trans ?_
  refine (brun_sound _ bt105).trans ?_
  refine (brun_sound _ bt106).trans ?_
  refine (brun_sound _ bt107).trans ?_
  refine (brun_sound _ bt108).trans ?_
  refine (brun_sound _ bt109).trans ?_
  refine (brun_sound _ bt110).trans ?_
  refine (brun_sound _ bt111).trans ?_
  refine (brun_sound _ bt112).trans ?_
  refine (brun_sound _ bt113).trans ?_
  refine (brun_sound _ bt114).trans ?_
  refine (brun_sound _ bt115).trans ?_
  refine (brun_sound _ bt116).trans ?_
  refine (brun_sound _ bt117).trans ?_
  refine (brun_sound _ bt118).trans ?_
  refine (brun_sound _ bt119).trans ?_
  refine (brun_sound _ bt120).trans ?_
  refine (brun_sound _ bt121).trans ?_
  refine (brun_sound _ bt122).trans ?_
  refine (brun_sound _ bt123).trans ?_
  refine (brun_sound _ bt124).trans ?_
  refine (brun_sound _ bt125).trans ?_
  refine (brun_sound _ bt126).trans ?_
  refine (brun_sound _ bt127).trans ?_
  refine (brun_sound _ bt128).trans ?_
  refine (brun_sound _ bt129).trans ?_
  refine (brun_sound _ bt130).trans ?_
  refine (brun_sound _ bt131).trans ?_
  refine (brun_sound _ bt132).trans ?_
  refine (brun_sound _ bt133).trans ?_
  refine (brun_sound _ bt134).trans ?_
  refine (brun_sound _ bt135).trans ?_
  refine (brun_sound _ bt136).trans ?_
  refine (brun_sound _ bt137).trans ?_
  refine (brun_sound _ bt138).trans ?_
  refine (brun_sound _ bt139).trans ?_
  refine (brun_sound _ bt140).trans ?_
  refine (brun_sound _ bt141).trans ?_
  refine (brun_sound _ bt142).trans ?_
  refine (brun_sound _ bt143).trans ?_
  refine (brun_sound _ bt144).trans ?_
  refine (brun_sound _ bt145).trans ?_
  refine (brun_sound _ bt146).trans ?_
  refine (brun_sound _ bt147).trans ?_
  refine (brun_sound _ bt148).trans ?_
  refine (brun_sound _ bt149).trans ?_
  refine (brun_sound _ bt150).trans ?_
  refine (brun_sound _ bt151).trans ?_
  refine (brun_sound _ bt152).trans ?_
  refine (brun_sound _ bt153).trans ?_
  refine (brun_sound _ bt154).trans ?_
  refine (brun_sound _ bt155).trans ?_
  refine (brun_sound _ bt156).trans ?_
  refine (brun_sound _ bt157).trans ?_
  refine (brun_sound _ bt158).trans ?_
  refine (brun_sound _ bt159).trans ?_
  refine (brun_sound _ bt160).trans ?_
  refine (brun_sound _ bt161).trans ?_
  refine (brun_sound _ bt162).trans ?_
  refine (brun_sound _ bt163).trans ?_
  refine (brun_sound _ bt164).trans ?_
  refine (brun_sound _ bt165).trans ?_
  refine (brun_sound _ bt166).trans ?_
  refine (brun_sound _ bt167).trans ?_
  refine (brun_sound _ bt168).trans ?_
  refine (brun_sound _ bt169).trans ?_
  refine (brun_sound _ bt170).trans ?_
  refine (brun_sound _ bt171).trans ?_
  refine (brun_sound _ bt172).trans ?_
  refine (brun_sound _ bt173).trans ?_
  refine (brun_sound _ bt174).trans ?_
  refine (brun_sound _ bt175).trans ?_
  refine (brun_sound _ bt176).trans ?_
  refine (brun_sound _ bt177).trans ?_
  refine (brun_sound _ bt178).trans ?_
  refine (brun_sound _ bt179).trans ?_
  refine (brun_sound _ bt180).trans ?_
  refine (brun_sound _ bt181).trans ?_
  refine (brun_sound _ bt182).trans ?_
  refine (brun_sound _ bt183).trans ?_
  refine (brun_sound _ bt184).trans ?_
  refine (brun_sound _ bt185).trans ?_
  refine (brun_sound _ bt186).trans ?_
  refine (brun_sound _ bt187).trans ?_
  refine (brun_sound _ bt188).trans ?_
  refine (brun_sound _ bt189).trans ?_
  refine (brun_sound _ bt190).trans ?_
  refine (brun_sound _ bt191).trans ?_
  refine (brun_sound _ bt192).trans ?_
  refine (brun_sound _ bt193).trans ?_
  refine (brun_sound _ bt194).trans ?_
  refine (brun_sound _ bt195).trans ?_
  refine (brun_sound _ bt196).trans ?_
  refine (brun_sound _ bt197).trans ?_
  refine (brun_sound _ bt198).trans ?_
  refine (brun_sound _ bt199).trans ?_
  refine (brun_sound _ bt200).trans ?_
  refine (brun_sound _ bt201).trans ?_
  refine (brun_sound _ bt202).trans ?_
  refine (brun_sound _ bt203).trans ?_
  refine (brun_sound _ bt204).trans ?_
  rw [← Nc_ofL, bootR_eq]
  exact .refl

end K230
end TB

section T8
namespace K230
open Relation

def Gs (n : ℕ) : Prop := ∀ k, Good (unP ((fun z => (unP z).2)^[k] n)).1
theorem Gs_hd {n} (h : Gs n) : Good (unP n).1 := h 0
theorem Gs_tl {n} (h : Gs n) : Gs (unP n).2 := fun k => h (k + 1)
theorem Gs_P {a b} (h : Good a) (k : Gs b) : Gs (P a b) := by
  intro j
  cases j with
  | zero => simpa [unP_P'] using h
  | succ j => simpa [unP_P', Function.iterate_succ_apply] using k j
theorem Gs_0 : Gs 0 := by
  intro k
  have : (fun z => (unP z).2)^[k] 0 = 0 := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih]; rfl
  rw [this]; exact good0

def Inv (m : S) : Prop := m.s1 = 0 ∧ m.s2 = 0 ∧ m.ac = 0 ∧ Good m.tw ∧ Good m.p2 ∧ Gs m.ws
def Ok (e : E) (m : S) : Prop := ∃ x m', (x = .n ∨ x = .b 1) ∧ Sem e m x m' ∧ Inv m'

theorem Ok.cdr {n a b m m1} (ha : (nd n).1 = a) (hb : (nd n).2 = b) (h : Sem a m .n m1) (k : Ok b m1) :
    Ok (.N n) m := by
  obtain ⟨x, m2, rfl | rfl, h1, h2⟩ := k
  · exact ⟨_, m2, .inl rfl, cdr_n ha hb h h1, h2⟩
  · exact ⟨_, m2, .inr rfl, cdr_b 0 ha hb h h1, h2⟩

theorem n5 : ∀ (k : ℕ) (m : S), m.s1 = k → Sem (.N 5) m .n { m with np := m.np + k + 1, s1 := 0 } := by
  intro k
  induction k with
  | zero =>
    rintro ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8⟩ h
    simp only at h; subst h
    have := cdr_n (show (nd 5).1 = _ from rfl) (show (nd 5).2 = _ from rfl) (sem_I 0 ⟨a0, a1, a2, a3, a4, a5, 0, a7, a8⟩) (car_b1 (show (nd 4).1 = _ from rfl) (sem_D0 6 _ rfl))
    simpa [S.inc] using this
  | succ k ih =>
    rintro ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8⟩ h
    simp only at h; subst h
    have h1 := cdr_l (show (nd 5).1 = _ from rfl) (show (nd 5).2 = _ from rfl) (sem_I 0 ⟨a0, a1, a2, a3, a4, a5, k + 1, a7, a8⟩)
      (cdr_c 0 (show (nd 4).1 = _ from rfl) (show (nd 4).2 = _ from rfl) (sem_D 6 _ (by simp [S.get, S.inc])) (sem_K 2 _)) (ih _ (by simp [S.dec, S.inc]))
    have e : a0 + 1 + k + 1 = a0 + (k + 1) + 1 := by omega
    simpa [S.dec, S.inc, e] using h1
theorem n7 (m : S) (h : m.s1 = 0) : ∃ x y, Sem (.N 7) m .n { m with np := x, pl := y } := by
  rcases m with ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8⟩
  simp only at h; subst h
  cases a8 with
  | zero =>
    have h1 := cdr_n (show (nd 7).1 = _ from rfl) (show (nd 7).2 = _ from rfl) (car_b1 (show (nd 0).1 = _ from rfl) (sem_D0 8 ⟨a0, a1, a2, a3, a4, a5, 0, a7, 0⟩ rfl))
      (cdr_n (show (nd 6).1 = _ from rfl) (show (nd 6).2 = _ from rfl) (n3 _) (n5 _ _ rfl))
    exact ⟨_, _, by simpa using h1⟩
  | succ y =>
    have h1 := car_b1 (show (nd 7).1 = _ from rfl) (cdr_b 0 (show (nd 0).1 = _ from rfl) (show (nd 0).2 = _ from rfl) (sem_D 8 ⟨a0, a1, a2, a3, a4, a5, 0, a7, y + 1⟩ (by simp [S.get]))
      (sem_B 1 _))
    exact ⟨a0, y, by simpa [S.dec] using h1⟩

theorem ok184 (m : S) (h : Inv m) : Ok (.N 184) m := by
  rcases m with ⟨a0, t, w, a3, a, b, a6, a7, a8⟩
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  simp only at h1 h2 h3 h4 h5 h6; subst h1; subst h2; subst h3
  have k1 := cdr_n (show (nd 182).1 = _ from rfl) (show (nd 182).2 = _ from rfl) (c68 ⟨a0, t, w, 0, a, b, 0, 0, a8⟩ rfl rfl).1 (n24 _)
  simp only [f68, f67, f38, f41, f56, unP_P', Nat.zero_add] at k1
  by_cases hh : 4 * P t a = b
  · have k2 := cdr_n (show (nd 183).1 = _ from rfl) (show (nd 183).2 = _ from rfl) (eq157 ⟨a0, 0, w, 0, a, b, 4 * P t a, 0, a8⟩ hh) (c67 ⟨a0, 0, w, 0, a, 0, 0, 0, a8⟩ rfl rfl).1
    refine ⟨_, _, .inl rfl, cdr_n (show (nd 184).1 = _ from rfl) (show (nd 184).2 = _ from rfl) k1 k2, rfl, rfl, rfl, ?_, good0, ?_⟩
    · subst hh; simpa [f67, f38, f41] using good_mp h5 h4
    · simpa [f67, f38, f41] using Gs_P good0 h6
  · exact ⟨_, _, .inl rfl, cdr_n (show (nd 184).1 = _ from rfl) (show (nd 184).2 = _ from rfl) k1 (car_b1 (n := 183) (show (nd 183).1 = _ from rfl) (ne157 ⟨a0, 0, w, 0, a, b, 4 * P t a, 0, a8⟩ hh)), rfl, rfl, rfl, good0, good0, h6⟩

set_option maxRecDepth 100000 in
theorem ax (n0 T W c a b L : ℕ) (h4 : Good T) (h5 : Good b) (h6 : Gs W) :
    Inv (f169 ⟨n0, T, W, c, a, b, 0, 0, L⟩) := by
  simp only [f169, f168, f167, f166, f165, f164, f149, f148, f147, f146, f144, f143, f142, f141, f140, f139, f138, f137, f136, f135, f134, f133, f132, f131, f130, f129, f128, f127, f126, f125, f124, f123, f122, f121, f120, f119, f118, f117, f116, f115, f114, f113, f112, f111, f110, f109, f108, f107, f106, f105, f104, f103, f102, f101, f100, f99, f98, f97, f96, f95, f94, f93, f92, f91, f90, f89, f88, f87, f86, f85, f84, f83, f82, f81, f80, f79, f78, f77, f76, f75, f74, f73, f72, f71, f70, f69, f68, f67, f66, f65, f63, f62, f58, f57, f48, f47, f46, fI, f51, f38, f41, f45, f61, f56, f20, f23, f59, f64, f145, f163, unP_P', Nat.zero_add]
  refine ⟨rfl, rfl, rfl, ?_, good0, ?_⟩
  · dsimp only
    split
    · exact good0
    · rename_i hn
      rw [not_or] at hn
      exact good_and (kpart _ _ _ hn.2 hn.1) (vac _ _ _ hn.2 hn.1)
  · exact Gs_P (r1 _ _) (Gs_P (r2 _ _ _) (Gs_P (r3 _ _ _) (Gs_P (r4 _ _ _) (Gs_P (r5 _ _ _)
      (Gs_P (r6 _ _) (Gs_P (r7 _ _ _) (Gs_P (r8 _ _ _ _) (Gs_P (good_gen _ h5) (Gs_P h4 h6)))))))))

theorem ok185 (m : S) (h1 : m.s1 = 0) (h2 : m.s2 = 0) (h4 : Good m.tw) (h5 : Good m.p2) (h6 : Gs m.ws) :
    Ok (.N 185) m := by
  rcases m with ⟨a0, t, w, c, a, b, a6, a7, a8⟩
  simp only at h1 h2 h4 h5 h6; subst h1; subst h2
  match c with
  | 0 =>
    exact Ok.cdr (show (nd 185).1 = _ from rfl) (show (nd 185).2 = _ from rfl) (car_b1 (show (nd 181).1 = _ from rfl) (sem_D0 3 _ rfl)) (ok184 _ ⟨rfl, rfl, rfl, h4, h5, h6⟩)
  | 1 =>
    have k1 := cdr_n (show (nd 179).1 = _ from rfl) (show (nd 179).2 = _ from rfl) (car_b1 (show (nd 178).1 = _ from rfl) (sem_D0 3 ⟨a0, t, w, 0, a, b, 0, 0, a8⟩ rfl)) (c46 _ rfl rfl).1
    have k2 := car_b1 (show (nd 185).1 = _ from rfl) (cdr_b 0 (show (nd 181).1 = _ from rfl) (show (nd 181).2 = _ from rfl) (sem_D 3 ⟨a0, t, w, 1, a, b, 0, 0, a8⟩ (by simp [S.get]))
      (cdr_b 0 (show (nd 180).1 = _ from rfl) (show (nd 180).2 = _ from rfl) k1 (sem_B 1 _)))
    refine ⟨_, _, .inl rfl, k2, rfl, rfl, rfl, ?_, h5, ?_⟩
    · simpa [f46, f45, f38] using h5
    · simpa [f46, f45, f38] using Gs_P h4 h6
  | 2 =>
    have hb : b ≠ 1 := fun h => ngood1 (h ▸ h5)
    have k1 := cdr_n (show (nd 174).1 = _ from rfl) (show (nd 174).2 = _ from rfl) (car_b1 (show (nd 172).1 = _ from rfl) (ne157 ⟨a0, t, w, 0, a, b, 1, 0, a8⟩ (Ne.symm hb)))
      (c173 _ rfl rfl).1
    have k2 := cdr_n (show (nd 176).1 = _ from rfl) (show (nd 176).2 = _ from rfl) (car_b1 (show (nd 171).1 = _ from rfl) (sem_D0 3 ⟨a0, t, w, 0, a, b, 0, 0, a8⟩ rfl))
      (cdr_n (show (nd 175).1 = _ from rfl) (show (nd 175).2 = _ from rfl) (sem_I 6 _) k1)
    have k3 := car_b1 (show (nd 179).1 = _ from rfl) (cdr_b 0 (show (nd 178).1 = _ from rfl) (show (nd 178).2 = _ from rfl) (sem_D 3 ⟨a0, t, w, 1, a, b, 0, 0, a8⟩ (by simp [S.get]))
      (cdr_b 0 (show (nd 177).1 = _ from rfl) (show (nd 177).2 = _ from rfl) k2 (sem_B 1 _)))
    have k4 := car_b1 (show (nd 185).1 = _ from rfl) (cdr_b 0 (show (nd 181).1 = _ from rfl) (show (nd 181).2 = _ from rfl) (sem_D 3 ⟨a0, t, w, 2, a, b, 0, 0, a8⟩ (by simp [S.get]))
      (cdr_b 0 (show (nd 180).1 = _ from rfl) (show (nd 180).2 = _ from rfl) k3 (sem_B 1 _)))
    refine ⟨_, _, .inl rfl, k4, rfl, rfl, rfl, h4, ?_, ?_⟩
    · simpa [f173] using Gs_hd h6
    · simpa [f173] using Gs_tl h6
  | c + 3 =>
    have k2 := car_b1 (show (nd 176).1 = _ from rfl) (cdr_b 0 (show (nd 171).1 = _ from rfl) (show (nd 171).2 = _ from rfl) (sem_D 3 ⟨a0, t, w, c + 1, a, b, 0, 0, a8⟩ (by simp [S.get]))
      (cdr_b 0 (show (nd 170).1 = _ from rfl) (show (nd 170).2 = _ from rfl) (t169 _ rfl rfl) (sem_B 1 _)))
    have k3 := car_b1 (show (nd 179).1 = _ from rfl) (cdr_b 0 (show (nd 178).1 = _ from rfl) (show (nd 178).2 = _ from rfl) (sem_D 3 ⟨a0, t, w, c + 2, a, b, 0, 0, a8⟩ (by simp [S.get]))
      (cdr_b 0 (show (nd 177).1 = _ from rfl) (show (nd 177).2 = _ from rfl) k2 (sem_B 1 _)))
    have k4 := car_b1 (show (nd 185).1 = _ from rfl) (cdr_b 0 (show (nd 181).1 = _ from rfl) (show (nd 181).2 = _ from rfl) (sem_D 3 ⟨a0, t, w, c + 3, a, b, 0, 0, a8⟩ (by simp [S.get]))
      (cdr_b 0 (show (nd 180).1 = _ from rfl) (show (nd 180).2 = _ from rfl) k3 (sem_B 1 _)))
    exact ⟨_, _, .inl rfl, k4, ax _ _ _ _ _ _ _ h4 h5 h6⟩

theorem ok188 (m : S) (h : Inv m) : Ok (.N 188) m := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  obtain ⟨x, y, h7⟩ := n7 m h1
  refine Ok.cdr (show (nd 188).1 = _ from rfl) (show (nd 188).2 = _ from rfl) h7 (Ok.cdr (show (nd 187).1 = _ from rfl) (show (nd 187).2 = _ from rfl) (c20 { m with np := x, pl := y } h1 h2).1 (Ok.cdr (show (nd 186).1 = _ from rfl) (show (nd 186).2 = _ from rfl) (c23 (f20 { m with np := x, pl := y }) h1 h2).1 ?_))
  exact ok185 _ h1 h2 h4 h5 h6

def Live (c : Cn) : Prop := ∃ c' m, Rt c c' ∧ St [] m c' ∧ Inv m
theorem live_step {c} (h : Live c) : ∃ d, stp c = some d ∧ Live d := by
  obtain ⟨c', m, h1, h2, h3⟩ := h
  rcases ReflTransGen.cases_head h1 with rfl | ⟨d, h4, h5⟩
  · obtain ⟨x, m', hx, h6, h7⟩ := ok188 m h3
    obtain ⟨c'', h8, h9⟩ := h6 [] W.root c h2
    have e : ex x [] = [] := by rcases hx with rfl | rfl <;> rfl
    rw [e] at h9
    obtain ⟨d, h10, h11⟩ := TransGen.head'_iff.1 h8
    exact ⟨d, h10, c'', m', h11, h9, h7⟩
  · exact ⟨d, h4, c', m, h5, h2, h3⟩
theorem live0 : Live (0, fun _ => 0) := by
  refine ⟨_, ⟨3, 0, 0, 0, 3, 0, 0, 0, 0⟩, boot, ⟨181, List.replicate 167 1, by simp, by simp, ?_⟩,
    rfl, rfl, rfl, good0, good0, Gs_0⟩
  rfl
theorem nohalt (k : ℕ) : ∃ d, (fun c => Option.bind c stp)^[k] (some (0, fun _ => 0)) = some d ∧ Live d := by
  induction k with
  | zero => exact ⟨_, rfl, live0⟩
  | succ k ih =>
    obtain ⟨d, h1, h2⟩ := ih
    obtain ⟨d', h3, h4⟩ := live_step h2
    exact ⟨d', by rw [Function.iterate_succ_apply', h1]; exact h3, h4⟩
theorem nohalt' (h : ∃ k : ℕ, (fun c => Option.bind c stp)^[k + 1] (some (0, fun _ => 0)) = none) : False := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨d, h1, _⟩ := nohalt (k + 1)
  rw [hk] at h1; cases h1

end K230
end T8

end OMA.P_Constant14_c14_upper_bound_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Constant14_c14_upper_bound_R1_H2_R1_H2_R1.H1 := by
  intro h
  exact (OMA.P_Constant14_c14_upper_bound_R1_H2_R1_H2_R1_H1.K230.nohalt' h).elim
