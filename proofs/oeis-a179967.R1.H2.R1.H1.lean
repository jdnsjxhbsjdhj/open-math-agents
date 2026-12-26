import OMAReductions.R_oeis_a179967_R1_H2_R1
import Mathlib

/-!
# Order-5 linear recurrence for A179967 (n ≥ 11)

For n = m + 6, partition {0, ..., 2n+8} into fixed boundary sets A₀ = {0..6} (class 0),
C₀ = {n+1..n+7} (class 2), B₀ = {2n+2..2n+8} (class 1), and m core pairs
(coreL k, coreR k) = (7 + k, n + 8 + k) for 0 ≤ k < m.
Deleting core pairs in reverse order k = m - 1, ..., 0 factors valid permutations of
Fin (2n + 9) into valid 21-vertex boundary words followed by m steps of (insert class 0
into non-class-2 slots, insert class 2 into class-0-only slots).
-/

namespace OMA.P_oeis_a179967_R1_H2_R1_H1

open OMA.S_oeis_a179967

/-! ### Part 1: The 5-state linear operator and its annihilating polynomial -/

def evalLZ (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℤ) (a b ab ea eb : ℕ) : ℤ :=
  (a : ℤ) * f (a + 1) b ab ea eb +
  (b : ℤ) * f a (b - 1) (ab + 2) ea eb +
  (ab : ℤ) * f (a + 1) b ab ea eb +
  (ea : ℤ) * f (a + 1) b ab ea eb +
  (eb : ℤ) * f a b (ab + 1) (ea + 1) (eb - 1)

def evalRZ (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℤ) (a b ab ea eb : ℕ) : ℤ :=
  (a : ℤ) * f (a - 1) b ab ea eb +
  (ea : ℤ) * f a b ab (ea - 1) eb

def opTZ (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℤ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℤ :=
  evalLZ (evalRZ f)

def f0Z (a b _ab _ea _eb : ℕ) : ℤ := if a = 0 ∧ b = 0 then 1 else 0

def f1Z (a b ab ea eb : ℕ) : ℤ :=
  if (a, b, ab, ea, eb) = (0, 0, 6, 1, 1) then 1 else
  if (a, b, ab, ea, eb) = (0, 1, 5, 1, 1) then 1 else
  if (a, b, ab, ea, eb) = (0, 1, 6, 1, 0) then 1 else
  if (a, b, ab, ea, eb) = (1, 0, 5, 1, 1) then 1 else
  if (a, b, ab, ea, eb) = (1, 0, 6, 0, 1) then 1 else
  if (a, b, ab, ea, eb) = (1, 1, 4, 0, 2) then 1 else
  if (a, b, ab, ea, eb) = (1, 1, 4, 1, 1) then 1 else
  if (a, b, ab, ea, eb) = (1, 1, 4, 2, 0) then 1 else
  if (a, b, ab, ea, eb) = (1, 1, 5, 0, 1) then 1 else
  if (a, b, ab, ea, eb) = (1, 1, 5, 1, 0) then 1 else
  if (a, b, ab, ea, eb) = (1, 1, 6, 0, 0) then 1 else
  if (a, b, ab, ea, eb) = (0, 1, 5, 2, 0) then 2 else
  if (a, b, ab, ea, eb) = (1, 0, 5, 0, 2) then 2 else
  0

def f2Z (a b ab ea eb : ℕ) : ℤ :=
  if (a, b, ab, ea, eb) = (0, 2, 4, 2, 0) then 4 else
  if (a, b, ab, ea, eb) = (1, 1, 4, 1, 1) then 4 else
  if (a, b, ab, ea, eb) = (1, 2, 3, 1, 1) then 4 else
  if (a, b, ab, ea, eb) = (1, 2, 4, 1, 0) then 4 else
  if (a, b, ab, ea, eb) = (2, 0, 4, 0, 2) then 4 else
  if (a, b, ab, ea, eb) = (2, 1, 3, 1, 1) then 4 else
  if (a, b, ab, ea, eb) = (2, 1, 4, 0, 1) then 4 else
  if (a, b, ab, ea, eb) = (2, 2, 2, 0, 2) then 4 else
  if (a, b, ab, ea, eb) = (2, 2, 2, 1, 1) then 4 else
  if (a, b, ab, ea, eb) = (2, 2, 2, 2, 0) then 4 else
  if (a, b, ab, ea, eb) = (2, 2, 3, 0, 1) then 4 else
  if (a, b, ab, ea, eb) = (2, 2, 3, 1, 0) then 4 else
  if (a, b, ab, ea, eb) = (2, 2, 4, 0, 0) then 4 else
  if (a, b, ab, ea, eb) = (1, 2, 3, 2, 0) then 8 else
  if (a, b, ab, ea, eb) = (2, 1, 3, 0, 2) then 8 else
  0

def f3Z (a b ab ea eb : ℕ) : ℤ :=
  if (a, b, ab, ea, eb) = (1, 3, 2, 2, 0) then 36 else
  if (a, b, ab, ea, eb) = (2, 2, 2, 1, 1) then 36 else
  if (a, b, ab, ea, eb) = (2, 3, 1, 1, 1) then 36 else
  if (a, b, ab, ea, eb) = (2, 3, 2, 1, 0) then 36 else
  if (a, b, ab, ea, eb) = (3, 1, 2, 0, 2) then 36 else
  if (a, b, ab, ea, eb) = (3, 2, 1, 1, 1) then 36 else
  if (a, b, ab, ea, eb) = (3, 2, 2, 0, 1) then 36 else
  if (a, b, ab, ea, eb) = (3, 3, 0, 0, 2) then 36 else
  if (a, b, ab, ea, eb) = (3, 3, 0, 1, 1) then 36 else
  if (a, b, ab, ea, eb) = (3, 3, 0, 2, 0) then 36 else
  if (a, b, ab, ea, eb) = (3, 3, 1, 0, 1) then 36 else
  if (a, b, ab, ea, eb) = (3, 3, 1, 1, 0) then 36 else
  if (a, b, ab, ea, eb) = (3, 3, 2, 0, 0) then 36 else
  if (a, b, ab, ea, eb) = (2, 3, 1, 2, 0) then 72 else
  if (a, b, ab, ea, eb) = (3, 2, 1, 0, 2) then 72 else
  0

def f4Z (a b ab ea eb : ℕ) : ℤ :=
  if (a, b, ab, ea, eb) = (2, 4, 0, 2, 0) then 576 else
  if (a, b, ab, ea, eb) = (3, 3, 0, 1, 1) then 576 else
  if (a, b, ab, ea, eb) = (3, 4, 0, 1, 0) then 576 else
  if (a, b, ab, ea, eb) = (4, 2, 0, 0, 2) then 576 else
  if (a, b, ab, ea, eb) = (4, 3, 0, 0, 1) then 576 else
  if (a, b, ab, ea, eb) = (4, 4, 0, 0, 0) then 576 else
  0

def allValidSts : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  (List.range 9).flatMap fun a =>
  (List.range (9 - a)).flatMap fun b =>
  (List.range 3).flatMap fun ea =>
  (List.range (3 - ea)).filterMap fun eb =>
    if a + b + ea + eb ≤ 8 then some (a, b, 8 - a - b - ea - eb, ea, eb) else none

lemma mem_allValidSts {a b ab ea eb : ℕ} (hS : a + b + ab + ea + eb = 8) (hE : ea + eb ≤ 2) :
    (a, b, ab, ea, eb) ∈ allValidSts := by
  simp only [allValidSts, List.mem_flatMap, List.mem_filterMap, List.mem_range]
  refine ⟨a, by omega, b, by omega, ea, by omega, eb, by omega, ?_⟩
  have h1 : a + b + ea + eb ≤ 8 := by omega
  have h2 : 8 - a - b - ea - eb = ab := by omega
  simp [h1, h2]

def checkStep (f g : ℕ → ℕ → ℕ → ℕ → ℕ → ℤ) (lam : ℤ) : Bool :=
  allValidSts.all fun s =>
    opTZ f s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2 - lam * f s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2 ==
      g s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2

lemma step1_ok : checkStep f0Z f1Z 8 = true := by decide
lemma step2_ok : checkStep f1Z f2Z 14 = true := by decide
lemma step3_ok : checkStep f2Z f3Z 18 = true := by decide
lemma step4_ok : checkStep f3Z f4Z 20 = true := by decide
lemma step5_ok : checkStep f4Z (fun _ _ _ _ _ => 0) 20 = true := by decide

lemma apply_checkStep {f g : ℕ → ℕ → ℕ → ℕ → ℕ → ℤ} {lam : ℤ} (h : checkStep f g lam = true)
    {a b ab ea eb : ℕ} (hS : a + b + ab + ea + eb = 8) (hE : ea + eb ≤ 2) :
    opTZ f a b ab ea eb - lam * f a b ab ea eb = g a b ab ea eb := by
  have hm := mem_allValidSts hS hE
  simp only [checkStep, List.all_eq_true, beq_iff_eq] at h
  exact h _ hm

lemma opTZ_add (f g : ℕ → ℕ → ℕ → ℕ → ℕ → ℤ) (a b ab ea eb : ℕ) :
    opTZ (fun x1 x2 x3 x4 x5 => f x1 x2 x3 x4 x5 + g x1 x2 x3 x4 x5) a b ab ea eb =
      opTZ f a b ab ea eb + opTZ g a b ab ea eb := by
  simp only [opTZ, evalLZ, evalRZ]; ring

lemma opTZ_sub (f g : ℕ → ℕ → ℕ → ℕ → ℕ → ℤ) (a b ab ea eb : ℕ) :
    opTZ (fun x1 x2 x3 x4 x5 => f x1 x2 x3 x4 x5 - g x1 x2 x3 x4 x5) a b ab ea eb =
      opTZ f a b ab ea eb - opTZ g a b ab ea eb := by
  simp only [opTZ, evalLZ, evalRZ]; ring

lemma opTZ_mul (c : ℤ) (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℤ) (a b ab ea eb : ℕ) :
    opTZ (fun x1 x2 x3 x4 x5 => c * f x1 x2 x3 x4 x5) a b ab ea eb =
      c * opTZ f a b ab ea eb := by
  simp only [opTZ, evalLZ, evalRZ]; ring

lemma opTZ_zero (a b ab ea eb : ℕ) :
    opTZ (fun _ _ _ _ _ => 0) a b ab ea eb = 0 := by
  simp [opTZ, evalLZ, evalRZ]

lemma opTZ_congr {f g : ℕ → ℕ → ℕ → ℕ → ℕ → ℤ}
    (h : ∀ a b ab ea eb, a + b + ab + ea + eb = 8 → ea + eb ≤ 2 →
      f a b ab ea eb = g a b ab ea eb)
    {a b ab ea eb : ℕ} (hS : a + b + ab + ea + eb = 8) (hE : ea + eb ≤ 2) :
    opTZ f a b ab ea eb = opTZ g a b ab ea eb := by
  simp only [opTZ, evalLZ, evalRZ, Nat.add_sub_cancel]
  have c1 : f a b ab ea eb = g a b ab ea eb := h _ _ _ _ _ hS hE
  have c2 : (ea : ℤ) * f (a + 1) b ab (ea - 1) eb = (ea : ℤ) * g (a + 1) b ab (ea - 1) eb := by
    by_cases he : ea = 0
    · simp [he]
    · rw [h _ _ _ _ _ (by omega) (by omega)]
  have c3 : (b : ℤ) * ((a : ℤ) * f (a - 1) (b - 1) (ab + 2) ea eb) =
      (b : ℤ) * ((a : ℤ) * g (a - 1) (b - 1) (ab + 2) ea eb) := by
    by_cases hb : b = 0
    · simp [hb]
    · by_cases ha : a = 0
      · simp [ha]
      · rw [h _ _ _ _ _ (by omega) (by omega)]
  have c4 : (b : ℤ) * ((ea : ℤ) * f a (b - 1) (ab + 2) (ea - 1) eb) =
      (b : ℤ) * ((ea : ℤ) * g a (b - 1) (ab + 2) (ea - 1) eb) := by
    by_cases hb : b = 0
    · simp [hb]
    · by_cases he : ea = 0
      · simp [he]
      · rw [h _ _ _ _ _ (by omega) (by omega)]
  have c5 : (eb : ℤ) * ((a : ℤ) * f (a - 1) b (ab + 1) (ea + 1) (eb - 1)) =
      (eb : ℤ) * ((a : ℤ) * g (a - 1) b (ab + 1) (ea + 1) (eb - 1)) := by
    by_cases heb : eb = 0
    · simp [heb]
    · by_cases ha : a = 0
      · simp [ha]
      · rw [h _ _ _ _ _ (by omega) (by omega)]
  have c6 : (eb : ℤ) * (((ea + 1 : ℕ) : ℤ) * f a b (ab + 1) ea (eb - 1)) =
      (eb : ℤ) * (((ea + 1 : ℕ) : ℤ) * g a b (ab + 1) ea (eb - 1)) := by
    by_cases heb : eb = 0
    · simp [heb]
    · rw [h _ _ _ _ _ (by omega) (by omega)]
  push_cast at c6 ⊢
  simp only [mul_add, c1, c2, c3, c4, c5, c6]

def FZ : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℤ
  | 0 => f0Z
  | m + 1 => opTZ (FZ m)

lemma step_rec_Z (m : ℕ) :
    ∀ a b ab ea eb, a + b + ab + ea + eb = 8 → ea + eb ≤ 2 →
      FZ (m + 5) a b ab ea eb - 80 * FZ (m + 4) a b ab ea eb + 2508 * FZ (m + 3) a b ab ea eb
        - 38336 * FZ (m + 2) a b ab ea eb + 283840 * FZ (m + 1) a b ab ea eb
        - 806400 * FZ m a b ab ea eb = 0 := by
  induction m with
  | zero =>
    intro a b ab ea eb hS hE
    have h1 : ∀ x1 x2 x3 x4 x5, x1 + x2 + x3 + x4 + x5 = 8 → x4 + x5 ≤ 2 →
        FZ 1 x1 x2 x3 x4 x5 - 8 * FZ 0 x1 x2 x3 x4 x5 = f1Z x1 x2 x3 x4 x5 :=
      fun _ _ _ _ _ hs he => apply_checkStep step1_ok hs he
    have h2 : ∀ x1 x2 x3 x4 x5, x1 + x2 + x3 + x4 + x5 = 8 → x4 + x5 ≤ 2 →
        FZ 2 x1 x2 x3 x4 x5 - 22 * FZ 1 x1 x2 x3 x4 x5 + 112 * FZ 0 x1 x2 x3 x4 x5 =
          f2Z x1 x2 x3 x4 x5 := by
      intro x1 x2 x3 x4 x5 hs he
      have e := opTZ_congr h1 hs he
      rw [opTZ_sub, opTZ_mul] at e
      have s2 := apply_checkStep step2_ok hs he
      have t1 := h1 x1 x2 x3 x4 x5 hs he
      simp only [FZ] at e t1 ⊢
      linarith
    have h3 : ∀ x1 x2 x3 x4 x5, x1 + x2 + x3 + x4 + x5 = 8 → x4 + x5 ≤ 2 →
        FZ 3 x1 x2 x3 x4 x5 - 40 * FZ 2 x1 x2 x3 x4 x5 + 508 * FZ 1 x1 x2 x3 x4 x5
          - 2016 * FZ 0 x1 x2 x3 x4 x5 = f3Z x1 x2 x3 x4 x5 := by
      intro x1 x2 x3 x4 x5 hs he
      have e := opTZ_congr h2 hs he
      simp only [opTZ_add, opTZ_sub, opTZ_mul] at e
      have s3 := apply_checkStep step3_ok hs he
      have t2 := h2 x1 x2 x3 x4 x5 hs he
      simp only [FZ] at e t2 ⊢
      linarith
    have h4 : ∀ x1 x2 x3 x4 x5, x1 + x2 + x3 + x4 + x5 = 8 → x4 + x5 ≤ 2 →
        FZ 4 x1 x2 x3 x4 x5 - 60 * FZ 3 x1 x2 x3 x4 x5 + 1308 * FZ 2 x1 x2 x3 x4 x5
          - 12176 * FZ 1 x1 x2 x3 x4 x5 + 40320 * FZ 0 x1 x2 x3 x4 x5 = f4Z x1 x2 x3 x4 x5 := by
      intro x1 x2 x3 x4 x5 hs he
      have e := opTZ_congr h3 hs he
      simp only [opTZ_add, opTZ_sub, opTZ_mul] at e
      have s4 := apply_checkStep step4_ok hs he
      have t3 := h3 x1 x2 x3 x4 x5 hs he
      simp only [FZ] at e t3 ⊢
      linarith
    have e := opTZ_congr h4 hS hE
    simp only [opTZ_add, opTZ_sub, opTZ_mul] at e
    have s5 := apply_checkStep step5_ok hS hE
    have t4 := h4 a b ab ea eb hS hE
    simp only [FZ] at e t4 ⊢
    linarith
  | succ m ih =>
    intro a b ab ea eb hS hE
    have e := opTZ_congr (f := fun x1 x2 x3 x4 x5 =>
      FZ (m + 5) x1 x2 x3 x4 x5 - 80 * FZ (m + 4) x1 x2 x3 x4 x5 + 2508 * FZ (m + 3) x1 x2 x3 x4 x5
        - 38336 * FZ (m + 2) x1 x2 x3 x4 x5 + 283840 * FZ (m + 1) x1 x2 x3 x4 x5
        - 806400 * FZ m x1 x2 x3 x4 x5)
      (g := fun _ _ _ _ _ => 0) ih hS hE
    simp only [opTZ_add, opTZ_sub, opTZ_mul, opTZ_zero] at e
    exact e

/-! ### Part 2: 3-class word counts and insertion operator -/

def cAA : List (Fin 3) → ℕ
  | 0 :: 0 :: rest => 1 + cAA (0 :: rest)
  | _ :: rest => cAA rest
  | [] => 0

def cBB : List (Fin 3) → ℕ
  | 1 :: 1 :: rest => 1 + cBB (1 :: rest)
  | _ :: rest => cBB rest
  | [] => 0

def cAB : List (Fin 3) → ℕ
  | 0 :: 1 :: rest => 1 + cAB (1 :: rest)
  | 1 :: 0 :: rest => 1 + cAB (0 :: rest)
  | _ :: rest => cAB rest
  | [] => 0

def cCC : List (Fin 3) → Bool
  | 2 :: 2 :: _ => true
  | _ :: rest => cCC rest
  | [] => false

def cAC : List (Fin 3) → ℕ
  | 0 :: 2 :: rest => 1 + cAC (2 :: rest)
  | 2 :: 0 :: rest => 1 + cAC (0 :: rest)
  | _ :: rest => cAC rest
  | [] => 0

def cBC : List (Fin 3) → ℕ
  | 1 :: 2 :: rest => 1 + cBC (2 :: rest)
  | 2 :: 1 :: rest => 1 + cBC (1 :: rest)
  | _ :: rest => cBC rest
  | [] => 0

def eHead (c : Fin 3) : List (Fin 3) → ℕ
  | x :: _ => if x = c then 1 else 0
  | [] => 0

def eLast (c : Fin 3) (s : List (Fin 3)) : ℕ :=
  match s.getLast? with
  | some x => if x = c then 1 else 0
  | none => 0

def cEA (s : List (Fin 3)) : ℕ := eHead 0 s + eLast 0 s
def cEB (s : List (Fin 3)) : ℕ := eHead 1 s + eLast 1 s
def cEC (s : List (Fin 3)) : ℕ := eHead 2 s + eLast 2 s

lemma side_count_aux (s : List (Fin 3)) (hcc : cCC s = false) :
    2 * cAA s + cAB s + cAC s + cEA s = 2 * s.count 0 ∧
    2 * cBB s + cAB s + cBC s + cEB s = 2 * s.count 1 ∧
    cAC s + cBC s + cEC s = 2 * s.count 2 := by
  induction s with
  | nil => simp [cAA, cBB, cAB, cAC, cBC, cEA, cEB, cEC, eHead, eLast]
  | cons x rest ih =>
    cases rest with
    | nil =>
      fin_cases x <;> simp [cAA, cBB, cAB, cAC, cBC, cEA, cEB, cEC, eHead, eLast]
    | cons y ys =>
      have hcc' : cCC (y :: ys) = false := by
        fin_cases x <;> fin_cases y <;> simp [cCC] at hcc ⊢ <;> exact hcc
      obtain ⟨i0, i1, i2⟩ := ih hcc'
      have hne : ¬ (x = 2 ∧ y = 2) := by
        rintro ⟨rfl, rfl⟩; simp [cCC] at hcc
      fin_cases x <;> fin_cases y <;>
        simp [cAA, cBB, cAB, cAC, cBC, cEA, cEB, cEC, eHead, eLast, List.getLast?_cons_cons]
          at i0 i1 i2 hne ⊢ <;>
        omega

lemma sum_eq_eight (s : List (Fin 3)) (h0 : s.count 0 = 7) (h1 : s.count 1 = 7)
    (h2 : s.count 2 = 7) (hcc : cCC s = false) :
    cAA s + cBB s + cAB s + cEA s + cEB s = 8 ∧ cEA s + cEB s ≤ 2 := by
  obtain ⟨e0, e1, e2⟩ := side_count_aux s hcc
  have hends : cEA s + cEB s + cEC s = 2 := by
    cases s with
    | nil => simp at h0
    | cons x rest =>
      have hg : ∃ z, (x :: rest).getLast? = some z :=
        ⟨(x :: rest).getLast (by simp), List.getLast?_eq_some_getLast (by simp)⟩
      obtain ⟨z, hz⟩ := hg
      simp only [cEA, cEB, cEC, eHead, eLast, hz]
      fin_cases x <;> fin_cases z <;> simp
  omega

def sumR_inner (f : List (Fin 3) → ℤ) : List (Fin 3) → ℤ
  | [] => 0
  | [x] => if x = 0 then f [x, 2] else 0
  | x :: y :: rest =>
    (if x = 0 ∧ y = 0 then f (x :: 2 :: y :: rest) else 0) +
    sumR_inner (fun t => f (x :: t)) (y :: rest)

def sumR_all (f : List (Fin 3) → ℤ) : List (Fin 3) → ℤ
  | [] => f [2]
  | x :: rest => (if x = 0 then f (2 :: x :: rest) else 0) + sumR_inner f (x :: rest)

def sumL_inner (f : List (Fin 3) → ℤ) : List (Fin 3) → ℤ
  | [] => 0
  | [x] => if x ≠ 2 then f [x, 0] else 0
  | x :: y :: rest =>
    (if x ≠ 2 ∧ y ≠ 2 then f (x :: 0 :: y :: rest) else 0) +
    sumL_inner (fun t => f (x :: t)) (y :: rest)

def sumL_all (f : List (Fin 3) → ℤ) : List (Fin 3) → ℤ
  | [] => f [0]
  | x :: rest => (if x ≠ 2 then f (0 :: x :: rest) else 0) + sumL_inner f (x :: rest)

lemma sumR_inner_congr (h1 h2 : List (Fin 3) → ℤ) (l : List (Fin 3))
    (hfg : ∀ t, t.head? = l.head? → h1 t = h2 t) :
    sumR_inner h1 l = sumR_inner h2 l := by
  induction l generalizing h1 h2 with
  | nil => simp [sumR_inner]
  | cons u us ih =>
    cases us with
    | nil =>
      simp only [sumR_inner]
      split_ifs
      · exact hfg [u, 2] rfl
      · rfl
    | cons v vs =>
      simp only [sumR_inner]
      congr 1
      · split_ifs
        · exact hfg (u :: 2 :: v :: vs) rfl
        · rfl
      · exact ih _ _ (fun t _ => hfg (u :: t) rfl)

lemma sumL_inner_congr (h1 h2 : List (Fin 3) → ℤ) (l : List (Fin 3))
    (hfg : ∀ t, t.head? = l.head? → h1 t = h2 t) :
    sumL_inner h1 l = sumL_inner h2 l := by
  induction l generalizing h1 h2 with
  | nil => simp [sumL_inner]
  | cons u us ih =>
    cases us with
    | nil =>
      simp only [sumL_inner]
      split_ifs
      · exact hfg [u, 0] rfl
      · rfl
    | cons v vs =>
      simp only [sumL_inner]
      congr 1
      · split_ifs
        · exact hfg (u :: 0 :: v :: vs) rfl
        · rfl
      · exact ih _ _ (fun t _ => hfg (u :: t) rfl)

lemma step_cons_cAA (x y : Fin 3) (ys : List (Fin 3)) :
    cAA (x :: y :: ys) = (if x = 0 ∧ y = 0 then 1 else 0) + cAA (y :: ys) := by
  fin_cases x <;> fin_cases y <;> simp [cAA]

lemma step_cons_cBB (x y : Fin 3) (ys : List (Fin 3)) :
    cBB (x :: y :: ys) = (if x = 1 ∧ y = 1 then 1 else 0) + cBB (y :: ys) := by
  fin_cases x <;> fin_cases y <;> simp [cBB]

lemma step_cons_cAB (x y : Fin 3) (ys : List (Fin 3)) :
    cAB (x :: y :: ys) = (if (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) then 1 else 0) + cAB (y :: ys) := by
  fin_cases x <;> fin_cases y <;> simp [cAB]

lemma step_cons_eLast (c x y : Fin 3) (ys : List (Fin 3)) :
    eLast c (x :: y :: ys) = eLast c (y :: ys) := by
  simp [eLast, List.getLast?_cons_cons]

lemma sumR_inner_eval (g : ℕ → ℕ → ℕ → ℕ → ℕ → ℤ) :
    ∀ (s : List (Fin 3)) (a0 b0 ab0 ea0 eb0 : ℕ), s ≠ [] →
      sumR_inner (fun t => g (a0 + cAA t) (b0 + cBB t) (ab0 + cAB t) (ea0 + eLast 0 t) (eb0 + eLast 1 t)) s =
        (cAA s : ℤ) * g (a0 + cAA s - 1) (b0 + cBB s) (ab0 + cAB s) (ea0 + eLast 0 s) (eb0 + eLast 1 s) +
        (eLast 0 s : ℤ) * g (a0 + cAA s) (b0 + cBB s) (ab0 + cAB s) (ea0 + eLast 0 s - 1) (eb0 + eLast 1 s) := by
  intro s
  induction s with
  | nil => intro _ _ _ _ _ h; exact absurd rfl h
  | cons x rest ih =>
    intro a0 b0 ab0 ea0 eb0 _
    cases rest with
    | nil =>
      fin_cases x <;> simp [sumR_inner, cAA, cBB, cAB, eLast, List.getLast?_singleton]
    | cons y ys =>
      simp only [sumR_inner]
      let da := if x = 0 ∧ y = 0 then 1 else 0
      let db := if x = 1 ∧ y = 1 then 1 else 0
      let dab := if (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) then 1 else 0
      have hcongr := sumR_inner_congr
        (fun t => g (a0 + cAA (x :: t)) (b0 + cBB (x :: t)) (ab0 + cAB (x :: t))
          (ea0 + eLast 0 (x :: t)) (eb0 + eLast 1 (x :: t)))
        (fun t => g ((a0 + da) + cAA t) ((b0 + db) + cBB t) ((ab0 + dab) + cAB t)
          (ea0 + eLast 0 t) (eb0 + eLast 1 t))
        (y :: ys)
        (by
          intro t ht
          cases t with
          | nil => simp at ht
          | cons z zs =>
            simp only [List.head?_cons, Option.some.injEq] at ht
            subst ht
            rw [step_cons_cAA, step_cons_cBB, step_cons_cAB, step_cons_eLast, step_cons_eLast]
            simp only [da, db, dab, add_assoc])
      rw [hcongr, ih (a0 + da) (b0 + db) (ab0 + dab) ea0 eb0 (by simp)]
      rw [step_cons_cAA x y ys, step_cons_cBB x y ys, step_cons_cAB x y ys,
        step_cons_eLast 0 x y ys, step_cons_eLast 1 x y ys]
      have ha_eq : (a0 + da) + cAA (y :: ys) = a0 + (da + cAA (y :: ys)) := by omega
      have hb_eq : (b0 + db) + cBB (y :: ys) = b0 + (db + cBB (y :: ys)) := by omega
      have hab_eq : (ab0 + dab) + cAB (y :: ys) = ab0 + (dab + cAB (y :: ys)) := by omega
      rw [ha_eq, hb_eq, hab_eq]
      fin_cases x <;> fin_cases y <;> (
        simp [da, db, dab, cAA, cBB, cAB, step_cons_eLast]
        try simp only [show ∀ p q : ℕ, p + 1 + q - 1 = p + q from fun _ _ => by omega,
                       show ∀ p q : ℕ, 1 + p + q - 1 = p + q from fun _ _ => by omega,
                       show ∀ p q : ℕ, p + (1 + q) - 1 = p + q from fun _ _ => by omega,
                       show ∀ p q : ℕ, 1 + (p + q) - 1 = p + q from fun _ _ => by omega,
                       show ∀ p q : ℕ, p + (q + 1) - 1 = p + q from fun _ _ => by omega]
        try simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]
        try ring)

lemma sumR_all_eval (g : ℕ → ℕ → ℕ → ℕ → ℕ → ℤ) (s : List (Fin 3)) (hs : s ≠ []) :
    sumR_all (fun t => g (cAA t) (cBB t) (cAB t) (cEA t) (cEB t)) s =
      evalRZ g (cAA s) (cBB s) (cAB s) (cEA s) (cEB s) := by
  cases s with
  | nil => exact absurd rfl hs
  | cons x rest =>
    simp only [sumR_all, evalRZ]
    have hcongr := sumR_inner_congr
      (fun t => g (cAA t) (cBB t) (cAB t) (cEA t) (cEB t))
      (fun t => g (0 + cAA t) (0 + cBB t) (0 + cAB t)
        (eHead 0 (x :: rest) + eLast 0 t) (eHead 1 (x :: rest) + eLast 1 t))
      (x :: rest)
      (by
        intro t ht
        cases t with
        | nil => simp at ht
        | cons z zs =>
          simp only [List.head?_cons, Option.some.injEq] at ht
          subst ht
          simp [cEA, cEB, eHead])
    rw [hcongr, sumR_inner_eval g (x :: rest) 0 0 0 (eHead 0 (x :: rest)) (eHead 1 (x :: rest)) (by simp)]
    fin_cases x <;> simp [cEA, cEB, eHead, eLast, cAA, cBB, cAB, List.getLast?_cons_cons] <;> ring_nf

lemma sumL_inner_eval (g : ℕ → ℕ → ℕ → ℕ → ℕ → ℤ) :
    ∀ (s : List (Fin 3)), s ≠ [] →
      ∀ (a0 b0 ab0 ea0 eb0 : ℕ),
      sumL_inner (fun t => g (a0 + cAA t) (b0 + cBB t) (ab0 + cAB t) (ea0 + eLast 0 t) (eb0 + eLast 1 t)) s =
        (cAA s : ℤ) * g (a0 + cAA s + 1) (b0 + cBB s) (ab0 + cAB s) (ea0 + eLast 0 s) (eb0 + eLast 1 s) +
        (cBB s : ℤ) * g (a0 + cAA s) (b0 + cBB s - 1) (ab0 + cAB s + 2) (ea0 + eLast 0 s) (eb0 + eLast 1 s) +
        (cAB s : ℤ) * g (a0 + cAA s + 1) (b0 + cBB s) (ab0 + cAB s) (ea0 + eLast 0 s) (eb0 + eLast 1 s) +
        (eLast 0 s : ℤ) * g (a0 + cAA s + 1) (b0 + cBB s) (ab0 + cAB s) (ea0 + eLast 0 s) (eb0 + eLast 1 s) +
        (eLast 1 s : ℤ) * g (a0 + cAA s) (b0 + cBB s) (ab0 + cAB s + 1) (ea0 + eLast 0 s + 1) (eb0 + eLast 1 s - 1) := by
  intro s
  induction s with
  | nil => intro h; exact absurd rfl h
  | cons x rest ih =>
    intro _ a0 b0 ab0 ea0 eb0
    cases rest with
    | nil =>
      fin_cases x <;> simp [sumL_inner, cAA, cBB, cAB, eLast, List.getLast?_singleton, add_assoc]
    | cons y ys =>
      simp only [sumL_inner]
      let da := if x = 0 ∧ y = 0 then 1 else 0
      let db := if x = 1 ∧ y = 1 then 1 else 0
      let dab := if (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) then 1 else 0
      have hcongr := sumL_inner_congr
        (fun t => g (a0 + cAA (x :: t)) (b0 + cBB (x :: t)) (ab0 + cAB (x :: t))
          (ea0 + eLast 0 (x :: t)) (eb0 + eLast 1 (x :: t)))
        (fun t => g ((a0 + da) + cAA t) ((b0 + db) + cBB t) ((ab0 + dab) + cAB t)
          (ea0 + eLast 0 t) (eb0 + eLast 1 t))
        (y :: ys)
        (by
          intro t ht
          cases t with
          | nil => simp at ht
          | cons z zs =>
            simp only [List.head?_cons, Option.some.injEq] at ht
            subst ht
            rw [step_cons_cAA, step_cons_cBB, step_cons_cAB, step_cons_eLast, step_cons_eLast]
            simp only [da, db, dab, add_assoc])
      rw [hcongr, ih (by simp) (a0 + da) (b0 + db) (ab0 + dab) ea0 eb0]
      rw [step_cons_cAA x y ys, step_cons_cBB x y ys, step_cons_cAB x y ys,
        step_cons_eLast 0 x y ys, step_cons_eLast 1 x y ys]
      have ha_eq : (a0 + da) + cAA (y :: ys) = a0 + (da + cAA (y :: ys)) := by omega
      have hb_eq : (b0 + db) + cBB (y :: ys) = b0 + (db + cBB (y :: ys)) := by omega
      have hab_eq : (ab0 + dab) + cAB (y :: ys) = ab0 + (dab + cAB (y :: ys)) := by omega
      rw [ha_eq, hb_eq, hab_eq]
      fin_cases x <;> fin_cases y <;> (
        simp [da, db, dab, cAA, cBB, cAB, step_cons_eLast]
        try simp only [show ∀ p q : ℕ, p + 1 + q - 1 = p + q from fun _ _ => by omega,
                       show ∀ p q : ℕ, 1 + p + q - 1 = p + q from fun _ _ => by omega,
                       show ∀ p q : ℕ, p + (1 + q) - 1 = p + q from fun _ _ => by omega,
                       show ∀ p q : ℕ, 1 + (p + q) - 1 = p + q from fun _ _ => by omega,
                       show ∀ p q : ℕ, p + (q + 1) - 1 = p + q from fun _ _ => by omega]
        try simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]
        try ring)

lemma sumL_all_eval (g : ℕ → ℕ → ℕ → ℕ → ℕ → ℤ) (s : List (Fin 3)) (hs : s ≠ []) :
    sumL_all (fun t => g (cAA t) (cBB t) (cAB t) (cEA t) (cEB t)) s =
      evalLZ g (cAA s) (cBB s) (cAB s) (cEA s) (cEB s) := by
  cases s with
  | nil => exact absurd rfl hs
  | cons x rest =>
    simp only [sumL_all, evalLZ]
    have hcongr := sumL_inner_congr
      (fun t => g (cAA t) (cBB t) (cAB t) (cEA t) (cEB t))
      (fun t => g (0 + cAA t) (0 + cBB t) (0 + cAB t)
        (eHead 0 (x :: rest) + eLast 0 t) (eHead 1 (x :: rest) + eLast 1 t))
      (x :: rest)
      (by
        intro t ht
        cases t with
        | nil => simp at ht
        | cons z zs =>
          simp only [List.head?_cons, Option.some.injEq] at ht
          subst ht
          simp [cEA, cEB, eHead])
    rw [hcongr, sumL_inner_eval g (x :: rest) (by simp)]
    fin_cases x <;> simp [cEA, cEB, eHead, eLast, cAA, cBB, cAB] <;> ring_nf

def countG : ℕ → List (Fin 3) → ℤ
  | 0, s => f0Z (cAA s) (cBB s) (cAB s) (cEA s) (cEB s)
  | m + 1, s => sumL_all (sumR_all (countG m)) s

lemma countG_eq_FZ (m : ℕ) : ∀ s : List (Fin 3), s ≠ [] →
    countG m s = FZ m (cAA s) (cBB s) (cAB s) (cEA s) (cEB s) := by
  induction m with
  | zero => intro s _; rfl
  | succ m ih =>
    intro s hs
    simp only [countG, FZ, opTZ]
    have hr : ∀ t : List (Fin 3), t ≠ [] →
        sumR_all (countG m) t = evalRZ (FZ m) (cAA t) (cBB t) (cAB t) (cEA t) (cEB t) := by
      intro t hne
      have e1 : sumR_all (countG m) t =
          sumR_all (fun u => FZ m (cAA u) (cBB u) (cAB u) (cEA u) (cEB u)) t := by
        cases t with
        | nil => exact absurd rfl hne
        | cons u us =>
          simp only [sumR_all]
          congr 1
          · split_ifs
            · exact ih _ (by simp)
            · rfl
          · apply sumR_inner_congr
            intro w hw
            exact ih w (by intro h; rw [h] at hw; simp at hw)
      rw [e1, sumR_all_eval (FZ m) t hne]
    have h1 : sumL_all (sumR_all (countG m)) s =
        sumL_all (fun t => evalRZ (FZ m) (cAA t) (cBB t) (cAB t) (cEA t) (cEB t)) s := by
      cases s with
      | nil => exact absurd rfl hs
      | cons x rest =>
        simp only [sumL_all]
        congr 1
        · split_ifs
          · exact hr (0 :: x :: rest) (by simp)
          · rfl
        · apply sumL_inner_congr
          intro t ht
          exact hr t (by intro h; rw [h] at ht; simp at ht)
    rw [h1, sumL_all_eval (evalRZ (FZ m)) s hs]

/-! ### Part 3: Reverse-deletion bijection from permutations to countG -/

def clsM (m x : ℕ) : Fin 3 :=
  if x < m + 7 then 0 else if x < 2 * m + 14 then 2 else 1

def adjOkN (n : ℕ) : List ℕ → Bool
  | x :: y :: rest => decide (x + n < y ∨ y + n < x) && adjOkN n (y :: rest)
  | _ => true

def chainOkM (m : ℕ) : List ℕ → Bool
  | x :: y :: rest =>
    ((clsM m x != 2 && clsM m y != 2) || decide (x + (m + 6) < y ∨ y + (m + 6) < x)) &&
      chainOkM m (y :: rest)
  | _ => true

def stageSet (m k : ℕ) (x : ℕ) : Bool :=
  decide (x < 7 + k ∨ (m + 7 ≤ x ∧ x < m + 14 + k) ∨ (2 * m + 14 ≤ x ∧ x < 2 * m + 21))

lemma stageSet_m (m x : ℕ) (hx : x < 2 * m + 21) : stageSet m m x = true := by
  simp only [stageSet, decide_eq_true_eq]; omega

lemma stageSet_succ_iff (m k x : ℕ) (hk : k < m) :
    stageSet m (k + 1) x = true ↔ stageSet m k x = true ∨ x = 7 + k ∨ x = m + 14 + k := by
  simp only [stageSet, decide_eq_true_eq]; omega

def insL_inner (c : ℕ → Fin 3) (x : ℕ) : List ℕ → List (List ℕ)
  | [] => []
  | [u] => if c u != 2 then [[u, x]] else []
  | u :: v :: rest =>
    (if c u != 2 && c v != 2 then [u :: x :: v :: rest] else []) ++
    (insL_inner c x (v :: rest)).map (u :: ·)

def insL_all (c : ℕ → Fin 3) (x : ℕ) : List ℕ → List (List ℕ)
  | [] => [[x]]
  | u :: rest =>
    (if c u != 2 then [x :: u :: rest] else []) ++
    (insL_inner c x (u :: rest))

def insR_inner (c : ℕ → Fin 3) (x : ℕ) : List ℕ → List (List ℕ)
  | [] => []
  | [u] => if c u == 0 then [[u, x]] else []
  | u :: v :: rest =>
    (if c u == 0 && c v == 0 then [u :: x :: v :: rest] else []) ++
    (insR_inner c x (v :: rest)).map (u :: ·)

def insR_all (c : ℕ → Fin 3) (x : ℕ) : List ℕ → List (List ℕ)
  | [] => [[x]]
  | u :: rest =>
    (if c u == 0 then [x :: u :: rest] else []) ++
    (insR_inner c x (u :: rest))

lemma insL_inner_sum (c : ℕ → Fin 3) (x : ℕ) (hx : c x = 0) (g : List (Fin 3) → ℤ) :
    ∀ l : List ℕ,
      ((insL_inner c x l).map (fun t => g (t.map c))).sum =
        sumL_inner g (l.map c) := by
  intro l
  induction l generalizing g with
  | nil => simp [insL_inner, sumL_inner]
  | cons u rest ih =>
    cases rest with
    | nil =>
      simp only [insL_inner, sumL_inner, List.map_cons, List.map_nil]
      by_cases hcu : c u = 2 <;> simp [hcu, hx]
    | cons v vs =>
      simp only [insL_inner, sumL_inner, List.map_append, List.sum_append, List.map_map,
        List.map_cons]
      have h1 : ((if (c u != 2 && c v != 2) = true then [u :: x :: v :: vs] else []).map
          (fun t => g (t.map c))).sum =
          if c u ≠ 2 ∧ c v ≠ 2 then g (c u :: 0 :: c v :: vs.map c) else 0 := by
        by_cases hcu : c u = 2 <;> by_cases hcv : c v = 2 <;> simp [hcu, hcv, hx]
      rw [h1]
      congr 1
      have h2 := ih (fun t => g (c u :: t))
      simpa [Function.comp_def] using h2

lemma insL_all_sum (c : ℕ → Fin 3) (x : ℕ) (hx : c x = 0) (g : List (Fin 3) → ℤ) (l : List ℕ) :
    ((insL_all c x l).map (fun t => g (t.map c))).sum = sumL_all g (l.map c) := by
  cases l with
  | nil => simp [insL_all, sumL_all, hx]
  | cons u rest =>
    simp only [insL_all, sumL_all, List.map_append, List.sum_append, List.map_cons]
    have h1 : ((if (c u != 2) = true then [x :: u :: rest] else []).map
        (fun t => g (t.map c))).sum =
        if c u ≠ 2 then g (0 :: c u :: rest.map c) else 0 := by
      by_cases hcu : c u = 2 <;> simp [hcu, hx]
    rw [h1, insL_inner_sum c x hx g (u :: rest)]
    simp

lemma insR_inner_sum (c : ℕ → Fin 3) (x : ℕ) (hx : c x = 2) (g : List (Fin 3) → ℤ) :
    ∀ l : List ℕ,
      ((insR_inner c x l).map (fun t => g (t.map c))).sum =
        sumR_inner g (l.map c) := by
  intro l
  induction l generalizing g with
  | nil => simp [insR_inner, sumR_inner]
  | cons u rest ih =>
    cases rest with
    | nil =>
      simp only [insR_inner, sumR_inner, List.map_cons, List.map_nil]
      by_cases hcu : c u = 0 <;> simp [hcu, hx]
    | cons v vs =>
      simp only [insR_inner, sumR_inner, List.map_append, List.sum_append, List.map_map,
        List.map_cons]
      have h1 : ((if (c u == 0 && c v == 0) = true then [u :: x :: v :: vs] else []).map
          (fun t => g (t.map c))).sum =
          if c u = 0 ∧ c v = 0 then g (c u :: 2 :: c v :: vs.map c) else 0 := by
        by_cases hcu : c u = 0 <;> by_cases hcv : c v = 0 <;> simp [hcu, hcv, hx]
      rw [h1]
      congr 1
      have h2 := ih (fun t => g (c u :: t))
      simpa [Function.comp_def] using h2

lemma insR_all_sum (c : ℕ → Fin 3) (x : ℕ) (hx : c x = 2) (g : List (Fin 3) → ℤ) (l : List ℕ) :
    ((insR_all c x l).map (fun t => g (t.map c))).sum = sumR_all g (l.map c) := by
  cases l with
  | nil => simp [insR_all, sumR_all, hx]
  | cons u rest =>
    simp only [insR_all, sumR_all, List.map_append, List.sum_append, List.map_cons]
    have h1 : ((if (c u == 0) = true then [x :: u :: rest] else []).map
        (fun t => g (t.map c))).sum =
        if c u = 0 then g (2 :: c u :: rest.map c) else 0 := by
      by_cases hcu : c u = 0 <;> simp [hcu, hx]
    rw [h1, insR_inner_sum c x hx g (u :: rest)]
    simp

lemma insL_inner_iff (c : ℕ → Fin 3) (x : ℕ) :
    ∀ (l t : List ℕ), l ≠ [] →
      (t ∈ insL_inner c x l ↔
        ∃ p q : List ℕ, p ≠ [] ∧ l = p ++ q ∧ t = p ++ x :: q ∧
          (∀ u, p.getLast? = some u → c u ≠ 2) ∧
          (∀ v, q.head? = some v → c v ≠ 2)) := by
  intro l
  induction l with
  | nil => intro _ h; exact absurd rfl h
  | cons u rest ih =>
    intro t _
    cases rest with
    | nil =>
      simp only [insL_inner]
      constructor
      · intro ht
        split_ifs at ht with hcu
        · simp only [List.mem_singleton] at ht; subst ht
          have hu : c u ≠ 2 := by cases hc : c u <;> simp_all
          exact ⟨[u], [], by simp, rfl, rfl, by simpa using hu, by simp⟩
        · simp at ht
      · rintro ⟨p, q, hp, hpq, ht, hlu, _⟩
        cases p with
        | nil => exact absurd rfl hp
        | cons a as =>
          simp only [List.cons_append, List.cons.injEq] at hpq
          rcases hpq with ⟨rfl, hrest⟩
          obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp hrest.symm
          have hu : c u ≠ 2 := hlu u rfl
          have hne : (c u != 2) = true := by simp [hu]
          simp [hne, ht]
    | cons v vs =>
      simp only [insL_inner, List.mem_append, List.mem_map]
      constructor
      · rintro (h | ⟨t', ht', rfl⟩)
        · split_ifs at h with huv
          · simp only [List.mem_singleton] at h; subst h
            have hu : c u ≠ 2 := by cases hc : c u <;> simp_all
            have hv : c v ≠ 2 := by cases hc : c v <;> simp_all
            exact ⟨[u], v :: vs, by simp, rfl, rfl, by simpa using hu, by simpa using hv⟩
          · simp at h
        · obtain ⟨p', q, hp', hpq, rfl, hlu, hrv⟩ := (ih t' (by simp)).mp ht'
          refine ⟨u :: p', q, by simp, by simp [hpq], rfl, ?_, hrv⟩
          intro w hw
          cases p' with
          | nil => exact absurd rfl hp'
          | cons a as => rw [List.getLast?_cons_cons] at hw; exact hlu w hw
      · rintro ⟨p, q, hp, hpq, ht, hlu, hrv⟩
        cases p with
        | nil => exact absurd rfl hp
        | cons a as =>
          simp only [List.cons_append, List.cons.injEq] at hpq
          rcases hpq with ⟨rfl, hrest⟩
          cases as with
          | nil =>
            simp only [List.nil_append] at hrest; subst hrest
            have hu : c u ≠ 2 := hlu u rfl
            have hv : c v ≠ 2 := hrv v rfl
            left; cases hcu : c u <;> cases hcv : c v <;> simp_all
          | cons b bs =>
            right
            refine ⟨(b :: bs) ++ x :: q, ?_, by simp [ht]⟩
            apply (ih _ (by simp)).mpr
            refine ⟨b :: bs, q, by simp, hrest, rfl, ?_, hrv⟩
            intro w hw
            rw [List.getLast?_cons_cons] at hlu
            exact hlu w hw

lemma insL_all_iff (c : ℕ → Fin 3) (x : ℕ) (l t : List ℕ) :
    t ∈ insL_all c x l ↔
      ∃ p q : List ℕ, l = p ++ q ∧ t = p ++ x :: q ∧
        (∀ u, p.getLast? = some u → c u ≠ 2) ∧
        (∀ v, q.head? = some v → c v ≠ 2) := by
  cases l with
  | nil =>
    simp only [insL_all, List.mem_singleton]
    constructor
    · rintro rfl; exact ⟨[], [], rfl, rfl, by simp, by simp⟩
    · rintro ⟨p, q, hpq, ht, _, _⟩
      obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp hpq.symm
      exact ht
  | cons u rest =>
    simp only [insL_all, List.mem_append]
    constructor
    · rintro (h | h)
      · split_ifs at h with hcu
        · simp only [List.mem_singleton] at h; subst h
          have hu : c u ≠ 2 := by cases hc : c u <;> simp_all
          exact ⟨[], u :: rest, rfl, rfl, by simp, by simpa using hu⟩
        · simp at h
      · obtain ⟨p, q, _, hpq, ht, hlu, hrv⟩ := (insL_inner_iff c x (u :: rest) t (by simp)).mp h
        exact ⟨p, q, hpq, ht, hlu, hrv⟩
    · rintro ⟨p, q, hpq, ht, hlu, hrv⟩
      cases p with
      | nil =>
        simp only [List.nil_append] at hpq; subst hpq
        left; have hu : c u ≠ 2 := hrv u rfl; cases hc : c u <;> simp_all
      | cons a as =>
        right
        exact (insL_inner_iff c x (u :: rest) t (by simp)).mpr ⟨a :: as, q, by simp, hpq, ht, hlu, hrv⟩

lemma insR_inner_iff (c : ℕ → Fin 3) (x : ℕ) :
    ∀ (l t : List ℕ), l ≠ [] →
      (t ∈ insR_inner c x l ↔
        ∃ p q : List ℕ, p ≠ [] ∧ l = p ++ q ∧ t = p ++ x :: q ∧
          (∀ u, p.getLast? = some u → c u = 0) ∧
          (∀ v, q.head? = some v → c v = 0)) := by
  intro l
  induction l with
  | nil => intro _ h; exact absurd rfl h
  | cons u rest ih =>
    intro t _
    cases rest with
    | nil =>
      simp only [insR_inner]
      constructor
      · intro ht
        split_ifs at ht with hcu
        · simp only [List.mem_singleton] at ht; subst ht
          have hu : c u = 0 := by cases hc : c u <;> simp_all
          exact ⟨[u], [], by simp, rfl, rfl, by simpa using hu, by simp⟩
        · simp at ht
      · rintro ⟨p, q, hp, hpq, ht, hlu, _⟩
        cases p with
        | nil => exact absurd rfl hp
        | cons a as =>
          simp only [List.cons_append, List.cons.injEq] at hpq
          rcases hpq with ⟨rfl, hrest⟩
          obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp hrest.symm
          have hu : c u = 0 := hlu u rfl
          simp [hu, ht]
    | cons v vs =>
      simp only [insR_inner, List.mem_append, List.mem_map]
      constructor
      · rintro (h | ⟨t', ht', rfl⟩)
        · split_ifs at h with huv
          · simp only [List.mem_singleton] at h; subst h
            have hu : c u = 0 := by cases hc : c u <;> simp_all
            have hv : c v = 0 := by cases hc : c v <;> simp_all
            exact ⟨[u], v :: vs, by simp, rfl, rfl, by simpa using hu, by simpa using hv⟩
          · simp at h
        · obtain ⟨p', q, hp', hpq, rfl, hlu, hrv⟩ := (ih t' (by simp)).mp ht'
          refine ⟨u :: p', q, by simp, by simp [hpq], rfl, ?_, hrv⟩
          intro w hw
          cases p' with
          | nil => exact absurd rfl hp'
          | cons a as => rw [List.getLast?_cons_cons] at hw; exact hlu w hw
      · rintro ⟨p, q, hp, hpq, ht, hlu, hrv⟩
        cases p with
        | nil => exact absurd rfl hp
        | cons a as =>
          simp only [List.cons_append, List.cons.injEq] at hpq
          rcases hpq with ⟨rfl, hrest⟩
          cases as with
          | nil =>
            simp only [List.nil_append] at hrest; subst hrest
            have hu : c u = 0 := hlu u rfl
            have hv : c v = 0 := hrv v rfl
            left; simp [hu, hv, ht]
          | cons b bs =>
            right
            refine ⟨(b :: bs) ++ x :: q, ?_, by simp [ht]⟩
            apply (ih _ (by simp)).mpr
            refine ⟨b :: bs, q, by simp, hrest, rfl, ?_, hrv⟩
            intro w hw
            rw [List.getLast?_cons_cons] at hlu
            exact hlu w hw

lemma insR_all_iff (c : ℕ → Fin 3) (x : ℕ) (l t : List ℕ) :
    t ∈ insR_all c x l ↔
      ∃ p q : List ℕ, l = p ++ q ∧ t = p ++ x :: q ∧
        (∀ u, p.getLast? = some u → c u = 0) ∧
        (∀ v, q.head? = some v → c v = 0) := by
  cases l with
  | nil =>
    simp only [insR_all, List.mem_singleton]
    constructor
    · rintro rfl; exact ⟨[], [], rfl, rfl, by simp, by simp⟩
    · rintro ⟨p, q, hpq, ht, _, _⟩
      obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp hpq.symm
      exact ht
  | cons u rest =>
    simp only [insR_all, List.mem_append]
    constructor
    · rintro (h | h)
      · split_ifs at h with hcu
        · simp only [List.mem_singleton] at h; subst h
          have hu : c u = 0 := by cases hc : c u <;> simp_all
          exact ⟨[], u :: rest, rfl, rfl, by simp, by simpa using hu⟩
        · simp at h
      · obtain ⟨p, q, _, hpq, ht, hlu, hrv⟩ := (insR_inner_iff c x (u :: rest) t (by simp)).mp h
        exact ⟨p, q, hpq, ht, hlu, hrv⟩
    · rintro ⟨p, q, hpq, ht, hlu, hrv⟩
      cases p with
      | nil =>
        simp only [List.nil_append] at hpq; subst hpq
        left; have hu : c u = 0 := hrv u rfl; simp [hu, ht]
      | cons a as =>
        right
        exact (insR_inner_iff c x (u :: rest) t (by simp)).mpr ⟨a :: as, q, by simp, hpq, ht, hlu, hrv⟩

lemma insL_inner_head (c : ℕ → Fin 3) (x u : ℕ) (rest t : List ℕ)
    (ht : t ∈ insL_inner c x (u :: rest)) : t.head? = some u := by
  obtain ⟨p, q, hp, hpq, rfl, _, _⟩ := (insL_inner_iff c x (u :: rest) t (by simp)).mp ht
  cases p with
  | nil => exact absurd rfl hp
  | cons a as =>
    simp only [List.cons_append, List.cons.injEq] at hpq
    rw [hpq.1]; rfl

lemma insR_inner_head (c : ℕ → Fin 3) (x u : ℕ) (rest t : List ℕ)
    (ht : t ∈ insR_inner c x (u :: rest)) : t.head? = some u := by
  obtain ⟨p, q, hp, hpq, rfl, _, _⟩ := (insR_inner_iff c x (u :: rest) t (by simp)).mp ht
  cases p with
  | nil => exact absurd rfl hp
  | cons a as =>
    simp only [List.cons_append, List.cons.injEq] at hpq
    rw [hpq.1]; rfl

lemma insL_all_nodup (c : ℕ → Fin 3) (x : ℕ) (l : List ℕ) (hx : x ∉ l) :
    (insL_all c x l).Nodup := by
  have hinner : ∀ l', x ∉ l' → (insL_inner c x l').Nodup := by
    intro l'
    induction l' with
    | nil => intros; simp [insL_inner]
    | cons u rest ih =>
      intro hx'
      cases rest with
      | nil => simp only [insL_inner]; split_ifs <;> simp
      | cons v vs =>
        have hx2 : x ∉ v :: vs := fun h => hx' (List.mem_cons_of_mem u h)
        simp only [insL_inner, List.nodup_append]
        refine ⟨by split_ifs <;> simp, (ih hx2).map (fun _ _ h => (List.cons.inj h).2), ?_⟩
        intro a ha b hb heq
        split_ifs at ha
        · simp only [List.mem_singleton] at ha; subst ha
          rcases List.mem_map.mp hb with ⟨t', ht', rfl⟩
          have hh := insL_inner_head c x v vs t' ht'
          have hxv : x = v := by
            have := (List.cons.inj heq).2
            rw [← this] at hh; simp at hh; exact hh
          exact hx2 (by subst hxv; simp)
        · simp at ha
  cases l with
  | nil => simp [insL_all]
  | cons u rest =>
    simp only [insL_all, List.nodup_append]
    refine ⟨by split_ifs <;> simp, hinner (u :: rest) hx, ?_⟩
    intro a ha b hb heq
    split_ifs at ha
    · simp only [List.mem_singleton] at ha; subst ha
      have hh := insL_inner_head c x u rest b hb
      rw [← heq] at hh; simp at hh
      exact hx (by subst hh; simp)
    · simp at ha

lemma insR_all_nodup (c : ℕ → Fin 3) (x : ℕ) (l : List ℕ) (hx : x ∉ l) :
    (insR_all c x l).Nodup := by
  have hinner : ∀ l', x ∉ l' → (insR_inner c x l').Nodup := by
    intro l'
    induction l' with
    | nil => intros; simp [insR_inner]
    | cons u rest ih =>
      intro hx'
      cases rest with
      | nil => simp only [insR_inner]; split_ifs <;> simp
      | cons v vs =>
        have hx2 : x ∉ v :: vs := fun h => hx' (List.mem_cons_of_mem u h)
        simp only [insR_inner, List.nodup_append]
        refine ⟨by split_ifs <;> simp, (ih hx2).map (fun _ _ h => (List.cons.inj h).2), ?_⟩
        intro a ha b hb heq
        split_ifs at ha
        · simp only [List.mem_singleton] at ha; subst ha
          rcases List.mem_map.mp hb with ⟨t', ht', rfl⟩
          have hh := insR_inner_head c x v vs t' ht'
          have hxv : x = v := by
            have := (List.cons.inj heq).2
            rw [← this] at hh; simp at hh; exact hh
          exact hx2 (by subst hxv; simp)
        · simp at ha
  cases l with
  | nil => simp [insR_all]
  | cons u rest =>
    simp only [insR_all, List.nodup_append]
    refine ⟨by split_ifs <;> simp, hinner (u :: rest) hx, ?_⟩
    intro a ha b hb heq
    split_ifs at ha
    · simp only [List.mem_singleton] at ha; subst ha
      have hh := insR_inner_head c x u rest b hb
      rw [← heq] at hh; simp at hh
      exact hx (by subst hh; simp)
    · simp at ha

def expand (m : ℕ) : ℕ → List ℕ → List (List ℕ)
  | 0, xs => if cAA (xs.map (clsM m)) = 0 ∧ cBB (xs.map (clsM m)) = 0 then [xs] else []
  | r + 1, xs =>
    let k := m - (r + 1)
    (insL_all (clsM m) (7 + k) xs).flatMap fun ys =>
    (insR_all (clsM m) (m + 14 + k) ys).flatMap fun zs =>
    expand m r zs

lemma expand_length (m : ℕ) : ∀ r : ℕ, r ≤ m → ∀ xs : List ℕ,
    ((expand m r xs).length : ℤ) = countG r (xs.map (clsM m)) := by
  intro r
  induction r with
  | zero =>
    intro _ xs
    simp only [expand, countG, f0Z]
    split_ifs <;> simp
  | succ r ih =>
    intro hr xs
    have hkL : clsM m (7 + (m - (r + 1))) = 0 := by
      unfold clsM; split_ifs <;> first | rfl | omega
    have hkR : clsM m (m + 14 + (m - (r + 1))) = 2 := by
      unfold clsM; split_ifs <;> first | rfl | omega
    simp only [expand, countG, List.length_flatMap]
    have hsum1 : ∀ ys : List ℕ,
        (((insR_all (clsM m) (m + 14 + (m - (r + 1))) ys).map
            (fun zs => (expand m r zs).length)).sum : ℤ) =
          sumR_all (countG r) (ys.map (clsM m)) := by
      intro ys
      calc (((insR_all (clsM m) (m + 14 + (m - (r + 1))) ys).map
              (fun zs => (expand m r zs).length)).sum : ℤ)
          = ((insR_all (clsM m) (m + 14 + (m - (r + 1))) ys).map
              (fun zs => ((expand m r zs).length : ℤ))).sum := by
            rw [Nat.cast_list_sum, List.map_map]; rfl
        _ = ((insR_all (clsM m) (m + 14 + (m - (r + 1))) ys).map
              (fun zs => countG r (zs.map (clsM m)))).sum := by
            congr 1; apply List.map_congr_left; intro zs _; exact ih (by omega) zs
        _ = sumR_all (countG r) (ys.map (clsM m)) := insR_all_sum _ _ hkR _ _
    calc (((insL_all (clsM m) (7 + (m - (r + 1))) xs).map
            (fun ys => ((insR_all (clsM m) (m + 14 + (m - (r + 1))) ys).map
              (fun zs => (expand m r zs).length)).sum)).sum : ℤ)
        = ((insL_all (clsM m) (7 + (m - (r + 1))) xs).map
            (fun ys => (((insR_all (clsM m) (m + 14 + (m - (r + 1))) ys).map
              (fun zs => (expand m r zs).length)).sum : ℤ))).sum := by
            rw [Nat.cast_list_sum, List.map_map]; rfl
      _ = ((insL_all (clsM m) (7 + (m - (r + 1))) xs).map
            (fun ys => sumR_all (countG r) (ys.map (clsM m)))).sum := by
            congr 1; apply List.map_congr_left; intro ys _; exact hsum1 ys
      _ = sumL_all (sumR_all (countG r)) (xs.map (clsM m)) := insL_all_sum _ _ hkL _ _

lemma chainOkM_insert_non2 (m x : ℕ) (p q : List ℕ)
    (hu : ∀ u, p.getLast? = some u → clsM m u ≠ 2)
    (hv : ∀ v, q.head? = some v → clsM m v ≠ 2) :
    chainOkM m (p ++ x :: q) = true ↔
      chainOkM m (p ++ q) = true ∧
      (∀ u, p.getLast? = some u →
        ((clsM m u != 2 && clsM m x != 2) || decide (u + (m + 6) < x ∨ x + (m + 6) < u)) = true) ∧
      (∀ v, q.head? = some v →
        ((clsM m x != 2 && clsM m v != 2) || decide (x + (m + 6) < v ∨ v + (m + 6) < x)) = true) := by
  induction p with
  | nil =>
    cases q with
    | nil => simp [chainOkM]
    | cons v vs => simp [chainOkM, Bool.and_eq_true, and_comm]
  | cons a as ih =>
    cases as with
    | nil =>
      cases q with
      | nil => simp [chainOkM]
      | cons v vs =>
        have ha : clsM m a ≠ 2 := hu a rfl
        have hvv : clsM m v ≠ 2 := hv v rfl
        have ha' : (clsM m a != 2) = true := by simp [ha]
        have hv' : (clsM m v != 2) = true := by simp [hvv]
        simp only [List.cons_append, List.nil_append, List.getLast?_singleton, List.head?_cons,
          chainOkM, ha', hv', Bool.and_self, Bool.and_true, Bool.true_or, Bool.true_and,
          Bool.and_eq_true, Option.some.injEq, forall_eq]
        exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h3, fun u hu' => by subst hu'; simpa [ha'] using h1, fun v' hv'' => by subst hv''; simpa [hv'] using h2⟩, fun ⟨h3, h1, h2⟩ => ⟨by simpa [ha'] using h1 a rfl, by simpa [hv'] using h2 v rfl, h3⟩⟩
    | cons b bs =>
      have h := ih (fun u h' => hu u (by simpa [List.getLast?_cons_cons] using h'))
      simp only [List.cons_append, chainOkM, Bool.and_eq_true, List.getLast?_cons_cons] at h ⊢
      rw [h]; tauto

lemma L_pair_iff (m k u : ℕ) (hk : k < m) (hu : stageSet m k u = true) :
    ((clsM m u != 2 && clsM m (7 + k) != 2) ||
      decide (u + (m + 6) < 7 + k ∨ (7 + k) + (m + 6) < u)) = true ↔ clsM m u ≠ 2 := by
  simp only [stageSet, decide_eq_true_eq] at hu
  have hL : clsM m (7 + k) = 0 := by unfold clsM; split_ifs <;> first | rfl | omega
  rw [hL]
  by_cases h1 : u < m + 7
  · have hc : clsM m u = 0 := by unfold clsM; simp [h1]
    rw [hc]; simp
  · by_cases h2 : u < 2 * m + 14
    · have hc : clsM m u = 2 := by unfold clsM; simp [h1, h2]
      rw [hc]; simp; omega
    · have hc : clsM m u = 1 := by unfold clsM; simp [h1, h2]
      rw [hc]; simp

lemma R_pair_iff (m k u : ℕ) (hk : k < m) (hu : stageSet m k u = true ∨ u = 7 + k) :
    ((clsM m u != 2 && clsM m (m + 14 + k) != 2) ||
      decide (u + (m + 6) < m + 14 + k ∨ (m + 14 + k) + (m + 6) < u)) = true ↔ clsM m u = 0 := by
  simp only [stageSet, decide_eq_true_eq] at hu
  have hR : clsM m (m + 14 + k) = 2 := by unfold clsM; split_ifs <;> first | rfl | omega
  rw [hR]
  by_cases h1 : u < m + 7
  · have hc : clsM m u = 0 := by unfold clsM; simp [h1]
    rw [hc]; simp; omega
  · by_cases h2 : u < 2 * m + 14
    · have hc : clsM m u = 2 := by unfold clsM; simp [h1, h2]
      rw [hc]; simp; omega
    · have hc : clsM m u = 1 := by unfold clsM; simp [h1, h2]
      rw [hc]; simp; omega

lemma pair_symm (m x u : ℕ) :
    ((clsM m x != 2 && clsM m u != 2) || decide (x + (m + 6) < u ∨ u + (m + 6) < x)) =
    ((clsM m u != 2 && clsM m x != 2) || decide (u + (m + 6) < x ∨ x + (m + 6) < u)) := by
  simp only [Bool.and_comm, or_comm]

lemma adjOkN_iff_chain (m : ℕ) (l : List ℕ) (hb : ∀ x ∈ l, x < 2 * m + 21) :
    adjOkN (m + 6) l = true ↔
      chainOkM m l = true ∧ cAA (l.map (clsM m)) = 0 ∧ cBB (l.map (clsM m)) = 0 := by
  induction l with
  | nil => simp [adjOkN, chainOkM, cAA, cBB]
  | cons x rest ih =>
    cases rest with
    | nil => simp [adjOkN, chainOkM, cAA, cBB]
    | cons y ys =>
      have hx : x < 2 * m + 21 := hb x (by simp)
      have hy : y < 2 * m + 21 := hb y (by simp)
      have ih' := ih (fun z hz => hb z (List.mem_cons_of_mem x hz))
      have hpair : (decide (x + (m + 6) < y ∨ y + (m + 6) < x) = true) ↔
          (((clsM m x != 2 && clsM m y != 2) || decide (x + (m + 6) < y ∨ y + (m + 6) < x)) = true) ∧
          ¬ (clsM m x = 0 ∧ clsM m y = 0) ∧ ¬ (clsM m x = 1 ∧ clsM m y = 1) := by
        by_cases hx1 : x < m + 7 <;> by_cases hx2 : x < 2 * m + 14 <;>
        by_cases hy1 : y < m + 7 <;> by_cases hy2 : y < 2 * m + 14 <;>
        simp [clsM, hx1, hx2, hy1, hy2] <;> omega
      have hca : cAA (clsM m x :: clsM m y :: ys.map (clsM m)) =
          (if clsM m x = 0 ∧ clsM m y = 0 then 1 else 0) + cAA (clsM m y :: ys.map (clsM m)) :=
        step_cons_cAA _ _ _
      have hcb : cBB (clsM m x :: clsM m y :: ys.map (clsM m)) =
          (if clsM m x = 1 ∧ clsM m y = 1 then 1 else 0) + cBB (clsM m y :: ys.map (clsM m)) :=
        step_cons_cBB _ _ _
      simp only [adjOkN, chainOkM, List.map_cons, Bool.and_eq_true, ih', hpair, hca, hcb]
      split_ifs <;> constructor <;> intro h <;> (try simp_all) <;> omega

lemma nodup_split_erase {l p q : List ℕ} {x : ℕ} (hnd : l.Nodup) (hl : l = p ++ x :: q) :
    l.erase x = p ++ q ∧ x ∉ p ++ q := by
  subst hl
  have h1 : x ∉ p := by
    intro h
    have hnd' := (List.nodup_append.mp hnd).2.2
    exact hnd' x h x (by simp) rfl
  have h2 : x ∉ q := (List.nodup_cons.mp (List.nodup_append.mp hnd).2.1).1
  refine ⟨?_, by simp [h1, h2]⟩
  rw [List.erase_append_right _ h1, List.erase_cons_head]

lemma mem_split_of_mem {l : List ℕ} {x : ℕ} (hx : x ∈ l) :
    ∃ p q : List ℕ, l = p ++ x :: q :=
  List.append_of_mem hx

lemma filter_erase_eq {l : List ℕ} {p : ℕ → Bool} {x : ℕ} (hpx : p x = false) :
    (l.erase x).filter p = l.filter p := by
  induction l with
  | nil => simp
  | cons a as ih =>
    by_cases hax : a = x
    · subst hax; simp [List.erase_cons_head, hpx]
    · have hne : ¬ (a == x) = true := by simp [hax]
      by_cases hpa : p a = true <;> simp [List.erase_cons_tail hne, hpa, ih]

lemma erase_filter_comm {l : List ℕ} {p : ℕ → Bool} {x : ℕ} (hpx : p x = true) :
    (l.filter p).erase x = (l.erase x).filter p := by
  induction l with
  | nil => simp
  | cons a as ih =>
    by_cases hax : a = x
    · subst hax; simp [hpx, List.erase_cons_head]
    · have hne : ¬ (a == x) = true := by simp [hax]
      by_cases hpa : p a = true
      · rw [List.filter_cons_of_pos hpa, List.erase_cons_tail hne, List.erase_cons_tail hne, List.filter_cons_of_pos hpa, ih]
      · rw [List.filter_cons_of_neg hpa, List.erase_cons_tail hne, List.filter_cons_of_neg hpa, ih]

lemma chainOkM_split_pair (m x : ℕ) (p q : List ℕ) (h : chainOkM m (p ++ x :: q) = true) :
    (∀ u, p.getLast? = some u →
      ((clsM m u != 2 && clsM m x != 2) || decide (u + (m + 6) < x ∨ x + (m + 6) < u)) = true) ∧
    (∀ v, q.head? = some v →
      ((clsM m v != 2 && clsM m x != 2) || decide (v + (m + 6) < x ∨ x + (m + 6) < v)) = true) := by
  induction p with
  | nil =>
    cases q with
    | nil => simp
    | cons v vs =>
      simp only [List.nil_append, chainOkM, Bool.and_eq_true] at h
      exact ⟨by simp, fun v' hv' => by simp at hv'; subst hv'; rw [pair_symm]; exact h.1⟩
  | cons a as ihp =>
    cases as with
    | nil =>
      cases q with
      | nil =>
        simp only [List.cons_append, List.nil_append, chainOkM, Bool.and_eq_true] at h
        exact ⟨fun u' hu' => by simp at hu'; subst hu'; exact h.1, by simp⟩
      | cons v vs =>
        simp only [List.cons_append, List.nil_append, chainOkM, Bool.and_eq_true] at h
        exact ⟨fun u' hu' => by simp at hu'; subst hu'; exact h.1,
          fun v' hv' => by simp at hv'; subst hv'; rw [pair_symm]; exact h.2.1⟩
    | cons b bs =>
      simp only [List.cons_append, chainOkM, Bool.and_eq_true] at h
      simpa [List.getLast?_cons_cons] using ihp h.2

lemma del_adj_non2 (m k u v : ℕ) (hk : k ≤ m)
    (hu : stageSet m k u = true) (hv : stageSet m k v = false)
    (hvb : v < 2 * m + 21)
    (had : u + (m + 6) < v ∨ v + (m + 6) < u) : clsM m u ≠ 2 := by
  simp only [stageSet, decide_eq_true_eq, decide_eq_false_iff_not] at hu hv
  by_cases h1 : u < m + 7
  · simp [clsM, h1]
  · by_cases h2 : u < 2 * m + 14
    · exfalso; omega
    · simp [clsM, h1, h2]

lemma chainOkM_filter_stage (m k : ℕ) (hk : k ≤ m) :
    ∀ l : List ℕ, (∀ x ∈ l, x < 2 * m + 21) → adjOkN (m + 6) l = true →
      chainOkM m (l.filter (stageSet m k)) = true := by
  have hfirst : ∀ (w : ℕ) (ws : List ℕ),
      stageSet m k w = false → (∀ x ∈ w :: ws, x < 2 * m + 21) →
      adjOkN (m + 6) (w :: ws) = true →
      ∀ c cs, (w :: ws).filter (stageSet m k) = c :: cs → clsM m c ≠ 2 := by
    intro w ws
    induction ws generalizing w with
    | nil => intro hw _ _ c cs h; simp [hw] at h
    | cons d ds ihw =>
      intro hw hbw hadw c cs hfw
      simp only [adjOkN, Bool.and_eq_true, decide_eq_true_eq] at hadw
      rw [List.filter_cons_of_neg (by simp [hw])] at hfw
      by_cases hpd : stageSet m k d = true
      · rw [List.filter_cons_of_pos hpd] at hfw
        injection hfw with hc hcs
        subst hc
        exact del_adj_non2 m k d w hk hpd hw (hbw w (by simp)) (by omega)
      · have hpd_f : stageSet m k d = false := Bool.eq_false_iff.mpr hpd
        exact ihw d hpd_f (fun x hx => hbw x (List.mem_cons_of_mem w hx)) hadw.2 c cs hfw
  intro l
  induction l with
  | nil => intros; simp [chainOkM]
  | cons a as iha =>
    intro hbd hadj
    have hbd' : ∀ x ∈ as, x < 2 * m + 21 := fun x hx => hbd x (List.mem_cons_of_mem a hx)
    cases as with
    | nil =>
      by_cases hpa : stageSet m k a = true <;> simp [hpa, chainOkM]
    | cons b bs =>
      simp only [adjOkN, Bool.and_eq_true, decide_eq_true_eq] at hadj
      have htail := iha hbd' hadj.2
      by_cases hpa : stageSet m k a = true
      · rw [List.filter_cons_of_pos hpa]
        by_cases hpb : stageSet m k b = true
        · rw [List.filter_cons_of_pos hpb] at htail ⊢
          simp only [chainOkM, Bool.and_eq_true]
          exact ⟨by simp [hadj.1], htail⟩
        · have hpb_f : stageSet m k b = false := Bool.eq_false_iff.mpr hpb
          have ha_n2 : clsM m a ≠ 2 :=
            del_adj_non2 m k a b hk hpa hpb_f (hbd' b (by simp)) hadj.1
          rw [List.filter_cons_of_neg (by simp [hpb_f])] at htail ⊢
          cases hf : (bs.filter (stageSet m k)) with
          | nil => simp [chainOkM]
          | cons c cs =>
            have hc_n2 : clsM m c ≠ 2 :=
              hfirst b bs hpb_f hbd' hadj.2 c cs (by rw [List.filter_cons_of_neg (by simp [hpb_f]), hf])
            have h1 : (clsM m a != 2) = true := by simp [ha_n2]
            have h2 : (clsM m c != 2) = true := by simp [hc_n2]
            rw [hf] at htail
            simp [chainOkM, h1, h2, htail]
      · rw [List.filter_cons_of_neg (by simp [hpa])]
        exact htail

lemma nodup_insert_cons {p q : List ℕ} {x : ℕ} (hpq : (p ++ q).Nodup) (hx : x ∉ p ++ q) :
    (p ++ x :: q).Nodup := by
  have hxp : x ∉ p := fun h => hx (List.mem_append_left q h)
  have hxq : x ∉ q := fun h => hx (List.mem_append_right p h)
  rw [List.nodup_append] at hpq ⊢
  refine ⟨hpq.1, List.nodup_cons.mpr ⟨hxq, hpq.2.1⟩, ?_⟩
  intro a ha b hb
  rcases List.mem_cons.mp hb with rfl | hbq
  · exact fun he => hxp (he ▸ ha)
  · exact hpq.2.2 a ha b hbq

lemma expand_step_fwd (m k r : ℕ) (hk : k < m) (hk1 : m - r = k + 1)
    (xs ys' ys : List ℕ)
    (hnd : xs.Nodup) (hmem : ∀ x, x ∈ xs ↔ stageSet m k x = true) (hch : chainOkM m xs = true)
    (hys' : ys' ∈ insL_all (clsM m) (7 + k) xs)
    (hys : ys ∈ insR_all (clsM m) (m + 14 + k) ys') :
    ys'.Nodup ∧ ys'.erase (7 + k) = xs ∧
    ys.Nodup ∧ (∀ x, x ∈ ys ↔ stageSet m (m - r) x = true) ∧
    chainOkM m ys = true ∧ ys.erase (m + 14 + k) = ys' ∧
    ys.filter (stageSet m k) = xs := by
  have hxL_not : 7 + k ∉ xs := by
    intro h; have := (hmem _).mp h; simp only [stageSet, decide_eq_true_eq] at this; omega
  obtain ⟨pL, qL, hxs_eq, hys'_eq, hluL, hrvL⟩ := (insL_all_iff _ _ _ _).mp hys'
  have hnd' : ys'.Nodup := by
    rw [hys'_eq]; exact nodup_insert_cons (by rwa [← hxs_eq]) (by rwa [← hxs_eq])
  have hmem' : ∀ x, x ∈ ys' ↔ stageSet m k x = true ∨ x = 7 + k := by
    intro x; rw [hys'_eq]
    have : x ∈ pL ++ (7 + k) :: qL ↔ x ∈ xs ∨ x = 7 + k := by rw [hxs_eq]; simp; tauto
    rw [this, hmem x]
  have hch' : chainOkM m ys' = true := by
    rw [hys'_eq]
    apply (chainOkM_insert_non2 m (7 + k) pL qL hluL hrvL).mpr
    refine ⟨by rwa [← hxs_eq], ?_, ?_⟩
    · intro u hu
      exact (L_pair_iff m k u hk ((hmem u).mp (by rw [hxs_eq]; simp [List.mem_of_getLast? hu]))).mpr (hluL u hu)
    · intro v hv
      rw [pair_symm]
      exact (L_pair_iff m k v hk ((hmem v).mp (by rw [hxs_eq]; simp [List.mem_of_head? hv]))).mpr (hrvL v hv)
  have her' : ys'.erase (7 + k) = xs := by rw [(nodup_split_erase hnd' hys'_eq).1, ← hxs_eq]
  have hxR_not' : m + 14 + k ∉ ys' := by
    intro h; rcases (hmem' _).mp h with hs | he
    · simp only [stageSet, decide_eq_true_eq] at hs; omega
    · omega
  obtain ⟨pR, qR, hys'_e2, hys_eq, hluR, hrvR⟩ := (insR_all_iff _ _ _ _).mp hys
  have hnd_y : ys.Nodup := by
    rw [hys_eq]; exact nodup_insert_cons (by rwa [← hys'_e2]) (by rwa [← hys'_e2])
  have hmem_y : ∀ x, x ∈ ys ↔ stageSet m (m - r) x = true := by
    intro x; rw [hys_eq, hk1, stageSet_succ_iff m k x hk]
    have : x ∈ pR ++ (m + 14 + k) :: qR ↔ x ∈ ys' ∨ x = m + 14 + k := by
      rw [hys'_e2]; simp; tauto
    rw [this, hmem' x]; tauto
  have hch_y : chainOkM m ys = true := by
    rw [hys_eq]
    apply (chainOkM_insert_non2 m (m + 14 + k) pR qR
      (fun u hu => by rw [hluR u hu]; decide)
      (fun v hv => by rw [hrvR v hv]; decide)).mpr
    refine ⟨by rwa [← hys'_e2], ?_, ?_⟩
    · intro u hu
      exact (R_pair_iff m k u hk ((hmem' u).mp (by rw [hys'_e2]; simp [List.mem_of_getLast? hu]))).mpr (hluR u hu)
    · intro v hv
      rw [pair_symm]
      exact (R_pair_iff m k v hk ((hmem' v).mp (by rw [hys'_e2]; simp [List.mem_of_head? hv]))).mpr (hrvR v hv)
  have her_y : ys.erase (m + 14 + k) = ys' := by rw [(nodup_split_erase hnd_y hys_eq).1, ← hys'_e2]
  have hpR_f : stageSet m k (m + 14 + k) = false := by
    simp only [stageSet, decide_eq_false_iff_not]; omega
  have hpL_f : stageSet m k (7 + k) = false := by
    simp only [stageSet, decide_eq_false_iff_not]; omega
  have hf : ys.filter (stageSet m k) = xs := by
    calc ys.filter (stageSet m k)
        = (ys.erase (m + 14 + k)).filter (stageSet m k) := (filter_erase_eq hpR_f).symm
      _ = ys'.filter (stageSet m k) := by rw [her_y]
      _ = (ys'.erase (7 + k)).filter (stageSet m k) := (filter_erase_eq hpL_f).symm
      _ = xs.filter (stageSet m k) := by rw [her']
      _ = xs := List.filter_eq_self.mpr (fun x hx => (hmem x).mp hx)
  exact ⟨hnd', her', hnd_y, hmem_y, hch_y, her_y, hf⟩

lemma expand_step_bwd (m k r : ℕ) (hk : k < m) (hk1 : m - r = k + 1)
    (xs ys : List ℕ)
    (hnd : xs.Nodup) (hmem : ∀ x, x ∈ xs ↔ stageSet m k x = true)
    (hnd_y : ys.Nodup) (hmem_y : ∀ x, x ∈ ys ↔ stageSet m (m - r) x = true)
    (hch_y : chainOkM m ys = true) (hf : ys.filter (stageSet m k) = xs) :
    (ys.erase (m + 14 + k)) ∈ insL_all (clsM m) (7 + k) xs ∧
    ys ∈ insR_all (clsM m) (m + 14 + k) (ys.erase (m + 14 + k)) := by
  have hLR_ne : m + 14 + k ≠ 7 + k := by omega
  have hR_in : m + 14 + k ∈ ys := (hmem_y _).mpr (by rw [hk1]; exact (stageSet_succ_iff m k _ hk).mpr (Or.inr (Or.inr rfl)))
  set ys' := ys.erase (m + 14 + k) with hys'_def
  obtain ⟨pR, qR, hys_split⟩ := mem_split_of_mem hR_in
  have hspR := nodup_split_erase hnd_y hys_split
  have hys'_eq : ys' = pR ++ qR := hspR.1
  have hR_pair := chainOkM_split_pair m (m + 14 + k) pR qR (by rwa [← hys_split])
  have hmem_y' : ∀ x, x ∈ ys' ↔ stageSet m k x = true ∨ x = 7 + k := by
    intro x
    have hne : x ∈ ys' ↔ x ∈ ys ∧ x ≠ m + 14 + k := hnd_y.mem_erase_iff.trans And.comm
    rw [hne, hmem_y x, hk1, stageSet_succ_iff m k x hk]
    constructor
    · rintro ⟨h | h | h, hne⟩
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd h hne
    · rintro (h | h)
      · exact ⟨Or.inl h, by simp only [stageSet, decide_eq_true_eq] at h; omega⟩
      · exact ⟨Or.inr (Or.inl h), by omega⟩
  have hRp : ∀ u, pR.getLast? = some u → clsM m u = 0 := fun u hu =>
    (R_pair_iff m k u hk ((hmem_y' u).mp (by rw [hys'_eq]; simp [List.mem_of_getLast? hu]))).mp (hR_pair.1 u hu)
  have hRq : ∀ v, qR.head? = some v → clsM m v = 0 := fun v hv =>
    (R_pair_iff m k v hk ((hmem_y' v).mp (by rw [hys'_eq]; simp [List.mem_of_head? hv]))).mp (hR_pair.2 v hv)
  have hys_in_R : ys ∈ insR_all (clsM m) (m + 14 + k) ys' :=
    (insR_all_iff _ _ _ _).mpr ⟨pR, qR, hys'_eq, hys_split, hRp, hRq⟩
  have hys'_ch : chainOkM m ys' = true := by
    rw [hys'_eq]
    exact ((chainOkM_insert_non2 m (m + 14 + k) pR qR
      (fun u hu => by rw [hRp u hu]; decide)
      (fun v hv => by rw [hRq v hv]; decide)).mp (by rwa [← hys_split])).1
  have hnd_y' : ys'.Nodup := hnd_y.erase _
  have hL_in : 7 + k ∈ ys' := (hmem_y' _).mpr (Or.inr rfl)
  obtain ⟨pL, qL, hys'_split⟩ := mem_split_of_mem hL_in
  have hspL := nodup_split_erase hnd_y' hys'_split
  have hpR_f : stageSet m k (m + 14 + k) = false := by
    simp only [stageSet, decide_eq_false_iff_not]; omega
  have hpL_f : stageSet m k (7 + k) = false := by
    simp only [stageSet, decide_eq_false_iff_not]; omega
  have hxs_eq : xs = pL ++ qL := by
    have hfilt : (ys'.erase (7 + k)).filter (stageSet m k) = ys'.erase (7 + k) :=
      List.filter_eq_self.mpr fun x hx => by
        have hx' := hnd_y'.mem_erase_iff.mp hx
        rcases (hmem_y' x).mp hx'.2 with h | h
        · exact h
        · exact absurd h hx'.1
    rw [← hspL.1, ← hfilt, filter_erase_eq hpL_f, hys'_def, filter_erase_eq hpR_f, hf]
  have hL_pair := chainOkM_split_pair m (7 + k) pL qL (by rwa [← hys'_split])
  have hLp : ∀ u, pL.getLast? = some u → clsM m u ≠ 2 := fun u hu =>
    (L_pair_iff m k u hk ((hmem u).mp (by rw [hxs_eq]; simp [List.mem_of_getLast? hu]))).mp (hL_pair.1 u hu)
  have hLq : ∀ v, qL.head? = some v → clsM m v ≠ 2 := fun v hv =>
    (L_pair_iff m k v hk ((hmem v).mp (by rw [hxs_eq]; simp [List.mem_of_head? hv]))).mp (hL_pair.2 v hv)
  exact ⟨(insL_all_iff _ _ _ _).mpr ⟨pL, qL, hxs_eq, hys'_split, hLp, hLq⟩, hys_in_R⟩

lemma expand_spec (m : ℕ) : ∀ r : ℕ, r ≤ m → ∀ xs : List ℕ,
    xs.Nodup → (∀ x, x ∈ xs ↔ stageSet m (m - r) x = true) → chainOkM m xs = true →
    (expand m r xs).Nodup ∧
    ∀ zs : List ℕ, zs ∈ expand m r xs ↔
      (zs.Nodup ∧ (∀ x, x ∈ zs ↔ x < 2 * m + 21) ∧
       adjOkN (m + 6) zs = true ∧ zs.filter (stageSet m (m - r)) = xs) := by
  intro r
  induction r with
  | zero =>
    intro _ xs hnd hmem hch
    rw [Nat.sub_zero] at hmem ⊢
    have hfilt : xs.filter (stageSet m m) = xs :=
      List.filter_eq_self.mpr (fun x hx => (hmem x).mp hx)
    have hbd : ∀ x ∈ xs, x < 2 * m + 21 := by
      intro x hx; have := (hmem x).mp hx; simp only [stageSet, decide_eq_true_eq] at this; omega
    simp only [expand]
    split_ifs with h0
    · refine ⟨by simp, fun zs => ?_⟩
      simp only [List.mem_singleton]
      constructor
      · rintro rfl
        exact ⟨hnd, fun x => ⟨fun hx => hbd x hx, fun hx => (hmem x).mpr (stageSet_m m x hx)⟩,
          (adjOkN_iff_chain m zs hbd).mpr ⟨hch, h0.1, h0.2⟩, hfilt⟩
      · rintro ⟨_, hmz, _, hf⟩
        rw [← List.filter_eq_self.mpr (fun x hx => stageSet_m m x ((hmz x).mp hx)), hf]
    · refine ⟨by simp, fun zs => ?_⟩
      simp only [List.not_mem_nil, false_iff]
      rintro ⟨_, hmz, hadj, hf⟩
      rw [List.filter_eq_self.mpr (fun x hx => stageSet_m m x ((hmz x).mp hx))] at hf
      subst hf
      have := (adjOkN_iff_chain m zs hbd).mp hadj
      exact h0 ⟨this.2.1, this.2.2⟩
  | succ r ih =>
    intro hr xs hnd hmem hch
    set k := m - (r + 1) with hk_def
    have hk_lt : k < m := by omega
    have hk1 : m - r = k + 1 := by omega
    have hfilt_sub : ∀ zs : List ℕ,
        (zs.filter (stageSet m (m - r))).filter (stageSet m k) = zs.filter (stageSet m k) := by
      intro zs; rw [List.filter_filter]
      apply List.filter_congr; intro x _
      by_cases hx : stageSet m k x = true
      · have h2 : stageSet m (m - r) x = true := by
          rw [hk1]; exact (stageSet_succ_iff m k x hk_lt).mpr (Or.inl hx)
        simp [hx, h2]
      · simp [hx]
    refine ⟨?_, fun zs => ?_⟩
    · simp only [expand]
      have hxL_not : 7 + k ∉ xs := by
        intro h; have := (hmem _).mp h; simp only [stageSet, decide_eq_true_eq] at this; omega
      have hndL : (insL_all (clsM m) (7 + k) xs).Nodup := insL_all_nodup _ _ _ hxL_not
      rw [List.nodup_flatMap]
      refine ⟨fun ys' hys' => ?_, ?_⟩
      · have hxR_not' : m + 14 + k ∉ ys' := by
          obtain ⟨pL, qL, hxs_eq, hys'_eq, _, _⟩ := (insL_all_iff _ _ _ _).mp hys'
          intro h; rw [hys'_eq] at h
          have : m + 14 + k ∈ xs ∨ m + 14 + k = 7 + k := by
            rw [hxs_eq]; simp at h ⊢
            rcases h with h1 | h2 | h3
            · exact Or.inl h1
            · omega
            · exact Or.inr h3
          rcases this with hs | he
          · have := (hmem _).mp hs; simp only [stageSet, decide_eq_true_eq] at this; omega
          · omega
        have hndR : (insR_all (clsM m) (m + 14 + k) ys').Nodup := insR_all_nodup _ _ _ hxR_not'
        rw [List.nodup_flatMap]
        refine ⟨fun ys hys => ?_, ?_⟩
        · obtain ⟨_, _, hd, hm, hc, _, _⟩ := expand_step_fwd m k r hk_lt hk1 xs ys' ys hnd hmem hch hys' hys
          exact (ih (by omega) ys hd hm hc).1
        · exact hndR.imp_of_mem fun {y1 y2} hy1 hy2 hne zs hz1 hz2 => by
            obtain ⟨_, _, hd1, hm1, hc1, _, _⟩ := expand_step_fwd m k r hk_lt hk1 xs ys' y1 hnd hmem hch hys' hy1
            obtain ⟨_, _, hd2, hm2, hc2, _, _⟩ := expand_step_fwd m k r hk_lt hk1 xs ys' y2 hnd hmem hch hys' hy2
            exact hne (((ih (by omega) y1 hd1 hm1 hc1).2 zs).mp hz1 |>.2.2.2.symm.trans
              (((ih (by omega) y2 hd2 hm2 hc2).2 zs).mp hz2 |>.2.2.2))
      · exact hndL.imp_of_mem fun {ys1 ys2} hys1 hys2 hne zs hz1 hz2 => by
          simp only [List.mem_flatMap] at hz1 hz2
          rcases hz1 with ⟨y1, hy1, hzs1⟩
          rcases hz2 with ⟨y2, hy2, hzs2⟩
          obtain ⟨_, _, hd1, hm1, hc1, he1, _⟩ := expand_step_fwd m k r hk_lt hk1 xs ys1 y1 hnd hmem hch hys1 hy1
          obtain ⟨_, _, hd2, hm2, hc2, he2, _⟩ := expand_step_fwd m k r hk_lt hk1 xs ys2 y2 hnd hmem hch hys2 hy2
          have hy_eq : y1 = y2 := (((ih (by omega) y1 hd1 hm1 hc1).2 zs).mp hzs1 |>.2.2.2).symm.trans
            (((ih (by omega) y2 hd2 hm2 hc2).2 zs).mp hzs2 |>.2.2.2)
          exact hne (by rw [← he1, hy_eq, he2])
    · simp only [expand, List.mem_flatMap]
      constructor
      · rintro ⟨ys', hys', ys, hys, hzs⟩
        obtain ⟨_, _, hd, hm, hc, _, hfy⟩ := expand_step_fwd m k r hk_lt hk1 xs ys' ys hnd hmem hch hys' hys
        obtain ⟨hdz, hmz, hadj, hfz⟩ := ((ih (by omega) ys hd hm hc).2 zs).mp hzs
        exact ⟨hdz, hmz, hadj, by rw [← hfilt_sub zs, hfz, hfy]⟩
      · rintro ⟨hdz, hmz, hadj, hfx⟩
        set ys := zs.filter (stageSet m (m - r))
        have hnd_y : ys.Nodup := hdz.filter _
        have hmem_y : ∀ x, x ∈ ys ↔ stageSet m (m - r) x = true := fun x => by
          simp only [ys, List.mem_filter, hmz]
          exact ⟨fun h => h.2, fun h => ⟨by simp only [stageSet, decide_eq_true_eq] at h; omega, h⟩⟩
        have hch_y : chainOkM m ys = true :=
          chainOkM_filter_stage m (m - r) (by omega) zs (fun x hx => (hmz x).mp hx) hadj
        obtain ⟨hL, hR⟩ := expand_step_bwd m k r hk_lt hk1 xs ys hnd hmem hnd_y hmem_y hch_y
          (by rw [hfilt_sub zs, hfx])
        exact ⟨ys.erase (m + 14 + k), hL, ys, hR,
          ((ih (by omega) ys hnd_y hmem_y hch_y).2 zs).mpr ⟨hdz, hmz, hadj, rfl⟩⟩

/-! ### Part 4: Shift invariance of stage 0 and final recurrence proof -/

def shiftM (m x : ℕ) : ℕ :=
  if x < 7 then x else if x < 14 then x + m else x + 2 * m

lemma shiftM_inj (m : ℕ) : Function.Injective (shiftM m) := by
  intro x y h; unfold shiftM at h; split_ifs at h <;> omega

lemma clsM_shiftM (m x : ℕ) (hx : x < 21) : clsM m (shiftM m x) = clsM 0 x := by
  unfold clsM shiftM; split_ifs <;> first | rfl | omega

lemma chainOkM_shiftM (m : ℕ) (l : List ℕ) (hb : ∀ x ∈ l, x < 21) :
    chainOkM m (l.map (shiftM m)) = chainOkM 0 l := by
  induction l with
  | nil => simp [chainOkM]
  | cons x rest ih =>
    cases rest with
    | nil => simp [chainOkM]
    | cons y ys =>
      have hx : x < 21 := hb x (by simp)
      have hy : y < 21 := hb y (by simp)
      have hiff : (shiftM m x + (m + 6) < shiftM m y ∨ shiftM m y + (m + 6) < shiftM m x) ↔
          (x + (0 + 6) < y ∨ y + (0 + 6) < x) := by
        unfold shiftM; split_ifs <;> omega
      have hpair : ((clsM m (shiftM m x) != 2 && clsM m (shiftM m y) != 2) ||
          decide (shiftM m x + (m + 6) < shiftM m y ∨ shiftM m y + (m + 6) < shiftM m x)) =
          ((clsM 0 x != 2 && clsM 0 y != 2) || decide (x + (0 + 6) < y ∨ y + (0 + 6) < x)) := by
        rw [clsM_shiftM m x hx, clsM_shiftM m y hy, decide_eq_decide.mpr hiff]
      have htail := ih (fun z hz => hb z (List.mem_cons_of_mem x hz))
      simp only [List.map_cons, chainOkM] at htail ⊢
      rw [hpair, htail]

lemma stageSet0_shift (m x : ℕ) :
    stageSet m 0 x = true ↔ ∃ y < 21, shiftM m y = x := by
  simp only [stageSet, decide_eq_true_eq]
  constructor
  · intro h
    by_cases h1 : x < 7
    · exact ⟨x, by omega, by simp [shiftM, h1]⟩
    · by_cases h2 : x < m + 14
      · exact ⟨x - m, by omega, by unfold shiftM; split_ifs <;> omega⟩
      · exact ⟨x - 2 * m, by omega, by unfold shiftM; split_ifs <;> omega⟩
  · rintro ⟨y, hy, rfl⟩; unfold shiftM; split_ifs <;> omega

def toNatList {N : ℕ} (p : Equiv.Perm (Fin N)) : List ℕ :=
  List.ofFn (fun i => (p i).val)

lemma toNatList_inj {N : ℕ} : Function.Injective (@toNatList N) := by
  intro p q h
  ext i
  have := congrArg (fun l => l.getD i.val 0) h
  simpa [toNatList, List.getD_eq_getElem?_getD, i.isLt] using this

lemma toNatList_nodup {N : ℕ} (p : Equiv.Perm (Fin N)) : (toNatList p).Nodup := by
  rw [toNatList, List.nodup_ofFn]
  intro i j h
  exact p.injective (Fin.ext h)

lemma toNatList_mem_iff {N : ℕ} (p : Equiv.Perm (Fin N)) (x : ℕ) :
    x ∈ toNatList p ↔ x < N := by
  simp only [toNatList, List.mem_ofFn]
  constructor
  · rintro ⟨i, rfl⟩; exact (p i).isLt
  · intro hx; exact ⟨p.symm ⟨x, hx⟩, by simp⟩

lemma exists_perm_of_list {N : ℕ} (l : List ℕ) (hnd : l.Nodup) (hmem : ∀ x, x ∈ l ↔ x < N) :
    ∃ p : Equiv.Perm (Fin N), toNatList p = l := by
  have hlen : l.length = N := by
    have hs : l.toFinset = (Finset.univ : Finset (Fin N)).image Fin.val := by
      ext x; simp [List.mem_toFinset, hmem, Fin.exists_iff]
    have hc := congrArg Finset.card hs
    rw [List.toFinset_card_of_nodup hnd,
      Finset.card_image_of_injective _ Fin.val_injective, Finset.card_fin] at hc
    exact hc
  let f : Fin N → Fin N := fun i => ⟨l[i.val]'(by omega), (hmem _).mp (List.getElem_mem _)⟩
  have hfinj : Function.Injective f := by
    intro i j h
    have hv : l[i.val]'(by omega) = l[j.val]'(by omega) := congrArg Fin.val h
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hv)
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj), ?_⟩
  apply List.ext_getElem
  · simp [toNatList, hlen]
  · intro i h1 h2; simp [toNatList, f]

lemma adjOkN_toNatList_iff {n : ℕ} (p : Equiv.Perm (Fin (2 * n + 9))) :
    adjOkN n (toNatList p) = true ↔
      ∀ i j : Fin (2 * n + 9), j.val + 1 = i.val →
        (n : ℤ) < |((p i).val : ℤ) - ((p j).val : ℤ)| := by
  have hget : ∀ (l : List ℕ), adjOkN n l = true ↔
      ∀ (i j : ℕ) (hi : i < l.length) (hj : j < l.length), j + 1 = i →
        l[j] + n < l[i] ∨ l[i] + n < l[j] := by
    intro l
    induction l with
    | nil => simp [adjOkN]
    | cons x rest ih =>
      cases rest with
      | nil => simp [adjOkN]
      | cons y ys =>
        simp only [adjOkN, Bool.and_eq_true, decide_eq_true_eq, ih]
        constructor
        · rintro ⟨hxy, hrest⟩ i j hi hj hji
          cases j with
          | zero =>
            have : i = 1 := by omega
            subst this; simpa using hxy
          | succ j' =>
            have hi' : i = j' + 2 := by omega
            subst hi'
            exact hrest (j' + 1) j' (by simp at hi ⊢; omega) (by simp at hj ⊢; omega) rfl
        · intro h
          refine ⟨?_, fun i j hi hj hji => ?_⟩
          · have h0 := h 1 0 (by simp) (by simp) rfl
            simpa using h0
          · exact h (i + 1) (j + 1) (by simp at hi ⊢; omega) (by simp at hj ⊢; omega) (by omega)
  rw [hget]
  constructor
  · intro h i j hji
    have hp := h i.val j.val (by simp [toNatList]; omega) (by simp [toNatList]; omega) hji
    simp only [toNatList, List.getElem_ofFn, Fin.eta] at hp
    rw [lt_abs]; omega
  · intro h i j hi hj hji
    simp only [toNatList, List.length_ofFn] at hi hj
    have hp := h ⟨i, hi⟩ ⟨j, hj⟩ hji
    simp only [toNatList, List.getElem_ofFn, Fin.eta]
    rw [lt_abs] at hp; omega

def stage0Finset : Finset (Equiv.Perm (Fin 21)) :=
  Finset.univ.filter fun p => chainOkM 0 (toNatList p) = true

lemma stage0_counts (p : Equiv.Perm (Fin 21)) :
    let w := (toNatList p).map (clsM 0)
    w.count 0 = 7 ∧ w.count 1 = 7 ∧ w.count 2 = 7 := by
  have hcnt : ∀ c : Fin 3, ((toNatList p).map (clsM 0)).count c =
      ((Finset.range 21).filter (fun x => clsM 0 x = c)).card := by
    intro c
    have hl : ((toNatList p).map (clsM 0)).count c =
        ((toNatList p).filter (fun x => clsM 0 x == c)).length := by
      simp only [List.count_eq_length_filter, List.filter_map, List.length_map]; rfl
    rw [hl, ← List.toFinset_card_of_nodup ((toNatList_nodup p).filter _)]
    congr 1; ext x; simp [List.mem_toFinset, toNatList_mem_iff]
  dsimp only
  rw [hcnt 0, hcnt 1, hcnt 2]
  decide

lemma cCC_of_chainOk0 (l : List ℕ) (h : chainOkM 0 l = true) (hb : ∀ x ∈ l, x < 21) :
    cCC (l.map (clsM 0)) = false := by
  induction l with
  | nil => simp [cCC]
  | cons x rest ih =>
    cases rest with
    | nil => simp [cCC]
    | cons y ys =>
      simp only [chainOkM, Bool.and_eq_true, List.map_cons] at h ⊢
      have hne : ¬ (clsM 0 x = 2 ∧ clsM 0 y = 2) := by
        rintro ⟨hx2, hy2⟩
        have hx := hb x (by simp); have hy := hb y (by simp)
        have hbad := h.1
        simp only [hx2, hy2] at hbad
        unfold clsM at hx2 hy2
        split_ifs at hx2 hy2 <;> simp_all <;> omega
      have htail := ih h.2 (fun z hz => hb z (List.mem_cons_of_mem x hz))
      cases hcx : clsM 0 x <;> cases hcy : clsM 0 y <;> simp_all [cCC]

lemma a_shift_eq_sum (m : ℕ) :
    (a (m + 6) : ℤ) =
      ∑ p ∈ stage0Finset,
        let w := (toNatList p).map (clsM 0)
        FZ m (cAA w) (cBB w) (cAB w) (cEA w) (cEB w) := by
  let validF : Finset (List ℕ) :=
    (Finset.univ.filter (fun q : Equiv.Perm (Fin (2 * (m + 6) + 9)) =>
      ∀ i j : Fin (2 * (m + 6) + 9), j.val + 1 = i.val →
        ((m + 6 : ℕ) : ℤ) < |((q i).val : ℤ) - ((q j).val : ℤ)|)).image toNatList
  have ha_eq : a (m + 6) = validF.card := by
    exact (Finset.card_image_of_injective _ toNatList_inj).symm
  have hN : 2 * (m + 6) + 9 = 2 * m + 21 := by omega
  have hvalid_mem : ∀ zs, zs ∈ validF ↔
      zs.Nodup ∧ (∀ x, x ∈ zs ↔ x < 2 * m + 21) ∧ adjOkN (m + 6) zs = true := by
    intro zs
    constructor
    · intro h
      rcases Finset.mem_image.mp h with ⟨q, hq, rfl⟩
      have hq' := (Finset.mem_filter.mp hq).2
      exact ⟨toNatList_nodup q, fun x => (toNatList_mem_iff q x).trans (by rw [hN]),
        (adjOkN_toNatList_iff q).mpr hq'⟩
    · rintro ⟨hnd, hmz, hadj⟩
      obtain ⟨q, rfl⟩ := exists_perm_of_list (N := 2 * (m + 6) + 9) zs hnd (fun x => (hmz x).trans (by rw [hN]))
      exact Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (adjOkN_toNatList_iff q).mp hadj⟩, rfl⟩
  let fiber (p : Equiv.Perm (Fin 21)) : Finset (List ℕ) :=
    (expand m m ((toNatList p).map (shiftM m))).toFinset
  have hp_props : ∀ p ∈ stage0Finset,
      let xs := (toNatList p).map (shiftM m)
      xs.Nodup ∧ (∀ x, x ∈ xs ↔ stageSet m 0 x = true) ∧ chainOkM m xs = true := by
    intro p hp
    simp only [stage0Finset, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    refine ⟨(toNatList_nodup p).map (shiftM_inj m), fun x => ?_, ?_⟩
    · rw [List.mem_map, stageSet0_shift]
      constructor
      · rintro ⟨y, hy, rfl⟩; exact ⟨y, (toNatList_mem_iff p y).mp hy, rfl⟩
      · rintro ⟨y, hy, rfl⟩; exact ⟨y, (toNatList_mem_iff p y).mpr hy, rfl⟩
    · rw [chainOkM_shiftM m _ (fun y hy => (toNatList_mem_iff p y).mp hy)]; exact hp
  have hunion : validF = stage0Finset.biUnion fiber := by
    ext zs
    rw [hvalid_mem, Finset.mem_biUnion]
    constructor
    · rintro ⟨hnd, hmz, hadj⟩
      let xs := zs.filter (stageSet m 0)
      have hxs_nd : xs.Nodup := hnd.filter _
      have hxs_mem : ∀ x, x ∈ xs ↔ stageSet m 0 x = true := fun x => by
        simp only [xs, List.mem_filter, hmz]
        exact ⟨fun h => h.2, fun h => ⟨by simp only [stageSet, decide_eq_true_eq] at h; omega, h⟩⟩
      have hxs_ch : chainOkM m xs = true :=
        chainOkM_filter_stage m 0 (Nat.zero_le m) zs (fun x hx => (hmz x).mp hx) hadj
      let unshift (x : ℕ) : ℕ := if x < 7 then x else if x < m + 14 then x - m else x - 2 * m
      let l := xs.map unshift
      have hl_shift : l.map (shiftM m) = xs := by
        simp only [l, List.map_map]
        calc xs.map (shiftM m ∘ unshift) = xs.map id := by
              apply List.map_congr_left; intro x hx
              have := (hxs_mem x).mp hx; simp only [stageSet, decide_eq_true_eq] at this
              simp only [Function.comp_def, id_eq, shiftM, unshift]; split_ifs <;> omega
          _ = xs := List.map_id xs
      have hl_nd : l.Nodup := by
        have := hxs_nd; rw [← hl_shift] at this; exact List.Nodup.of_map _ this
      have hl_mem : ∀ y, y ∈ l ↔ y < 21 := by
        intro y; simp only [l, List.mem_map]
        constructor
        · rintro ⟨x, hx, rfl⟩
          have := (hxs_mem x).mp hx; simp only [stageSet, decide_eq_true_eq] at this
          simp only [unshift]; split_ifs <;> omega
        · intro hy
          refine ⟨shiftM m y, (hxs_mem _).mpr ((stageSet0_shift m _).mpr ⟨y, hy, rfl⟩), ?_⟩
          simp only [shiftM, unshift]; split_ifs <;> omega
      obtain ⟨p, hp_eq⟩ := exists_perm_of_list l hl_nd hl_mem
      have hp_mem : p ∈ stage0Finset := by
        simp only [stage0Finset, Finset.mem_filter, Finset.mem_univ, true_and, hp_eq]
        rw [← chainOkM_shiftM m l (fun y hy => (hl_mem y).mp hy), hl_shift]; exact hxs_ch
      refine ⟨p, hp_mem, ?_⟩
      simp only [fiber, List.mem_toFinset]
      have hpr := hp_props p hp_mem
      exact ((expand_spec m m le_rfl _ hpr.1 (by rw [Nat.sub_self]; exact hpr.2.1) hpr.2.2).2 zs).mpr
        ⟨hnd, hmz, hadj, by rw [hp_eq, hl_shift, Nat.sub_self]⟩
    · rintro ⟨p, hp, hzs⟩
      simp only [fiber, List.mem_toFinset] at hzs
      have hpr := hp_props p hp
      have := ((expand_spec m m le_rfl _ hpr.1 (by rw [Nat.sub_self]; exact hpr.2.1) hpr.2.2).2 zs).mp hzs
      exact ⟨this.1, this.2.1, this.2.2.1⟩
  have hdisj : (stage0Finset : Set (Equiv.Perm (Fin 21))).PairwiseDisjoint fiber := by
    intro p1 hp1 p2 hp2 hne
    simp only [Function.onFun, Finset.disjoint_left]
    intro zs hz1 hz2
    simp only [fiber, List.mem_toFinset] at hz1 hz2
    have h1 := hp_props p1 hp1; have h2 := hp_props p2 hp2
    have e1 := ((expand_spec m m le_rfl _ h1.1 (by rw [Nat.sub_self]; exact h1.2.1) h1.2.2).2 zs).mp hz1 |>.2.2.2
    have e2 := ((expand_spec m m le_rfl _ h2.1 (by rw [Nat.sub_self]; exact h2.2.1) h2.2.2).2 zs).mp hz2 |>.2.2.2
    have hmap : (toNatList p1).map (shiftM m) = (toNatList p2).map (shiftM m) := e1.symm.trans e2
    exact hne (toNatList_inj (List.map_injective_iff.mpr (shiftM_inj m) hmap))
  rw [ha_eq, hunion, Finset.card_biUnion hdisj, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro p hp
  have hpr := hp_props p hp
  have hnd_e := (expand_spec m m le_rfl _ hpr.1 (by rw [Nat.sub_self]; exact hpr.2.1) hpr.2.2).1
  have hcls : ((toNatList p).map (shiftM m)).map (clsM m) = (toNatList p).map (clsM 0) := by
    rw [List.map_map]; apply List.map_congr_left
    intro y hy; exact clsM_shiftM m y ((toNatList_mem_iff p y).mp hy)
  have hne : (toNatList p).map (clsM 0) ≠ [] := by simp [toNatList]
  calc (((fiber p).card : ℕ) : ℤ)
      = ((expand m m ((toNatList p).map (shiftM m))).length : ℤ) := by
          simp [fiber, List.toFinset_card_of_nodup hnd_e]
    _ = countG m (((toNatList p).map (shiftM m)).map (clsM m)) := expand_length m m le_rfl _
    _ = countG m ((toNatList p).map (clsM 0)) := by rw [hcls]
    _ = FZ m (cAA ((toNatList p).map (clsM 0))) (cBB ((toNatList p).map (clsM 0)))
          (cAB ((toNatList p).map (clsM 0))) (cEA ((toNatList p).map (clsM 0)))
          (cEB ((toNatList p).map (clsM 0))) := countG_eq_FZ m _ hne

end OMA.P_oeis_a179967_R1_H2_R1_H1

open OMA.P_oeis_a179967_R1_H2_R1_H1 OMA.S_oeis_a179967 in
theorem OMA.solution : OMA.R_oeis_a179967_R1_H2_R1.H1 := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 11 := ⟨n - 11, by omega⟩
  have hz : (a (m + 11) : ℤ) - 80 * (a (m + 10) : ℤ) + 2508 * (a (m + 9) : ℤ)
      - 38336 * (a (m + 8) : ℤ) + 283840 * (a (m + 7) : ℤ) - 806400 * (a (m + 6) : ℤ) = 0 := by
    rw [show m + 11 = (m + 5) + 6 by omega, show m + 10 = (m + 4) + 6 by omega,
        show m + 9 = (m + 3) + 6 by omega, show m + 8 = (m + 2) + 6 by omega,
        show m + 7 = (m + 1) + 6 by omega]
    rw [a_shift_eq_sum (m + 5), a_shift_eq_sum (m + 4), a_shift_eq_sum (m + 3),
        a_shift_eq_sum (m + 2), a_shift_eq_sum (m + 1), a_shift_eq_sum m]
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro p hp
    have hch : chainOkM 0 (toNatList p) = true := (Finset.mem_filter.mp hp).2
    have hcc : cCC ((toNatList p).map (clsM 0)) = false :=
      cCC_of_chainOk0 _ hch (fun x hx => (toNatList_mem_iff p x).mp hx)
    obtain ⟨h0, h1, h2⟩ := stage0_counts p
    obtain ⟨hS, hE⟩ := sum_eq_eight _ h0 h1 h2 hcc
    exact step_rec_Z m _ _ _ _ _ hS hE
  have hq : ((a (m + 11) : ℤ) - 80 * (a (m + 10) : ℤ) + 2508 * (a (m + 9) : ℤ)
      - 38336 * (a (m + 8) : ℤ) + 283840 * (a (m + 7) : ℤ) - 806400 * (a (m + 6) : ℤ) : ℚ) = 0 := by
    exact_mod_cast hz
  have s1 : m + 11 - 1 = m + 10 := by omega
  have s2 : m + 11 - 2 = m + 9 := by omega
  have s3 : m + 11 - 3 = m + 8 := by omega
  have s4 : m + 11 - 4 = m + 7 := by omega
  have s5 : m + 11 - 5 = m + 6 := by omega
  rw [s1, s2, s3, s4, s5]
  push_cast at hq
  linarith
