import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1

/-!
# Proof of `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H4.R1.H2.R1.H1.R1.H3.R1.H3.R1.H1.R1.H2.R1.H2`

Closes `|L_3| = 12`, `Δ_3 = 4`, `[6,6,6,6,6,3,3]`, `|P| = 6`, `n_3 = 1` (`6625` canonical tuples:
`6580` via `close_of_checkSched6` + `detZeroBon`, `42` via shared-triple `close_of_checkSched6T2`, and `3` via Mode 2).
-/

namespace E19H1R1H2H2

open Finset E19BatchAEngine E19H1Infra E19H1Closers1 E19H1P6Shared
open scoped Classical

private inductive WTree
  | L (v : ℕ)
  | N (k : ℕ) (lo hi : WTree)

open WTree

private def nl (k a b : ℕ) : WTree := N k (L a) (L b)

private def WTree.get : WTree → ℕ → ℕ
  | L v, _ => v
  | N k lo hi, x => if Nat.blt x k then lo.get x else hi.get x

private def bitAt (x i : ℕ) : Bool :=
  Nat.beq ((x / 2 ^ i) % 2) 1

private def pop7 (x : ℕ) : ℕ :=
  (if bitAt x 0 then 1 else 0) + (if bitAt x 1 then 1 else 0) +
  (if bitAt x 2 then 1 else 0) + (if bitAt x 3 then 1 else 0) +
  (if bitAt x 4 then 1 else 0) + (if bitAt x 5 then 1 else 0) +
  (if bitAt x 6 then 1 else 0)

private def fut7 (x t : ℕ) : ℕ :=
  (if Nat.blt t 1 && bitAt x 1 then 1 else 0) +
  (if Nat.blt t 2 && bitAt x 2 then 1 else 0) +
  (if Nat.blt t 3 && bitAt x 3 then 1 else 0) +
  (if Nat.blt t 4 && bitAt x 4 then 1 else 0) +
  (if Nat.blt t 5 && bitAt x 5 then 1 else 0) +
  (if Nat.blt t 6 && bitAt x 6 then 1 else 0)

private def stateDeg (k : ℕ) : ℕ :=
  match k with
  | 0 => 0
  | 1 | 2 | 3 | 4 | 5 | 6 | 7 => 1
  | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 => 2
  | _ => 3

private def stateU (k : ℕ) : ℕ :=
  match k with
  | 0 => 0
  | 1 => 1 | 2 => 2 | 3 => 4 | 4 => 8 | 5 => 16 | 6 => 32 | 7 => 64
  | 8 => 3 | 9 => 5 | 10 => 9 | 11 => 17 | 12 => 33 | 13 => 65
  | 14 => 6 | 15 => 10 | 16 => 18 | 17 => 34 | 18 => 66
  | 19 => 12 | 20 => 20 | 21 => 36 | 22 => 68
  | 23 => 24 | 24 => 40 | 25 => 72
  | 26 => 48 | 27 => 80 | 28 => 96
  | _ => 0

private def uToK (u : ℕ) : ℕ :=
  match u with
  | 0 => 0
  | 1 => 1 | 2 => 2 | 4 => 3 | 8 => 4 | 16 => 5 | 32 => 6 | 64 => 7
  | 3 => 8 | 5 => 9 | 9 => 10 | 17 => 11 | 33 => 12 | 65 => 13
  | 6 => 14 | 10 => 15 | 18 => 16 | 34 => 17 | 66 => 18
  | 12 => 19 | 20 => 20 | 36 => 21 | 68 => 22
  | 24 => 23 | 40 => 24 | 72 => 25
  | 48 => 26 | 80 => 27 | 96 => 28
  | _ => 29

private def perm20 (pid t : ℕ) : ℕ :=
  match pid with
  | 0 => match t with | 0 => 2 | 1 => 3 | 2 => 4 | 3 => 0 | 4 => 1 | 5 => 5 | 6 => 6 | _ => 0
  | 1 => match t with | 0 => 1 | 1 => 3 | 2 => 4 | 3 => 0 | 4 => 2 | 5 => 5 | 6 => 6 | _ => 0
  | 2 => match t with | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 0 | 4 => 3 | 5 => 5 | 6 => 6 | _ => 0
  | 3 => match t with | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 0 | 4 => 4 | 5 => 5 | 6 => 6 | _ => 0
  | 4 => match t with | 0 => 0 | 1 => 3 | 2 => 4 | 3 => 1 | 4 => 2 | 5 => 5 | 6 => 6 | _ => 0
  | 5 => match t with | 0 => 0 | 1 => 2 | 2 => 4 | 3 => 1 | 4 => 3 | 5 => 5 | 6 => 6 | _ => 0
  | 6 => match t with | 0 => 0 | 1 => 2 | 2 => 3 | 3 => 1 | 4 => 4 | 5 => 5 | 6 => 6 | _ => 0
  | 7 => match t with | 0 => 0 | 1 => 1 | 2 => 4 | 3 => 2 | 4 => 3 | 5 => 5 | 6 => 6 | _ => 0
  | 8 => match t with | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 2 | 4 => 4 | 5 => 5 | 6 => 6 | _ => 0
  | 9 => match t with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 5 | 6 => 6 | _ => 0
  | 10 => match t with | 0 => 2 | 1 => 3 | 2 => 4 | 3 => 0 | 4 => 1 | 5 => 6 | 6 => 5 | _ => 0
  | 11 => match t with | 0 => 1 | 1 => 3 | 2 => 4 | 3 => 0 | 4 => 2 | 5 => 6 | 6 => 5 | _ => 0
  | 12 => match t with | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 0 | 4 => 3 | 5 => 6 | 6 => 5 | _ => 0
  | 13 => match t with | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 0 | 4 => 4 | 5 => 6 | 6 => 5 | _ => 0
  | 14 => match t with | 0 => 0 | 1 => 3 | 2 => 4 | 3 => 1 | 4 => 2 | 5 => 6 | 6 => 5 | _ => 0
  | 15 => match t with | 0 => 0 | 1 => 2 | 2 => 4 | 3 => 1 | 4 => 3 | 5 => 6 | 6 => 5 | _ => 0
  | 16 => match t with | 0 => 0 | 1 => 2 | 2 => 3 | 3 => 1 | 4 => 4 | 5 => 6 | 6 => 5 | _ => 0
  | 17 => match t with | 0 => 0 | 1 => 1 | 2 => 4 | 3 => 2 | 4 => 3 | 5 => 6 | 6 => 5 | _ => 0
  | 18 => match t with | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 2 | 4 => 4 | 5 => 6 | 6 => 5 | _ => 0
  | 19 => match t with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 6 | 6 => 5 | _ => 0
  | _ => t

private def qPairs6 (m : ℕ) : ℕ :=
  match m with | 0 => 6 | 1 => 4 | 2 => 2 | 3 => 1 | _ => 0

private def qPairs3 (m : ℕ) : ℕ :=
  match m with | 0 => 3 | 1 => 1 | _ => 0

private def qTri6 (m : ℕ) : ℕ :=
  if Nat.beq m 0 then 2 else if Nat.beq m 1 then 1 else 0

private def qTri3 (m : ℕ) : ℕ :=
  if Nat.beq m 0 then 1 else 0

private def idx6 (k0 k1 k2 k3 k4 k5 : ℕ) : ℕ :=
  ((((k0 * 29 + k1) * 29 + k2) * 29 + k3) * 29 + k4) * 29 + k5

private def cntBit6 (u0 u1 u2 u3 u4 u5 c : ℕ) : ℕ :=
  (if bitAt u0 c then 1 else 0) + (if bitAt u1 c then 1 else 0) +
  (if bitAt u2 c then 1 else 0) + (if bitAt u3 c then 1 else 0) +
  (if bitAt u4 c then 1 else 0) + (if bitAt u5 c then 1 else 0)

private def cntBoth6 (u0 u1 u2 u3 u4 u5 c d : ℕ) : ℕ :=
  (if bitAt u0 c && bitAt u0 d then 1 else 0) +
  (if bitAt u1 c && bitAt u1 d then 1 else 0) +
  (if bitAt u2 c && bitAt u2 d then 1 else 0) +
  (if bitAt u3 c && bitAt u3 d then 1 else 0) +
  (if bitAt u4 c && bitAt u4 d then 1 else 0) +
  (if bitAt u5 c && bitAt u5 d then 1 else 0)

private def allRange (lo hi : ℕ) (f : ℕ → Bool) : Bool :=
  if hi ≤ lo then true
  else f lo && allRange (lo + 1) hi f
termination_by hi - lo

private lemma allRange_spec (lo hi : ℕ) (f : ℕ → Bool) (h : allRange lo hi f = true) :
    ∀ x, lo ≤ x → x < hi → f x = true := by
  intro x hlo hhi
  induction hn : hi - lo generalizing lo with
  | zero => omega
  | succ m ih =>
    unfold allRange at h
    rw [if_neg (by omega)] at h
    simp only [Bool.and_eq_true] at h
    rcases eq_or_lt_of_le hlo with rfl | hlt
    · exact h.1
    · exact ih (lo + 1) h.2 (by omega) (by omega)

private lemma nat_beq_eq_true (a b : ℕ) : Nat.beq a b = true ↔ a = b :=
  ⟨Nat.beq_eq.mp, fun h => h ▸ Nat.beq_refl a⟩

private lemma nat_ble_eq_true (a b : ℕ) : Nat.ble a b = true ↔ a ≤ b :=
  ⟨Nat.le_of_ble_eq_true, Nat.ble_eq_true_of_le⟩

private lemma nat_blt_eq_true (a b : ℕ) : Nat.blt a b = true ↔ a < b := by
  unfold Nat.blt; exact nat_ble_eq_true (a + 1) b

private lemma bitAt_lt128 (a : ℕ) (_ha : a < 128) (t : Fin 7) :
    bitAt a t.1 = true ↔ (a / 2 ^ t.1) % 2 = 1 := by
  unfold bitAt; exact nat_beq_eq_true _ _

private lemma pop7_eq_card (a : ℕ) (_ha : a < 128) :
    pop7 a = (univ.filter fun t : Fin 7 => bitAt a t.1 = true).card := by
  have h : (univ.filter fun t : Fin 7 => bitAt a t.1 = true).card =
      ∑ t : Fin 7, if bitAt a t.1 = true then 1 else 0 := by
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
  rw [h, Fin.sum_univ_seven]; rfl

private lemma fut7_eq_card (a : ℕ) (_ha : a < 128) (t : Fin 7) :
    fut7 a t.1 = (univ.filter fun t' : Fin 7 => t.1 < t'.1 ∧ bitAt a t'.1 = true).card := by
  have h : (univ.filter fun t' : Fin 7 => t.1 < t'.1 ∧ bitAt a t'.1 = true).card =
      ∑ t' : Fin 7, if Nat.blt t.1 t'.1 && bitAt a t'.1 then 1 else 0 := by
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
    congr 1; ext t'
    simp only [mem_filter, mem_univ, true_and, Bool.and_eq_true, nat_blt_eq_true]
  rw [h, Fin.sum_univ_seven]
  have h0 : (Nat.blt t.1 0 && bitAt a 0) = false := by
    have : Nat.blt t.1 0 = false := by cases t.1 <;> rfl
    rw [this]; rfl
  simp only [Fin.val_zero, h0, Bool.false_eq_true, ↓reduceIte, zero_add]; rfl

private lemma perm20_lt7 (pid : ℕ) (hpid : pid < 20) (t : Fin 7) : perm20 pid t.1 < 7 := by
  have h : ∀ (p : Fin 20) (r : Fin 7), perm20 p.1 r.1 < 7 := by decide +kernel
  exact h ⟨pid, hpid⟩ t

private lemma perm20_inj (pid : ℕ) (hpid : pid < 20) :
    ∀ t1 t2 : Fin 7, perm20 pid t1.1 = perm20 pid t2.1 → t1 = t2 := by
  have h : ∀ (p : Fin 20) (t1 t2 : Fin 7), perm20 p.1 t1.1 = perm20 p.1 t2.1 → t1 = t2 := by decide +kernel
  exact h ⟨pid, hpid⟩

private lemma perm20_lt5_iff (pid : ℕ) (hpid : pid < 20) (t : Fin 7) :
    perm20 pid t.1 < 5 ↔ t.1 < 5 := by
  have h : ∀ (p : Fin 20) (r : Fin 7), perm20 p.1 r.1 < 5 ↔ r.1 < 5 := by decide +kernel
  exact h ⟨pid, hpid⟩ t

-- Base-8 packed prefix counts for 6 vertices:
-- bit 0..2: cnt(s <= 1) (<= 6 < 8)
-- bit 3..5: cnt(s <= 2)
-- bit 6..8: cnt(s <= 3)
-- bit 9..11: cnt(s <= 4)
-- bit 12..14: cnt(s <= 5)
-- bit 15+: cnt(s == 0) (must be 0, i.e. v < 32768)
private def dSc6 (s : ℕ) : ℕ :=
  match s with
  | 0 => 32768
  | 1 => 4681   -- 1 + 8 + 64 + 512 + 4096
  | 2 => 4680   -- 8 + 64 + 512 + 4096
  | 3 => 4672   -- 64 + 512 + 4096
  | 4 => 4608   -- 512 + 4096
  | 5 => 4096
  | _ => 0

private def stairOk6Fast (b0 b1 b2 b3 b4 b5 : Bool) (s0 s1 s2 s3 s4 s5 : ℕ) : Bool :=
  let v := (if b0 then dSc6 s0 else 0) + (if b1 then dSc6 s1 else 0) +
           (if b2 then dSc6 s2 else 0) + (if b3 then dSc6 s3 else 0) +
           (if b4 then dSc6 s4 else 0) + (if b5 then dSc6 s5 else 0)
  Nat.blt v 32768 && Nat.ble (v % 8) 1 && Nat.ble ((v / 8) % 8) 2 &&
  Nat.ble ((v / 64) % 8) 3 && Nat.ble ((v / 512) % 8) 4 && Nat.ble (v / 4096) 5

private lemma base8_bounds (c1 c2 c3 c4 c5 : ℕ)
    (h1 : c1 ≤ 6) (h2 : c2 ≤ 6) (h3 : c3 ≤ 6) (h4 : c4 ≤ 6) (h5 : c5 ≤ 6)
    (hv1 : (c1 + 8 * c2 + 64 * c3 + 512 * c4 + 4096 * c5) % 8 ≤ 1)
    (hv2 : (c1 + 8 * c2 + 64 * c3 + 512 * c4 + 4096 * c5) / 8 % 8 ≤ 2)
    (hv3 : (c1 + 8 * c2 + 64 * c3 + 512 * c4 + 4096 * c5) / 64 % 8 ≤ 3)
    (hv4 : (c1 + 8 * c2 + 64 * c3 + 512 * c4 + 4096 * c5) / 512 % 8 ≤ 4)
    (hv5 : (c1 + 8 * c2 + 64 * c3 + 512 * c4 + 4096 * c5) / 4096 ≤ 5) :
    c1 ≤ 1 ∧ c2 ≤ 2 ∧ c3 ≤ 3 ∧ c4 ≤ 4 ∧ c5 ≤ 5 := by
  refine ⟨by omega, by omega, by omega, by omega, by omega⟩

private lemma add6_lt_each (a b c d e f M : ℕ) (h : a + b + c + d + e + f < M) :
    a < M ∧ b < M ∧ c < M ∧ d < M ∧ e < M ∧ f < M := by
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

private lemma stairOk6Fast_imp (b0 b1 b2 b3 b4 b5 : Bool) (s0 s1 s2 s3 s4 s5 : ℕ)
    (h : stairOk6Fast b0 b1 b2 b3 b4 b5 s0 s1 s2 s3 s4 s5 = true) :
    ∀ k : ℕ, ((if b0 && Nat.ble s0 k then 1 else 0) + (if b1 && Nat.ble s1 k then 1 else 0) +
              (if b2 && Nat.ble s2 k then 1 else 0) + (if b3 && Nat.ble s3 k then 1 else 0) +
              (if b4 && Nat.ble s4 k then 1 else 0) + (if b5 && Nat.ble s5 k then 1 else 0)) ≤ k := by
  have hd_pos : ∀ (b : Bool) (s : ℕ), 1 ≤ s →
      (if b then dSc6 s else 0) =
        (if b && Nat.ble s 1 then 1 else 0) +
        8 * (if b && Nat.ble s 2 then 1 else 0) +
        64 * (if b && Nat.ble s 3 then 1 else 0) +
        512 * (if b && Nat.ble s 4 then 1 else 0) +
        4096 * (if b && Nat.ble s 5 then 1 else 0) := by
    intro b s hs
    cases b
    · rfl
    · match s, hs with
      | 1, _ => decide
      | 2, _ => decide
      | 3, _ => decide
      | 4, _ => decide
      | 5, _ => decide
      | n + 6, _ =>
        have h1 : Nat.ble (n + 6) 1 = false := by cases n <;> rfl
        have h2 : Nat.ble (n + 6) 2 = false := by cases n <;> rfl
        have h3 : Nat.ble (n + 6) 3 = false := by cases n <;> rfl
        have h4 : Nat.ble (n + 6) 4 = false := by cases n <;> rfl
        have h5 : Nat.ble (n + 6) 5 = false := by cases n <;> rfl
        simp [dSc6, h1, h2, h3, h4, h5]
  unfold stairOk6Fast at h
  simp only [Bool.and_eq_true, nat_blt_eq_true, nat_ble_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hv_lt, hv1⟩, hv2⟩, hv3⟩, hv4⟩, hv5⟩ := h
  have hno0 : ∀ (b : Bool) (s : ℕ), (if b then dSc6 s else 0) < 32768 → b = false ∨ 1 ≤ s := by
    intro b s hlt; cases b
    · exact Or.inl rfl
    · right; cases s
      · simp [dSc6] at hlt
      · omega
  obtain ⟨hlt0, hlt1, hlt2, hlt3, hlt4, hlt5⟩ := add6_lt_each _ _ _ _ _ _ 32768 hv_lt
  have hb0 := hno0 b0 s0 hlt0; have hb1 := hno0 b1 s1 hlt1
  have hb2 := hno0 b2 s2 hlt2; have hb3 := hno0 b3 s3 hlt3
  have hb4 := hno0 b4 s4 hlt4; have hb5 := hno0 b5 s5 hlt5
  have hrep : ∀ (b : Bool) (s : ℕ), b = false ∨ 1 ≤ s →
      (if b then dSc6 s else 0) =
        (if b && Nat.ble s 1 then 1 else 0) +
        8 * (if b && Nat.ble s 2 then 1 else 0) +
        64 * (if b && Nat.ble s 3 then 1 else 0) +
        512 * (if b && Nat.ble s 4 then 1 else 0) +
        4096 * (if b && Nat.ble s 5 then 1 else 0) := by
    rintro b s (rfl | hs)
    · rfl
    · exact hd_pos b s hs
  have hr0 := hrep b0 s0 hb0; have hr1 := hrep b1 s1 hb1
  have hr2 := hrep b2 s2 hb2; have hr3 := hrep b3 s3 hb3
  have hr4 := hrep b4 s4 hb4; have hr5 := hrep b5 s5 hb5
  have hle1 : ∀ (b : Bool) (s : ℕ) (k : ℕ), (if b && Nat.ble s k then 1 else 0) ≤ 1 := fun _ _ _ => by split_ifs <;> omega
  have hsum6_le : ∀ a b c d e f : ℕ, a ≤ 1 → b ≤ 1 → c ≤ 1 → d ≤ 1 → e ≤ 1 → f ≤ 1 →
      a + b + c + d + e + f ≤ 6 := fun _ _ _ _ _ _ _ _ _ _ _ _ => by omega
  let c1 := (if b0 && Nat.ble s0 1 then 1 else 0) + (if b1 && Nat.ble s1 1 then 1 else 0) +
            (if b2 && Nat.ble s2 1 then 1 else 0) + (if b3 && Nat.ble s3 1 then 1 else 0) +
            (if b4 && Nat.ble s4 1 then 1 else 0) + (if b5 && Nat.ble s5 1 then 1 else 0)
  let c2 := (if b0 && Nat.ble s0 2 then 1 else 0) + (if b1 && Nat.ble s1 2 then 1 else 0) +
            (if b2 && Nat.ble s2 2 then 1 else 0) + (if b3 && Nat.ble s3 2 then 1 else 0) +
            (if b4 && Nat.ble s4 2 then 1 else 0) + (if b5 && Nat.ble s5 2 then 1 else 0)
  let c3 := (if b0 && Nat.ble s0 3 then 1 else 0) + (if b1 && Nat.ble s1 3 then 1 else 0) +
            (if b2 && Nat.ble s2 3 then 1 else 0) + (if b3 && Nat.ble s3 3 then 1 else 0) +
            (if b4 && Nat.ble s4 3 then 1 else 0) + (if b5 && Nat.ble s5 3 then 1 else 0)
  let c4 := (if b0 && Nat.ble s0 4 then 1 else 0) + (if b1 && Nat.ble s1 4 then 1 else 0) +
            (if b2 && Nat.ble s2 4 then 1 else 0) + (if b3 && Nat.ble s3 4 then 1 else 0) +
            (if b4 && Nat.ble s4 4 then 1 else 0) + (if b5 && Nat.ble s5 4 then 1 else 0)
  let c5 := (if b0 && Nat.ble s0 5 then 1 else 0) + (if b1 && Nat.ble s1 5 then 1 else 0) +
            (if b2 && Nat.ble s2 5 then 1 else 0) + (if b3 && Nat.ble s3 5 then 1 else 0) +
            (if b4 && Nat.ble s4 5 then 1 else 0) + (if b5 && Nat.ble s5 5 then 1 else 0)
  have hc1 : c1 ≤ 6 := hsum6_le _ _ _ _ _ _ (hle1 b0 s0 1) (hle1 b1 s1 1) (hle1 b2 s2 1) (hle1 b3 s3 1) (hle1 b4 s4 1) (hle1 b5 s5 1)
  have hc2 : c2 ≤ 6 := hsum6_le _ _ _ _ _ _ (hle1 b0 s0 2) (hle1 b1 s1 2) (hle1 b2 s2 2) (hle1 b3 s3 2) (hle1 b4 s4 2) (hle1 b5 s5 2)
  have hc3 : c3 ≤ 6 := hsum6_le _ _ _ _ _ _ (hle1 b0 s0 3) (hle1 b1 s1 3) (hle1 b2 s2 3) (hle1 b3 s3 3) (hle1 b4 s4 3) (hle1 b5 s5 3)
  have hc4 : c4 ≤ 6 := hsum6_le _ _ _ _ _ _ (hle1 b0 s0 4) (hle1 b1 s1 4) (hle1 b2 s2 4) (hle1 b3 s3 4) (hle1 b4 s4 4) (hle1 b5 s5 4)
  have hc5 : c5 ≤ 6 := hsum6_le _ _ _ _ _ _ (hle1 b0 s0 5) (hle1 b1 s1 5) (hle1 b2 s2 5) (hle1 b3 s3 5) (hle1 b4 s4 5) (hle1 b5 s5 5)
  have hv_eq : (if b0 then dSc6 s0 else 0) + (if b1 then dSc6 s1 else 0) +
               (if b2 then dSc6 s2 else 0) + (if b3 then dSc6 s3 else 0) +
               (if b4 then dSc6 s4 else 0) + (if b5 then dSc6 s5 else 0) =
               c1 + 8 * c2 + 64 * c3 + 512 * c4 + 4096 * c5 := by
    rw [hr0, hr1, hr2, hr3, hr4, hr5]; dsimp only [c1, c2, c3, c4, c5]; ring
  rw [hv_eq] at hv1 hv2 hv3 hv4 hv5
  obtain ⟨r1, r2, r3, r4, r5⟩ := base8_bounds c1 c2 c3 c4 c5 hc1 hc2 hc3 hc4 hc5 hv1 hv2 hv3 hv4 hv5
  intro k
  match k with
  | 0 =>
    have hz : ∀ (b : Bool) (s : ℕ), b = false ∨ 1 ≤ s → (if b && Nat.ble s 0 then 1 else 0) = 0 := by
      rintro b s (rfl | hs)
      · rfl
      · have : Nat.ble s 0 = false := by cases s <;> [omega; rfl]
        simp [this]
    rw [hz b0 s0 hb0, hz b1 s1 hb1, hz b2 s2 hb2, hz b3 s3 hb3, hz b4 s4 hb4, hz b5 s5 hb5]
  | 1 => exact r1
  | 2 => exact r2
  | 3 => exact r3
  | 4 => exact r4
  | 5 => exact r5
  | m + 6 =>
    exact (hsum6_le _ _ _ _ _ _ (hle1 b0 s0 (m + 6)) (hle1 b1 s1 (m + 6)) (hle1 b2 s2 (m + 6))
      (hle1 b3 s3 (m + 6)) (hle1 b4 s4 (m + 6)) (hle1 b5 s5 (m + 6))).trans (Nat.le_add_left 6 m)

private def checkSlot (d u a pid isVs : ℕ) : Bool :=
  let need := 7 - 2 * d - isVs
  Nat.beq (pop7 a) need &&
  (!(bitAt a 0 && bitAt u (perm20 pid 0))) &&
  (!(bitAt a 1 && bitAt u (perm20 pid 1))) &&
  (!(bitAt a 2 && bitAt u (perm20 pid 2))) &&
  (!(bitAt a 3 && bitAt u (perm20 pid 3))) &&
  (!(bitAt a 4 && bitAt u (perm20 pid 4))) &&
  (!(bitAt a 5 && bitAt u (perm20 pid 5))) &&
  (!(bitAt a 6 && bitAt u (perm20 pid 6)))

private def checkRound6 (a0 a1 a2 a3 a4 a5 vs pid t : ℕ) (bon : ℕ → ℕ → ℕ) : Bool :=
  let c := perm20 pid t
  let base := if Nat.ble 5 t then 3 else 0
  stairOk6Fast
    (bitAt a0 t) (bitAt a1 t) (bitAt a2 t) (bitAt a3 t) (bitAt a4 t) (bitAt a5 t)
    (base + (if Nat.beq vs 0 then 1 else 0) + fut7 a0 t + bon 0 c)
    (base + (if Nat.beq vs 1 then 1 else 0) + fut7 a1 t + bon 1 c)
    (base + (if Nat.beq vs 2 then 1 else 0) + fut7 a2 t + bon 2 c)
    (base + (if Nat.beq vs 3 then 1 else 0) + fut7 a3 t + bon 3 c)
    (base + (if Nat.beq vs 4 then 1 else 0) + fut7 a4 t + bon 4 c)
    (base + (if Nat.beq vs 5 then 1 else 0) + fut7 a5 t + bon 5 c)

private def checkSched6 (k0 k1 k2 k3 k4 k5 w : ℕ) (bon : ℕ → ℕ → ℕ) : Bool :=
  let a0 := w % 128; let r1 := w / 128
  let a1 := r1 % 128; let r2 := r1 / 128
  let a2 := r2 % 128; let r3 := r2 / 128
  let a3 := r3 % 128; let r4 := r3 / 128
  let a4 := r4 % 128; let r5 := r4 / 128
  let a5 := r5 % 128; let r6 := r5 / 128
  let vs := r6 % 6
  let pid := r6 / 6
  Nat.blt pid 20 &&
  checkSlot (stateDeg k0) (stateU k0) a0 pid (if Nat.beq vs 0 then 1 else 0) &&
  checkSlot (stateDeg k1) (stateU k1) a1 pid (if Nat.beq vs 1 then 1 else 0) &&
  checkSlot (stateDeg k2) (stateU k2) a2 pid (if Nat.beq vs 2 then 1 else 0) &&
  checkSlot (stateDeg k3) (stateU k3) a3 pid (if Nat.beq vs 3 then 1 else 0) &&
  checkSlot (stateDeg k4) (stateU k4) a4 pid (if Nat.beq vs 4 then 1 else 0) &&
  checkSlot (stateDeg k5) (stateU k5) a5 pid (if Nat.beq vs 5 then 1 else 0) &&
  checkRound6 a0 a1 a2 a3 a4 a5 vs pid 0 bon &&
  checkRound6 a0 a1 a2 a3 a4 a5 vs pid 1 bon &&
  checkRound6 a0 a1 a2 a3 a4 a5 vs pid 2 bon &&
  checkRound6 a0 a1 a2 a3 a4 a5 vs pid 3 bon &&
  checkRound6 a0 a1 a2 a3 a4 a5 vs pid 4 bon &&
  checkRound6 a0 a1 a2 a3 a4 a5 vs pid 5 bon &&
  checkRound6 a0 a1 a2 a3 a4 a5 vs pid 6 bon

private def checkRound6T2 (a0 a1 a2 a3 a4 a5 vs1 vs2 pid t : ℕ) (bon : ℕ → ℕ → ℕ) : Bool :=
  let c := perm20 pid t
  let base := if Nat.ble 5 t then 3 else 0
  stairOk6Fast
    (bitAt a0 t) (bitAt a1 t) (bitAt a2 t) (bitAt a3 t) (bitAt a4 t) (bitAt a5 t)
    (base + (if Nat.beq vs1 0 || Nat.beq vs2 0 then 1 else 0) + fut7 a0 t + bon 0 c)
    (base + (if Nat.beq vs1 1 || Nat.beq vs2 1 then 1 else 0) + fut7 a1 t + bon 1 c)
    (base + (if Nat.beq vs1 2 || Nat.beq vs2 2 then 1 else 0) + fut7 a2 t + bon 2 c)
    (base + (if Nat.beq vs1 3 || Nat.beq vs2 3 then 1 else 0) + fut7 a3 t + bon 3 c)
    (base + (if Nat.beq vs1 4 || Nat.beq vs2 4 then 1 else 0) + fut7 a4 t + bon 4 c)
    (base + (if Nat.beq vs1 5 || Nat.beq vs2 5 then 1 else 0) + fut7 a5 t + bon 5 c)

private def checkSched6T2 (k0 k1 k2 k3 k4 k5 w : ℕ) (bon : ℕ → ℕ → ℕ) : Bool :=
  let a0 := w % 128; let r1 := w / 128
  let a1 := r1 % 128; let r2 := r1 / 128
  let a2 := r2 % 128; let r3 := r2 / 128
  let a3 := r3 % 128; let r4 := r3 / 128
  let a4 := r4 % 128; let r5 := r4 / 128
  let a5 := r5 % 128; let r6 := r5 / 128
  let vs1 := r6 % 6
  let vs2 := (r6 / 6) % 6
  let pid := r6 / 36
  Nat.blt pid 20 &&
  checkSlot (stateDeg k0) (stateU k0) a0 pid (if Nat.beq vs1 0 || Nat.beq vs2 0 then 1 else 0) &&
  checkSlot (stateDeg k1) (stateU k1) a1 pid (if Nat.beq vs1 1 || Nat.beq vs2 1 then 1 else 0) &&
  checkSlot (stateDeg k2) (stateU k2) a2 pid (if Nat.beq vs1 2 || Nat.beq vs2 2 then 1 else 0) &&
  checkSlot (stateDeg k3) (stateU k3) a3 pid (if Nat.beq vs1 3 || Nat.beq vs2 3 then 1 else 0) &&
  checkSlot (stateDeg k4) (stateU k4) a4 pid (if Nat.beq vs1 4 || Nat.beq vs2 4 then 1 else 0) &&
  checkSlot (stateDeg k5) (stateU k5) a5 pid (if Nat.beq vs1 5 || Nat.beq vs2 5 then 1 else 0) &&
  checkRound6T2 a0 a1 a2 a3 a4 a5 vs1 vs2 pid 0 bon &&
  checkRound6T2 a0 a1 a2 a3 a4 a5 vs1 vs2 pid 1 bon &&
  checkRound6T2 a0 a1 a2 a3 a4 a5 vs1 vs2 pid 2 bon &&
  checkRound6T2 a0 a1 a2 a3 a4 a5 vs1 vs2 pid 3 bon &&
  checkRound6T2 a0 a1 a2 a3 a4 a5 vs1 vs2 pid 4 bon &&
  checkRound6T2 a0 a1 a2 a3 a4 a5 vs1 vs2 pid 5 bon &&
  checkRound6T2 a0 a1 a2 a3 a4 a5 vs1 vs2 pid 6 bon



set_option maxHeartbeats 1600000 in
private lemma close_of_checkSched6
    (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb3 : ∀ b ∈ L, b.card ≤ 3)
    (hMcore : ∃ M ⊆ L, (∀ a ∈ L.filter (fun b => 3 ≤ b.card), a ∈ M) ∧
      (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter (fun b => 3 ≤ b.card)) → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
        (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
        (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N).card ≤ 13) ∧
        ∀ B, B ⊆ univ.filter (fun v =>
            k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N).card = 13) →
          B.Nonempty →
          ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ univ.biUnion N).filter
            fun e => x ∈ e ∧ e ⊆ B).card ≤ 1)
    (c3 : ↑(L.filter (fun b => 3 ≤ b.card)) → Fin 7)
    (S : Fin 7 → Finset (Fin 13))
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hS : ∀ c v, v ∈ S c ↔ ∃ A : ↑(L.filter (fun b => 3 ≤ b.card)), c3 A = c ∧ v ∈ A.1)
    (hScard : ∀ c : Fin 7, (S c).card = if c.1 < 5 then 6 else 3)
    (σ : Fin 7 → Fin 7) (hσ_inj : Function.Injective σ) (hσ_lt5 : ∀ c : Fin 7, (σ c).1 < 5 ↔ c.1 < 5)
    (slotV : Fin 6 → Fin 13) (ks : Fin 6 → ℕ)
    (hslot_mem : ∀ v : Fin 13, ((L.filter (fun b => 3 ≤ b.card)).filter (fun b => v ∈ b)).card ≤ 2 ↔
      ∃ i : Fin 6, slotV i = v)
    (hslot_inj : Function.Injective slotV)
    (hd_eq : ∀ i : Fin 6,
      ((L.filter (fun b => 3 ≤ b.card)).filter (fun b => slotV i ∈ b)).card = stateDeg (ks i))
    (hu_bit : ∀ i : Fin 6, ∀ c : Fin 7,
      bitAt (stateU (ks i)) c.1 = decide (slotV i ∈ S (σ c)))
    (bon : ℕ → ℕ → ℕ)
    (hbon : ∀ i : Fin 6, ∀ c : Fin 7, slotV i ∉ S (σ c) →
      bon i.1 c.1 ≤ (univ.filter fun u => u ∈ S (σ c) ∧ ∃ B ∈ L.filter (fun b => 3 ≤ b.card), slotV i ∈ B ∧ u ∈ B).card)
    (w : ℕ)
    (hchk : checkSched6 (ks 0) (ks 1) (ks 2) (ks 3) (ks 4) (ks 5) w bon = true) :
    False := by
  let L3 := L.filter fun b => 3 ≤ b.card
  let d3 := fun v : Fin 13 => (L3.filter fun b => v ∈ b).card
  let a : Fin 6 → ℕ := fun i => (w / 128 ^ i.1) % 128
  let r6 := w / 128 ^ 6
  let vs_n := r6 % 6
  let pid := r6 / 6
  have ha_lt : ∀ i : Fin 6, a i < 128 := fun i => Nat.mod_lt _ (by decide)
  have hvs_lt : vs_n < 6 := Nat.mod_lt _ (by decide)
  let vs_i : Fin 6 := ⟨vs_n, hvs_lt⟩
  let vs : Fin 13 := slotV vs_i
  unfold checkSched6 at hchk
  simp only [Bool.and_eq_true] at hchk
  have hr6_eq : w / 128 / 128 / 128 / 128 / 128 / 128 = r6 := by
    dsimp only [r6]; (repeat rw [Nat.div_div_eq_div_mul]); norm_num
  have hpid : pid < 20 := by
    have h1 := (nat_blt_eq_true _ _).mp hchk.1.1.1.1.1.1.1.1.1.1.1.1.1
    rwa [hr6_eq] at h1
  have ha_eq0 : w % 128 = a 0 := by dsimp only [a]; simp
  have ha_eq1 : w / 128 % 128 = a 1 := by dsimp only [a]; simp
  have ha_eq2 : w / 128 / 128 % 128 = a 2 := by dsimp only [a]; rw [Nat.div_div_eq_div_mul]; norm_num
  have ha_eq3 : w / 128 / 128 / 128 % 128 = a 3 := by dsimp only [a]; (repeat rw [Nat.div_div_eq_div_mul]); norm_num
  have ha_eq4 : w / 128 / 128 / 128 / 128 % 128 = a 4 := by dsimp only [a]; (repeat rw [Nat.div_div_eq_div_mul]); norm_num
  have ha_eq5 : w / 128 / 128 / 128 / 128 / 128 % 128 = a 5 := by dsimp only [a]; (repeat rw [Nat.div_div_eq_div_mul]); norm_num
  have hvn : w / 128 / 128 / 128 / 128 / 128 / 128 % 6 = vs_i.1 := by dsimp only [vs_i, vs_n]; rw [hr6_eq]
  have hpn : w / 128 / 128 / 128 / 128 / 128 / 128 / 6 = pid := by dsimp only [pid]; rw [hr6_eq]
  have hslot_ok : ∀ i : Fin 6,
      checkSlot (stateDeg (ks i)) (stateU (ks i)) (a i) pid (if i = vs_i then 1 else 0) = true := by
    have hbeqi : ∀ j : Fin 6, (if Nat.beq vs_i.1 j.1 then 1 else 0) = (if j = vs_i then 1 else 0) := by
      intro j; by_cases hj : j = vs_i
      · rw [if_pos hj, hj, if_pos ((nat_beq_eq_true _ _).mpr rfl)]
      · rw [if_neg hj, if_neg (fun hb => hj (Fin.ext ((nat_beq_eq_true _ _).mp hb).symm))]
    intro i; fin_cases i
    · have h0 := hchk.1.1.1.1.1.1.1.1.1.1.1.1.2; rw [ha_eq0, hpn, hvn] at h0; exact (hbeqi 0) ▸ h0
    · have h1 := hchk.1.1.1.1.1.1.1.1.1.1.1.2; rw [ha_eq1, hpn, hvn] at h1; exact (hbeqi 1) ▸ h1
    · have h2 := hchk.1.1.1.1.1.1.1.1.1.1.2; rw [ha_eq2, hpn, hvn] at h2; exact (hbeqi 2) ▸ h2
    · have h3 := hchk.1.1.1.1.1.1.1.1.1.2; rw [ha_eq3, hpn, hvn] at h3; exact (hbeqi 3) ▸ h3
    · have h4 := hchk.1.1.1.1.1.1.1.1.2; rw [ha_eq4, hpn, hvn] at h4; exact (hbeqi 4) ▸ h4
    · have h5 := hchk.1.1.1.1.1.1.1.2; rw [ha_eq5, hpn, hvn] at h5; exact (hbeqi 5) ▸ h5
  have hround_ok : ∀ t : Fin 7,
      checkRound6 (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) vs_i.1 pid t.1 bon = true := by
    intro t; fin_cases t
    · rw [← ha_eq0, ← ha_eq1, ← ha_eq2, ← ha_eq3, ← ha_eq4, ← ha_eq5, ← hvn, ← hpn]; exact hchk.1.1.1.1.1.1.2
    · rw [← ha_eq0, ← ha_eq1, ← ha_eq2, ← ha_eq3, ← ha_eq4, ← ha_eq5, ← hvn, ← hpn]; exact hchk.1.1.1.1.1.2
    · rw [← ha_eq0, ← ha_eq1, ← ha_eq2, ← ha_eq3, ← ha_eq4, ← ha_eq5, ← hvn, ← hpn]; exact hchk.1.1.1.1.2
    · rw [← ha_eq0, ← ha_eq1, ← ha_eq2, ← ha_eq3, ← ha_eq4, ← ha_eq5, ← hvn, ← hpn]; exact hchk.1.1.1.2
    · rw [← ha_eq0, ← ha_eq1, ← ha_eq2, ← ha_eq3, ← ha_eq4, ← ha_eq5, ← hvn, ← hpn]; exact hchk.1.1.2
    · rw [← ha_eq0, ← ha_eq1, ← ha_eq2, ← ha_eq3, ← ha_eq4, ← ha_eq5, ← hvn, ← hpn]; exact hchk.1.2
    · rw [← ha_eq0, ← ha_eq1, ← ha_eq2, ← ha_eq3, ← ha_eq4, ← ha_eq5, ← hvn, ← hpn]; exact hchk.2
  let cols : Fin 7 → Fin 7 := fun t => σ ⟨perm20 pid t.1, perm20_lt7 pid hpid t⟩
  have hcols_inj : Function.Injective cols := fun t1 t2 h =>
    perm20_inj pid hpid t1 t2 (congrArg Fin.val (hσ_inj h))
  let A : Fin 7 → Finset (Fin 13) := fun t =>
    univ.filter fun v => ∃ i : Fin 6, slotV i = v ∧ bitAt (a i) t.1 = true
  have hmemA : ∀ t : Fin 7, ∀ i : Fin 6, (slotV i ∈ A t ↔ bitAt (a i) t.1 = true) := by
    intro t i; simp only [A, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨j, heq, hb⟩; exact hslot_inj heq ▸ hb
    · intro hb; exact ⟨i, rfl, hb⟩
  have ha_pop : ∀ i : Fin 6, pop7 (a i) = 7 - 2 * stateDeg (ks i) - (if i = vs_i then 1 else 0) := by
    intro i; have hsi := hslot_ok i; unfold checkSlot at hsi
    simp only [Bool.and_eq_true, nat_beq_eq_true] at hsi; exact hsi.1.1.1.1.1.1.1
  have ha_disj : ∀ i : Fin 6, ∀ t : Fin 7,
      bitAt (a i) t.1 = true → bitAt (stateU (ks i)) (perm20 pid t.1) = false := by
    intro i t hbit; have hsi := hslot_ok i; unfold checkSlot at hsi
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff] at hsi
    fin_cases t
    · rcases hsi.1.1.1.1.1.1.2 with h | h; exact absurd hbit (by rw [h]; decide); exact h
    · rcases hsi.1.1.1.1.1.2 with h | h; exact absurd hbit (by rw [h]; decide); exact h
    · rcases hsi.1.1.1.1.2 with h | h; exact absurd hbit (by rw [h]; decide); exact h
    · rcases hsi.1.1.1.2 with h | h; exact absurd hbit (by rw [h]; decide); exact h
    · rcases hsi.1.1.2 with h | h; exact absurd hbit (by rw [h]; decide); exact h
    · rcases hsi.1.2 with h | h; exact absurd hbit (by rw [h]; decide); exact h
    · rcases hsi.2 with h | h; exact absurd hbit (by rw [h]; decide); exact h
  have hneed_eq : ∀ v : Fin 13, (univ.filter fun t : Fin 7 => v ∈ A t).card =
      if d3 v ≤ 2 then 7 - 2 * d3 v - (if v = vs then 1 else 0) else 0 := by
    intro v; by_cases hv : d3 v ≤ 2
    · rw [if_pos hv]
      obtain ⟨i, rfl⟩ := (hslot_mem v).mp hv
      have hfilt : (univ.filter fun t : Fin 7 => slotV i ∈ A t) =
          univ.filter fun t : Fin 7 => bitAt (a i) t.1 = true := by
        ext t; simp only [mem_filter, mem_univ, true_and]; exact hmemA t i
      rw [hfilt, ← pop7_eq_card (a i) (ha_lt i), ha_pop i]
      dsimp only [d3, L3]; rw [hd_eq i]
      have hvs_iff : slotV i = vs ↔ i = vs_i := ⟨fun h => hslot_inj h, fun h => congrArg slotV h⟩
      by_cases he : i = vs_i
      · rw [if_pos he, if_pos (hvs_iff.mpr he)]
      · rw [if_neg he, if_neg (mt hvs_iff.mp he)]
    · rw [if_neg hv, card_eq_zero, filter_eq_empty_iff]
      intro t _ hmem; simp only [A, mem_filter, mem_univ, true_and] at hmem
      obtain ⟨i, rfl, _⟩ := hmem; exact hv ((hslot_mem (slotV i)).mpr ⟨i, rfl⟩)
  let score : Fin 7 → Fin 13 → ℕ := fun t v =>
    if h : ∃ i : Fin 6, slotV i = v then
      let i := h.choose
      (if 5 ≤ t.1 then 3 else 0) + (if i = vs_i then 1 else 0) + fut7 (a i) t.1 + bon i.1 (perm20 pid t.1)
    else 0
  refine close_of_k7_exact_sched L hsize hlin hcov hb3 hMcore c3 hc3 S
    (fun B v hv => (hS (c3 B) v).mpr ⟨B, rfl, hv⟩) cols hcols_inj vs A hneed_eq score ?_ ?_
  · intro t v hvt
    simp only [A, mem_filter, mem_univ, true_and] at hvt
    obtain ⟨i, rfl, hbit⟩ := hvt
    have hd3v : d3 (slotV i) ≤ 2 := (hslot_mem (slotV i)).mpr ⟨i, rfl⟩
    have hhex : ∃ j : Fin 6, slotV j = slotV i := ⟨i, rfl⟩
    have hch : hhex.choose = i := hslot_inj hhex.choose_spec
    have hsc_eq : score t (slotV i) =
        (if 5 ≤ t.1 then 3 else 0) + (if i = vs_i then 1 else 0) + fut7 (a i) t.1 + bon i.1 (perm20 pid t.1) := by
      simp only [score, hhex, ↓reduceDIte, hch]
    have hvt' : slotV i ∈ A t := (hmemA t i).mpr hbit
    have hpf := pf_eq_need_sub_one_sub_fut A
      (fun x => if d3 x ≤ 2 then 7 - 2 * d3 x - (if x = vs then 1 else 0) else 0) (slotV i) (hneed_eq (slotV i)) t hvt'
    rw [if_pos hd3v] at hpf
    have hfut_lt : (univ.filter fun t' : Fin 7 => t.1 < t'.1 ∧ slotV i ∈ A t').card <
        7 - 2 * d3 (slotV i) - (if slotV i = vs then 1 else 0) := by
      have hEq := hneed_eq (slotV i); rw [if_pos hd3v] at hEq; rw [← hEq]
      refine card_lt_card (ssubset_iff_of_subset ?_ |>.mpr ⟨t, mem_filter.mpr ⟨mem_univ _, hvt'⟩, ?_⟩)
      · intro t' ht'; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ht').2.2⟩
      · intro ht'; have := (mem_filter.mp ht').2.1; omega
    have hfut_eq : (univ.filter fun t' : Fin 7 => t.1 < t'.1 ∧ slotV i ∈ A t').card = fut7 (a i) t.1 := by
      rw [fut7_eq_card (a i) (ha_lt i) t]
      congr 1; ext t'; simp only [mem_filter, mem_univ, true_and, hmemA t' i]
    let c_idx : Fin 7 := ⟨perm20 pid t.1, perm20_lt7 pid hpid t⟩
    have hvnotS : slotV i ∉ S (cols t) := by
      have hfb := ha_disj i t hbit
      have hbu := hu_bit i c_idx
      change bitAt (stateU (ks i)) (perm20 pid t.1) = decide (slotV i ∈ S (cols t)) at hbu
      rw [hbu] at hfb; exact of_decide_eq_false hfb
    have hlb := avail_lb_hit L hlin hcov hb3 (S (cols t)) (slotV i) hvnotS
    have hbon_i := hbon i c_idx hvnotS
    have hSc : (S (cols t)).card = if 5 ≤ t.1 then 3 else 6 := by
      rw [hScard (cols t)]
      have hlt5 : (cols t).1 < 5 ↔ t.1 < 5 := by
        dsimp only [cols]; rw [hσ_lt5 ⟨perm20 pid t.1, perm20_lt7 pid hpid t⟩]; exact perm20_lt5_iff pid hpid t
      by_cases ht5 : 5 ≤ t.1
      · rw [if_pos ht5, if_neg (by intro h; have := hlt5.mp h; omega)]
      · rw [if_neg ht5, if_pos (hlt5.mpr (by omega))]
    have hvs_iff : slotV i = vs ↔ i = vs_i := ⟨fun h => hslot_inj h, fun h => congrArg slotV h⟩
    have hvs_nat : (if slotV i = vs then 1 else 0) = (if i = vs_i then 1 else 0) := by
      by_cases he : i = vs_i
      · rw [if_pos he, if_pos (hvs_iff.mpr he)]
      · rw [if_neg he, if_neg (mt hvs_iff.mp he)]
    rw [← hpf, hsc_eq, hfut_eq]
    rw [hfut_eq] at hfut_lt
    have hhit_le : bon i.1 (perm20 pid t.1) ≤
        (univ.filter fun u => u ∈ S (cols t) ∧ ∃ B ∈ L.filter (fun b => 3 ≤ b.card), slotV i ∈ B ∧ u ∈ B).card := hbon_i
    have hG2_eq : ((L.filter fun e => e.card = 2 ∧ slotV i ∈ e).filter fun e => Disjoint e (S (cols t))) =
        (L.filter fun e => e.card = 2 ∧ slotV i ∈ e ∧ Disjoint e (S (cols t))) := by
      ext e; simp only [mem_filter]; tauto
    rw [hG2_eq]; rw [hSc] at hlb
    have hlb' : 12 + (univ.filter fun u => u ∈ S (cols t) ∧ ∃ B ∈ L.filter (fun b => 3 ≤ b.card), slotV i ∈ B ∧ u ∈ B).card ≤
        (L.filter fun e => e.card = 2 ∧ slotV i ∈ e ∧ Disjoint e (S (cols t))).card +
          (if 5 ≤ t.1 then 3 else 6) + 2 * d3 (slotV i) := hlb
    split_ifs at hlb' hfut_lt hvs_nat ⊢ <;> omega
  · intro t k
    have hrt := hround_ok t; unfold checkRound6 at hrt
    have hst := stairOk6Fast_imp _ _ _ _ _ _ _ _ _ _ _ _ hrt k
    have hbase_eq : (if Nat.ble 5 t.1 then 3 else 0) = (if 5 ≤ t.1 then 3 else 0) := by
      by_cases h5 : 5 ≤ t.1
      · rw [if_pos h5, if_pos ((nat_ble_eq_true _ _).mpr h5)]
      · rw [if_neg h5, if_neg (fun hb => h5 ((nat_ble_eq_true _ _).mp hb))]
    have hvs_eq : ∀ j : Fin 6, (if Nat.beq vs_i.1 j.1 then 1 else 0) = (if j = vs_i then 1 else 0) := by
      intro j; by_cases hj : j = vs_i
      · rw [if_pos hj, hj, if_pos ((nat_beq_eq_true _ _).mpr rfl)]
      · rw [if_neg hj, if_neg (fun hb => hj (Fin.ext ((nat_beq_eq_true _ _).mp hb).symm))]
    let S_idx : Finset (Fin 6) := univ.filter fun i : Fin 6 =>
      bitAt (a i) t.1 = true ∧
      Nat.ble ((if 5 ≤ t.1 then 3 else 0) + (if i = vs_i then 1 else 0) + fut7 (a i) t.1 + bon i.1 (perm20 pid t.1)) k = true
    have hcard_S : S_idx.card =
        (if bitAt (a 0) t.1 && Nat.ble ((if Nat.ble 5 t.1 then 3 else 0) + (if Nat.beq vs_i.1 0 then 1 else 0) + fut7 (a 0) t.1 + bon 0 (perm20 pid t.1)) k then 1 else 0) +
        (if bitAt (a 1) t.1 && Nat.ble ((if Nat.ble 5 t.1 then 3 else 0) + (if Nat.beq vs_i.1 1 then 1 else 0) + fut7 (a 1) t.1 + bon 1 (perm20 pid t.1)) k then 1 else 0) +
        (if bitAt (a 2) t.1 && Nat.ble ((if Nat.ble 5 t.1 then 3 else 0) + (if Nat.beq vs_i.1 2 then 1 else 0) + fut7 (a 2) t.1 + bon 2 (perm20 pid t.1)) k then 1 else 0) +
        (if bitAt (a 3) t.1 && Nat.ble ((if Nat.ble 5 t.1 then 3 else 0) + (if Nat.beq vs_i.1 3 then 1 else 0) + fut7 (a 3) t.1 + bon 3 (perm20 pid t.1)) k then 1 else 0) +
        (if bitAt (a 4) t.1 && Nat.ble ((if Nat.ble 5 t.1 then 3 else 0) + (if Nat.beq vs_i.1 4 then 1 else 0) + fut7 (a 4) t.1 + bon 4 (perm20 pid t.1)) k then 1 else 0) +
        (if bitAt (a 5) t.1 && Nat.ble ((if Nat.ble 5 t.1 then 3 else 0) + (if Nat.beq vs_i.1 5 then 1 else 0) + fut7 (a 5) t.1 + bon 5 (perm20 pid t.1)) k then 1 else 0) := by
      have h6 : S_idx.card = ∑ i : Fin 6, if i ∈ S_idx then 1 else 0 := by
        rw [Finset.sum_boole, Nat.cast_id]; congr 1; ext i; simp
      have hterm : ∀ i : Fin 6, (if i ∈ S_idx then 1 else 0) =
          if bitAt (a i) t.1 && Nat.ble ((if Nat.ble 5 t.1 then 3 else 0) + (if Nat.beq vs_i.1 i.1 then 1 else 0) + fut7 (a i) t.1 + bon i.1 (perm20 pid t.1)) k then 1 else 0 := by
        intro i; simp only [S_idx, mem_filter, mem_univ, true_and, hbase_eq, hvs_eq i, Bool.and_eq_true]
      rw [h6, sum_congr rfl (fun i _ => hterm i), Fin.sum_univ_six]; rfl
    have hcard_le : ((A t).filter fun v => score t v ≤ k).card ≤ S_idx.card := by
      refine card_le_card_of_injOn (fun v => if h : ∃ i : Fin 6, slotV i = v then h.choose else 0) ?_ ?_
      · intro v hv
        have hv' := mem_filter.mp hv
        obtain ⟨i, rfl, hbit⟩ := (mem_filter.mp hv'.1).2
        have hhex : ∃ j : Fin 6, slotV j = slotV i := ⟨i, rfl⟩
        have hch : hhex.choose = i := hslot_inj hhex.choose_spec
        simp only [hhex, ↓reduceDIte, hch]
        have hsc : score t (slotV i) = (if 5 ≤ t.1 then 3 else 0) + (if i = vs_i then 1 else 0) + fut7 (a i) t.1 + bon i.1 (perm20 pid t.1) := by
          simp only [score, hhex, ↓reduceDIte, hch]
        exact mem_filter.mpr ⟨mem_univ _, hbit, (nat_ble_eq_true _ _).mpr (hsc ▸ hv'.2)⟩
      · intro v1 hv1 v2 hv2 heq
        obtain ⟨i1, rfl, _⟩ := (mem_filter.mp (mem_filter.mp hv1).1).2
        obtain ⟨i2, rfl, _⟩ := (mem_filter.mp (mem_filter.mp hv2).1).2
        have h1 : ∃ j : Fin 6, slotV j = slotV i1 := ⟨i1, rfl⟩
        have h2 : ∃ j : Fin 6, slotV j = slotV i2 := ⟨i2, rfl⟩
        have hc1 : h1.choose = i1 := hslot_inj h1.choose_spec
        have hc2 : h2.choose = i2 := hslot_inj h2.choose_spec
        simp only [h1, h2, ↓reduceDIte, hc1, hc2] at heq
        exact congrArg slotV heq
    exact hcard_le.trans (hcard_S.symm ▸ hst)



set_option maxHeartbeats 1600000 in
private lemma close_of_checkSched6T2
    (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb3 : ∀ b ∈ L, b.card ≤ 3)
    (hMcore : ∃ M ⊆ L, (∀ a ∈ L.filter (fun b => 3 ≤ b.card), a ∈ M) ∧
      (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter (fun b => 3 ≤ b.card)) → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
        (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
        (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N).card ≤ 13) ∧
        ∀ B, B ⊆ univ.filter (fun v =>
            k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N).card = 13) →
          B.Nonempty →
          ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ univ.biUnion N).filter
            fun e => x ∈ e ∧ e ⊆ B).card ≤ 1)
    (c3 : ↑(L.filter (fun b => 3 ≤ b.card)) → Fin 7)
    (S : Fin 7 → Finset (Fin 13))
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hS : ∀ c v, v ∈ S c ↔ ∃ A : ↑(L.filter (fun b => 3 ≤ b.card)), c3 A = c ∧ v ∈ A.1)
    (hScard : ∀ c : Fin 7, (S c).card = if c.1 < 5 then 6 else 3)
    (σ : Fin 7 → Fin 7) (hσ_inj : Function.Injective σ) (hσ_lt5 : ∀ c : Fin 7, (σ c).1 < 5 ↔ c.1 < 5)
    (slotV : Fin 6 → Fin 13) (ks : Fin 6 → ℕ)
    (hslot_mem : ∀ v : Fin 13, ((L.filter (fun b => 3 ≤ b.card)).filter (fun b => v ∈ b)).card ≤ 2 ↔
      ∃ i : Fin 6, slotV i = v)
    (hslot_inj : Function.Injective slotV)
    (hd_eq : ∀ i : Fin 6,
      ((L.filter (fun b => 3 ≤ b.card)).filter (fun b => slotV i ∈ b)).card = stateDeg (ks i))
    (hu_bit : ∀ i : Fin 6, ∀ c : Fin 7,
      bitAt (stateU (ks i)) c.1 = decide (slotV i ∈ S (σ c)))
    (bon : ℕ → ℕ → ℕ)
    (hbon : ∀ i : Fin 6, ∀ c : Fin 7, slotV i ∉ S (σ c) →
      bon i.1 c.1 ≤ (univ.filter fun u => u ∈ S (σ c) ∧ ∃ B ∈ L.filter (fun b => 3 ≤ b.card), slotV i ∈ B ∧ u ∈ B).card)
    (w : ℕ)
    (hchk : checkSched6T2 (ks 0) (ks 1) (ks 2) (ks 3) (ks 4) (ks 5) w bon = true)
    (hvalidT2 :
      (univ.filter fun v : Fin 13 => ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card = 3).card = 0 ∨
      ((univ.filter fun v : Fin 13 => ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card = 3).card ≤ 1 ∧
        ∃ t ∈ L.filter (fun b => 3 ≤ b.card),
          slotV ⟨(w / 128 ^ 6) % 6, Nat.mod_lt _ (by decide)⟩ ∈ t ∧
          slotV ⟨((w / 128 ^ 6) / 6) % 6, Nat.mod_lt _ (by decide)⟩ ∈ t)) :
    False := by
  let L3 := L.filter fun b => 3 ≤ b.card
  let d3 := fun v : Fin 13 => (L3.filter fun b => v ∈ b).card
  let a : Fin 6 → ℕ := fun i => (w / 128 ^ i.1) % 128
  let r6 := w / 128 ^ 6
  let vs1_n := r6 % 6
  let vs2_n := (r6 / 6) % 6
  let pid := r6 / 36
  have ha_lt : ∀ i : Fin 6, a i < 128 := fun i => Nat.mod_lt _ (by decide)
  let vs1_i : Fin 6 := ⟨vs1_n, Nat.mod_lt _ (by decide)⟩
  let vs2_i : Fin 6 := ⟨vs2_n, Nat.mod_lt _ (by decide)⟩
  let s1 : Fin 13 := slotV vs1_i
  let s2 : Fin 13 := slotV vs2_i
  unfold checkSched6T2 at hchk
  simp only [Bool.and_eq_true] at hchk
  have hr6_eq : w / 128 / 128 / 128 / 128 / 128 / 128 = r6 := by
    dsimp only [r6]; (repeat rw [Nat.div_div_eq_div_mul]); norm_num
  have hpid : pid < 20 := by
    have h1 := (nat_blt_eq_true _ _).mp hchk.1.1.1.1.1.1.1.1.1.1.1.1.1
    rwa [hr6_eq] at h1
  have ha_eq0 : w % 128 = a 0 := by dsimp only [a]; simp
  have ha_eq1 : w / 128 % 128 = a 1 := by dsimp only [a]; simp
  have ha_eq2 : w / 128 / 128 % 128 = a 2 := by dsimp only [a]; rw [Nat.div_div_eq_div_mul]; norm_num
  have ha_eq3 : w / 128 / 128 / 128 % 128 = a 3 := by dsimp only [a]; (repeat rw [Nat.div_div_eq_div_mul]); norm_num
  have ha_eq4 : w / 128 / 128 / 128 / 128 % 128 = a 4 := by dsimp only [a]; (repeat rw [Nat.div_div_eq_div_mul]); norm_num
  have ha_eq5 : w / 128 / 128 / 128 / 128 / 128 % 128 = a 5 := by dsimp only [a]; (repeat rw [Nat.div_div_eq_div_mul]); norm_num
  have hv1n : w / 128 / 128 / 128 / 128 / 128 / 128 % 6 = vs1_i.1 := by dsimp only [vs1_i, vs1_n]; rw [hr6_eq]
  have hv2n : w / 128 / 128 / 128 / 128 / 128 / 128 / 6 % 6 = vs2_i.1 := by dsimp only [vs2_i, vs2_n]; rw [hr6_eq]
  have hpn : w / 128 / 128 / 128 / 128 / 128 / 128 / 36 = pid := by dsimp only [pid]; rw [hr6_eq]
  have hbeqi : ∀ j : Fin 6, (if Nat.beq vs1_i.1 j.1 || Nat.beq vs2_i.1 j.1 then 1 else 0) =
      (if j = vs1_i ∨ j = vs2_i then 1 else 0) := by
    intro j; by_cases hj : j = vs1_i ∨ j = vs2_i
    · rw [if_pos hj, if_pos (Bool.or_eq_true _ _ |>.mpr (hj.imp (fun h => (nat_beq_eq_true _ _).mpr (congrArg Fin.val h).symm)
        (fun h => (nat_beq_eq_true _ _).mpr (congrArg Fin.val h).symm)))]
    · rw [if_neg hj, if_neg (fun hb => hj ((Bool.or_eq_true _ _ |>.mp hb).imp
        (fun h => Fin.ext ((nat_beq_eq_true _ _).mp h).symm)
        (fun h => Fin.ext ((nat_beq_eq_true _ _).mp h).symm)))]
  have hslot_ok : ∀ i : Fin 6,
      checkSlot (stateDeg (ks i)) (stateU (ks i)) (a i) pid (if i = vs1_i ∨ i = vs2_i then 1 else 0) = true := by
    intro i; fin_cases i
    · have h0 := hchk.1.1.1.1.1.1.1.1.1.1.1.1.2; rw [ha_eq0, hpn, hv1n, hv2n] at h0; exact (hbeqi 0) ▸ h0
    · have h1 := hchk.1.1.1.1.1.1.1.1.1.1.1.2; rw [ha_eq1, hpn, hv1n, hv2n] at h1; exact (hbeqi 1) ▸ h1
    · have h2 := hchk.1.1.1.1.1.1.1.1.1.1.2; rw [ha_eq2, hpn, hv1n, hv2n] at h2; exact (hbeqi 2) ▸ h2
    · have h3 := hchk.1.1.1.1.1.1.1.1.1.2; rw [ha_eq3, hpn, hv1n, hv2n] at h3; exact (hbeqi 3) ▸ h3
    · have h4 := hchk.1.1.1.1.1.1.1.1.2; rw [ha_eq4, hpn, hv1n, hv2n] at h4; exact (hbeqi 4) ▸ h4
    · have h5 := hchk.1.1.1.1.1.1.1.2; rw [ha_eq5, hpn, hv1n, hv2n] at h5; exact (hbeqi 5) ▸ h5
  have hround_ok : ∀ t : Fin 7,
      checkRound6T2 (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) vs1_i.1 vs2_i.1 pid t.1 bon = true := by
    intro t; fin_cases t
    · rw [← ha_eq0, ← ha_eq1, ← ha_eq2, ← ha_eq3, ← ha_eq4, ← ha_eq5, ← hv1n, ← hv2n, ← hpn]; exact hchk.1.1.1.1.1.1.2
    · rw [← ha_eq0, ← ha_eq1, ← ha_eq2, ← ha_eq3, ← ha_eq4, ← ha_eq5, ← hv1n, ← hv2n, ← hpn]; exact hchk.1.1.1.1.1.2
    · rw [← ha_eq0, ← ha_eq1, ← ha_eq2, ← ha_eq3, ← ha_eq4, ← ha_eq5, ← hv1n, ← hv2n, ← hpn]; exact hchk.1.1.1.1.2
    · rw [← ha_eq0, ← ha_eq1, ← ha_eq2, ← ha_eq3, ← ha_eq4, ← ha_eq5, ← hv1n, ← hv2n, ← hpn]; exact hchk.1.1.1.2
    · rw [← ha_eq0, ← ha_eq1, ← ha_eq2, ← ha_eq3, ← ha_eq4, ← ha_eq5, ← hv1n, ← hv2n, ← hpn]; exact hchk.1.1.2
    · rw [← ha_eq0, ← ha_eq1, ← ha_eq2, ← ha_eq3, ← ha_eq4, ← ha_eq5, ← hv1n, ← hv2n, ← hpn]; exact hchk.1.2
    · rw [← ha_eq0, ← ha_eq1, ← ha_eq2, ← ha_eq3, ← ha_eq4, ← ha_eq5, ← hv1n, ← hv2n, ← hpn]; exact hchk.2
  let cols : Fin 7 → Fin 7 := fun t => σ ⟨perm20 pid t.1, perm20_lt7 pid hpid t⟩
  have hcols_inj : Function.Injective cols := fun t1 t2 h =>
    perm20_inj pid hpid t1 t2 (congrArg Fin.val (hσ_inj h))
  let A : Fin 7 → Finset (Fin 13) := fun t =>
    univ.filter fun v => ∃ i : Fin 6, slotV i = v ∧ bitAt (a i) t.1 = true
  have hmemA : ∀ t : Fin 7, ∀ i : Fin 6, (slotV i ∈ A t ↔ bitAt (a i) t.1 = true) := by
    intro t i; simp only [A, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨j, heq, hb⟩; exact hslot_inj heq ▸ hb
    · intro hb; exact ⟨i, rfl, hb⟩
  have ha_pop : ∀ i : Fin 6, pop7 (a i) = 7 - 2 * stateDeg (ks i) - (if i = vs1_i ∨ i = vs2_i then 1 else 0) := by
    intro i; have hsi := hslot_ok i; unfold checkSlot at hsi
    simp only [Bool.and_eq_true, nat_beq_eq_true] at hsi; exact hsi.1.1.1.1.1.1.1
  have ha_disj : ∀ i : Fin 6, ∀ t : Fin 7,
      bitAt (a i) t.1 = true → bitAt (stateU (ks i)) (perm20 pid t.1) = false := by
    intro i t hbit; have hsi := hslot_ok i; unfold checkSlot at hsi
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff] at hsi
    fin_cases t
    · rcases hsi.1.1.1.1.1.1.2 with h | h; exact absurd hbit (by rw [h]; decide); exact h
    · rcases hsi.1.1.1.1.1.2 with h | h; exact absurd hbit (by rw [h]; decide); exact h
    · rcases hsi.1.1.1.1.2 with h | h; exact absurd hbit (by rw [h]; decide); exact h
    · rcases hsi.1.1.1.2 with h | h; exact absurd hbit (by rw [h]; decide); exact h
    · rcases hsi.1.1.2 with h | h; exact absurd hbit (by rw [h]; decide); exact h
    · rcases hsi.1.2 with h | h; exact absurd hbit (by rw [h]; decide); exact h
    · rcases hsi.2 with h | h; exact absurd hbit (by rw [h]; decide); exact h
  have hneed_eq : ∀ v : Fin 13, (univ.filter fun t : Fin 7 => v ∈ A t).card =
      if d3 v ≤ 2 then 7 - 2 * d3 v - (if v = s1 ∨ v = s2 then 1 else 0) else 0 := by
    intro v; by_cases hv : d3 v ≤ 2
    · rw [if_pos hv]
      obtain ⟨i, rfl⟩ := (hslot_mem v).mp hv
      have hfilt : (univ.filter fun t : Fin 7 => slotV i ∈ A t) =
          univ.filter fun t : Fin 7 => bitAt (a i) t.1 = true := by
        ext t; simp only [mem_filter, mem_univ, true_and]; exact hmemA t i
      rw [hfilt, ← pop7_eq_card (a i) (ha_lt i), ha_pop i]
      dsimp only [d3, L3]; rw [hd_eq i]
      have hvs_iff : (slotV i = s1 ∨ slotV i = s2) ↔ (i = vs1_i ∨ i = vs2_i) :=
        ⟨fun h => h.imp (fun h1 => hslot_inj h1) (fun h2 => hslot_inj h2),
         fun h => h.imp (fun h1 => congrArg slotV h1) (fun h2 => congrArg slotV h2)⟩
      by_cases he : i = vs1_i ∨ i = vs2_i
      · rw [if_pos he, if_pos (hvs_iff.mpr he)]
      · rw [if_neg he, if_neg (mt hvs_iff.mp he)]
    · rw [if_neg hv, card_eq_zero, filter_eq_empty_iff]
      intro t _ hmem; simp only [A, mem_filter, mem_univ, true_and] at hmem
      obtain ⟨i, rfl, _⟩ := hmem; exact hv ((hslot_mem (slotV i)).mpr ⟨i, rfl⟩)
  let score : Fin 7 → Fin 13 → ℕ := fun t v =>
    if h : ∃ i : Fin 6, slotV i = v then
      let i := h.choose
      (if 5 ≤ t.1 then 3 else 0) + (if i = vs1_i ∨ i = vs2_i then 1 else 0) + fut7 (a i) t.1 + bon i.1 (perm20 pid t.1)
    else 0
  have hscore_le : ∀ t : Fin 7, ∀ v ∈ A t,
      score t v + (univ.filter fun t' : Fin 7 => t'.1 < t.1 ∧ v ∈ A t').card ≤
        ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S (cols t))).card := by
    intro t v hvt
    simp only [A, mem_filter, mem_univ, true_and] at hvt
    obtain ⟨i, rfl, hbit⟩ := hvt
    have hd3v : d3 (slotV i) ≤ 2 := (hslot_mem (slotV i)).mpr ⟨i, rfl⟩
    have hhex : ∃ j : Fin 6, slotV j = slotV i := ⟨i, rfl⟩
    have hch : hhex.choose = i := hslot_inj hhex.choose_spec
    have hsc_eq : score t (slotV i) =
        (if 5 ≤ t.1 then 3 else 0) + (if i = vs1_i ∨ i = vs2_i then 1 else 0) + fut7 (a i) t.1 + bon i.1 (perm20 pid t.1) := by
      simp only [score, hhex, ↓reduceDIte, hch]
    have hvt' : slotV i ∈ A t := (hmemA t i).mpr hbit
    have hpf := pf_eq_need_sub_one_sub_fut A
      (fun x => if d3 x ≤ 2 then 7 - 2 * d3 x - (if x = s1 ∨ x = s2 then 1 else 0) else 0) (slotV i) (hneed_eq (slotV i)) t hvt'
    rw [if_pos hd3v] at hpf
    have hfut_lt : (univ.filter fun t' : Fin 7 => t.1 < t'.1 ∧ slotV i ∈ A t').card <
        7 - 2 * d3 (slotV i) - (if slotV i = s1 ∨ slotV i = s2 then 1 else 0) := by
      have hEq := hneed_eq (slotV i); rw [if_pos hd3v] at hEq; rw [← hEq]
      refine card_lt_card (ssubset_iff_of_subset ?_ |>.mpr ⟨t, mem_filter.mpr ⟨mem_univ _, hvt'⟩, ?_⟩)
      · intro t' ht'; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ht').2.2⟩
      · intro ht'; have := (mem_filter.mp ht').2.1; omega
    have hfut_eq : (univ.filter fun t' : Fin 7 => t.1 < t'.1 ∧ slotV i ∈ A t').card = fut7 (a i) t.1 := by
      rw [fut7_eq_card (a i) (ha_lt i) t]
      congr 1; ext t'; simp only [mem_filter, mem_univ, true_and, hmemA t' i]
    let c_idx : Fin 7 := ⟨perm20 pid t.1, perm20_lt7 pid hpid t⟩
    have hvnotS : slotV i ∉ S (cols t) := by
      have hfb := ha_disj i t hbit
      have hbu := hu_bit i c_idx
      change bitAt (stateU (ks i)) (perm20 pid t.1) = decide (slotV i ∈ S (cols t)) at hbu
      rw [hbu] at hfb; exact of_decide_eq_false hfb
    have hlb := avail_lb_hit L hlin hcov hb3 (S (cols t)) (slotV i) hvnotS
    have hbon_i := hbon i c_idx hvnotS
    have hSc : (S (cols t)).card = if 5 ≤ t.1 then 3 else 6 := by
      rw [hScard (cols t)]
      have hlt5 : (cols t).1 < 5 ↔ t.1 < 5 := by
        dsimp only [cols]; rw [hσ_lt5 ⟨perm20 pid t.1, perm20_lt7 pid hpid t⟩]; exact perm20_lt5_iff pid hpid t
      by_cases ht5 : 5 ≤ t.1
      · rw [if_pos ht5, if_neg (by intro h; have := hlt5.mp h; omega)]
      · rw [if_neg ht5, if_pos (hlt5.mpr (by omega))]
    have hvs_iff : (slotV i = s1 ∨ slotV i = s2) ↔ (i = vs1_i ∨ i = vs2_i) :=
      ⟨fun h => h.imp (fun h1 => hslot_inj h1) (fun h2 => hslot_inj h2),
       fun h => h.imp (fun h1 => congrArg slotV h1) (fun h2 => congrArg slotV h2)⟩
    have hvs_nat : (if slotV i = s1 ∨ slotV i = s2 then 1 else 0) = (if i = vs1_i ∨ i = vs2_i then 1 else 0) := by
      by_cases he : i = vs1_i ∨ i = vs2_i
      · rw [if_pos he, if_pos (hvs_iff.mpr he)]
      · rw [if_neg he, if_neg (mt hvs_iff.mp he)]
    rw [← hpf, hsc_eq, hfut_eq]
    rw [hfut_eq] at hfut_lt
    have hhit_le : bon i.1 (perm20 pid t.1) ≤
        (univ.filter fun u => u ∈ S (cols t) ∧ ∃ B ∈ L.filter (fun b => 3 ≤ b.card), slotV i ∈ B ∧ u ∈ B).card := hbon_i
    have hG2_eq : ((L.filter fun e => e.card = 2 ∧ slotV i ∈ e).filter fun e => Disjoint e (S (cols t))) =
        (L.filter fun e => e.card = 2 ∧ slotV i ∈ e ∧ Disjoint e (S (cols t))) := by
      ext e; simp only [mem_filter]; tauto
    rw [hG2_eq]; rw [hSc] at hlb
    have hlb' : 12 + (univ.filter fun u => u ∈ S (cols t) ∧ ∃ B ∈ L.filter (fun b => 3 ≤ b.card), slotV i ∈ B ∧ u ∈ B).card ≤
        (L.filter fun e => e.card = 2 ∧ slotV i ∈ e ∧ Disjoint e (S (cols t))).card +
          (if 5 ≤ t.1 then 3 else 6) + 2 * d3 (slotV i) := hlb
    split_ifs at hlb' hfut_lt hvs_nat ⊢ <;> omega
  have hscore_cnt : ∀ t : Fin 7, ∀ k : ℕ, ((A t).filter fun v => score t v ≤ k).card ≤ k := by
    intro t k
    have hrt := hround_ok t; unfold checkRound6T2 at hrt
    have hst := stairOk6Fast_imp _ _ _ _ _ _ _ _ _ _ _ _ hrt k
    have hbase_eq : (if Nat.ble 5 t.1 then 3 else 0) = (if 5 ≤ t.1 then 3 else 0) := by
      by_cases h5 : 5 ≤ t.1
      · rw [if_pos h5, if_pos ((nat_ble_eq_true _ _).mpr h5)]
      · rw [if_neg h5, if_neg (fun hb => h5 ((nat_ble_eq_true _ _).mp hb))]
    let S_idx : Finset (Fin 6) := univ.filter fun i : Fin 6 =>
      bitAt (a i) t.1 = true ∧
      Nat.ble ((if 5 ≤ t.1 then 3 else 0) + (if i = vs1_i ∨ i = vs2_i then 1 else 0) + fut7 (a i) t.1 + bon i.1 (perm20 pid t.1)) k = true
    have hcard_S : S_idx.card =
        (if bitAt (a 0) t.1 && Nat.ble ((if Nat.ble 5 t.1 then 3 else 0) + (if Nat.beq vs1_i.1 0 || Nat.beq vs2_i.1 0 then 1 else 0) + fut7 (a 0) t.1 + bon 0 (perm20 pid t.1)) k then 1 else 0) +
        (if bitAt (a 1) t.1 && Nat.ble ((if Nat.ble 5 t.1 then 3 else 0) + (if Nat.beq vs1_i.1 1 || Nat.beq vs2_i.1 1 then 1 else 0) + fut7 (a 1) t.1 + bon 1 (perm20 pid t.1)) k then 1 else 0) +
        (if bitAt (a 2) t.1 && Nat.ble ((if Nat.ble 5 t.1 then 3 else 0) + (if Nat.beq vs1_i.1 2 || Nat.beq vs2_i.1 2 then 1 else 0) + fut7 (a 2) t.1 + bon 2 (perm20 pid t.1)) k then 1 else 0) +
        (if bitAt (a 3) t.1 && Nat.ble ((if Nat.ble 5 t.1 then 3 else 0) + (if Nat.beq vs1_i.1 3 || Nat.beq vs2_i.1 3 then 1 else 0) + fut7 (a 3) t.1 + bon 3 (perm20 pid t.1)) k then 1 else 0) +
        (if bitAt (a 4) t.1 && Nat.ble ((if Nat.ble 5 t.1 then 3 else 0) + (if Nat.beq vs1_i.1 4 || Nat.beq vs2_i.1 4 then 1 else 0) + fut7 (a 4) t.1 + bon 4 (perm20 pid t.1)) k then 1 else 0) +
        (if bitAt (a 5) t.1 && Nat.ble ((if Nat.ble 5 t.1 then 3 else 0) + (if Nat.beq vs1_i.1 5 || Nat.beq vs2_i.1 5 then 1 else 0) + fut7 (a 5) t.1 + bon 5 (perm20 pid t.1)) k then 1 else 0) := by
      have h6 : S_idx.card = ∑ i : Fin 6, if i ∈ S_idx then 1 else 0 := by
        rw [Finset.sum_boole, Nat.cast_id]; congr 1; ext i; simp
      have hterm : ∀ i : Fin 6, (if i ∈ S_idx then 1 else 0) =
          if bitAt (a i) t.1 && Nat.ble ((if Nat.ble 5 t.1 then 3 else 0) + (if Nat.beq vs1_i.1 i.1 || Nat.beq vs2_i.1 i.1 then 1 else 0) + fut7 (a i) t.1 + bon i.1 (perm20 pid t.1)) k then 1 else 0 := by
        intro i; simp only [S_idx, mem_filter, mem_univ, true_and, hbase_eq, hbeqi i, Bool.and_eq_true]
      rw [h6, sum_congr rfl (fun i _ => hterm i), Fin.sum_univ_six]; rfl
    have hcard_le : ((A t).filter fun v => score t v ≤ k).card ≤ S_idx.card := by
      refine card_le_card_of_injOn (fun v => if h : ∃ i : Fin 6, slotV i = v then h.choose else 0) ?_ ?_
      · intro v hv
        have hv' := mem_filter.mp hv
        obtain ⟨i, rfl, hbit⟩ := (mem_filter.mp hv'.1).2
        have hhex : ∃ j : Fin 6, slotV j = slotV i := ⟨i, rfl⟩
        have hch : hhex.choose = i := hslot_inj hhex.choose_spec
        simp only [hhex, ↓reduceDIte, hch]
        have hsc : score t (slotV i) = (if 5 ≤ t.1 then 3 else 0) + (if i = vs1_i ∨ i = vs2_i then 1 else 0) + fut7 (a i) t.1 + bon i.1 (perm20 pid t.1) := by
          simp only [score, hhex, ↓reduceDIte, hch]
        exact mem_filter.mpr ⟨mem_univ _, hbit, (nat_ble_eq_true _ _).mpr (hsc ▸ hv'.2)⟩
      · intro v1 hv1 v2 hv2 heq
        obtain ⟨i1, rfl, _⟩ := (mem_filter.mp (mem_filter.mp hv1).1).2
        obtain ⟨i2, rfl, _⟩ := (mem_filter.mp (mem_filter.mp hv2).1).2
        have h1 : ∃ j : Fin 6, slotV j = slotV i1 := ⟨i1, rfl⟩
        have h2 : ∃ j : Fin 6, slotV j = slotV i2 := ⟨i2, rfl⟩
        have hc1 : h1.choose = i1 := hslot_inj h1.choose_spec
        have hc2 : h2.choose = i2 := hslot_inj h2.choose_spec
        simp only [h1, h2, ↓reduceDIte, hc1, hc2] at heq
        exact congrArg slotV heq
    exact hcard_le.trans (hcard_S.symm ▸ hst)
  rcases hvalidT2 with hn3_zero | ⟨hn3_le1, hsh⟩
  · exact close_of_k7_exact_sched_T2_n3_zero L hsize hlin hcov hb3 hn3_zero hMcore c3 hc3 S
      (fun B v hv => (hS (c3 B) v).mpr ⟨B, rfl, hv⟩) cols hcols_inj s1 s2 A hneed_eq score hscore_le hscore_cnt
  · exact close_of_k7_exact_sched_T2_shared L hsize hlin hcov hb3 hn3_le1 hMcore c3 hc3 S
      (fun B v hv => (hS (c3 B) v).mpr ⟨B, rfl, hv⟩) cols hcols_inj s1 s2 hsh A hneed_eq score hscore_le hscore_cnt



private lemma state_of_du (d u : ℕ) (hd : d ≤ 2)
    (hu_lt : u < 128) (hpop : pop7 u = d) :
    ∃ k < 29, stateDeg k = d ∧ stateU k = u := by
  have h : ∀ u' : Fin 128, pop7 u'.1 ≤ 2 →
      uToK u'.1 < 29 ∧ stateDeg (uToK u'.1) = pop7 u'.1 ∧ stateU (uToK u'.1) = u'.1 := by decide +kernel
  have hle : pop7 (⟨u, hu_lt⟩ : Fin 128).1 ≤ 2 := by dsimp; omega
  obtain ⟨h1, h2, h3⟩ := h ⟨u, hu_lt⟩ hle
  exact ⟨uToK u, h1, h2.trans hpop, h3⟩

private lemma mkMask7_lt (p : Fin 7 → Prop) [DecidablePred p] :
    (if p 0 then 1 else 0) + (if p 1 then 2 else 0) + (if p 2 then 4 else 0) +
    (if p 3 then 8 else 0) + (if p 4 then 16 else 0) + (if p 5 then 32 else 0) +
    (if p 6 then 64 else 0) < 128 := by
  have h : ∀ (q : Prop) [Decidable q] (m : ℕ), (if q then m else 0) ≤ m := fun _ _ _ => by split_ifs <;> omega
  have h0 := h (p 0) 1; have h1 := h (p 1) 2; have h2 := h (p 2) 4
  have h3 := h (p 3) 8; have h4 := h (p 4) 16; have h5 := h (p 5) 32; have h6 := h (p 6) 64
  omega

private lemma base2_bits (b0 b1 b2 b3 b4 b5 b6 : ℕ)
    (h0 : b0 ≤ 1) (h1 : b1 ≤ 1) (h2 : b2 ≤ 1) (h3 : b3 ≤ 1)
    (h4 : b4 ≤ 1) (h5 : b5 ≤ 1) (h6 : b6 ≤ 1) :
    (b0 + 2 * b1 + 4 * b2 + 8 * b3 + 16 * b4 + 32 * b5 + 64 * b6) / 2 ^ 0 % 2 = b0 ∧
    (b0 + 2 * b1 + 4 * b2 + 8 * b3 + 16 * b4 + 32 * b5 + 64 * b6) / 2 ^ 1 % 2 = b1 ∧
    (b0 + 2 * b1 + 4 * b2 + 8 * b3 + 16 * b4 + 32 * b5 + 64 * b6) / 2 ^ 2 % 2 = b2 ∧
    (b0 + 2 * b1 + 4 * b2 + 8 * b3 + 16 * b4 + 32 * b5 + 64 * b6) / 2 ^ 3 % 2 = b3 ∧
    (b0 + 2 * b1 + 4 * b2 + 8 * b3 + 16 * b4 + 32 * b5 + 64 * b6) / 2 ^ 4 % 2 = b4 ∧
    (b0 + 2 * b1 + 4 * b2 + 8 * b3 + 16 * b4 + 32 * b5 + 64 * b6) / 2 ^ 5 % 2 = b5 ∧
    (b0 + 2 * b1 + 4 * b2 + 8 * b3 + 16 * b4 + 32 * b5 + 64 * b6) / 2 ^ 6 % 2 = b6 := by
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

private lemma bitAt_mkMask7 (p : Fin 7 → Prop) [DecidablePred p] (c : Fin 7) :
    bitAt ((if p 0 then 1 else 0) + (if p 1 then 2 else 0) + (if p 2 then 4 else 0) +
           (if p 3 then 8 else 0) + (if p 4 then 16 else 0) + (if p 5 then 32 else 0) +
           (if p 6 then 64 else 0)) c.1 = decide (p c) := by
  let b0 : ℕ := if p 0 then 1 else 0
  let b1 : ℕ := if p 1 then 1 else 0
  let b2 : ℕ := if p 2 then 1 else 0
  let b3 : ℕ := if p 3 then 1 else 0
  let b4 : ℕ := if p 4 then 1 else 0
  let b5 : ℕ := if p 5 then 1 else 0
  let b6 : ℕ := if p 6 then 1 else 0
  have hb0 : b0 ≤ 1 := by dsimp [b0]; split_ifs <;> omega
  have hb1 : b1 ≤ 1 := by dsimp [b1]; split_ifs <;> omega
  have hb2 : b2 ≤ 1 := by dsimp [b2]; split_ifs <;> omega
  have hb3 : b3 ≤ 1 := by dsimp [b3]; split_ifs <;> omega
  have hb4 : b4 ≤ 1 := by dsimp [b4]; split_ifs <;> omega
  have hb5 : b5 ≤ 1 := by dsimp [b5]; split_ifs <;> omega
  have hb6 : b6 ≤ 1 := by dsimp [b6]; split_ifs <;> omega
  have hmul : ∀ (q : Prop) [Decidable q] (m : ℕ), (if q then m else 0) = m * (if q then 1 else 0) :=
    fun _ _ _ => by split_ifs <;> omega
  have hsum : (if p 0 then 1 else 0) + (if p 1 then 2 else 0) + (if p 2 then 4 else 0) +
      (if p 3 then 8 else 0) + (if p 4 then 16 else 0) + (if p 5 then 32 else 0) +
      (if p 6 then 64 else 0) = b0 + 2 * b1 + 4 * b2 + 8 * b3 + 16 * b4 + 32 * b5 + 64 * b6 := by
    rw [hmul (p 1) 2, hmul (p 2) 4, hmul (p 3) 8, hmul (p 4) 16, hmul (p 5) 32, hmul (p 6) 64]
  obtain ⟨r0, r1, r2, r3, r4, r5, r6⟩ := base2_bits b0 b1 b2 b3 b4 b5 b6 hb0 hb1 hb2 hb3 hb4 hb5 hb6
  rw [hsum]; unfold bitAt
  fin_cases c
  · rw [r0]; dsimp only [b0]; by_cases h : p 0; · simp [h]
    · simp [h]; rfl
  · rw [r1]; dsimp only [b1]; by_cases h : p 1; · simp [h]
    · simp [h]; rfl
  · rw [r2]; dsimp only [b2]; by_cases h : p 2; · simp [h]
    · simp [h]; rfl
  · rw [r3]; dsimp only [b3]; by_cases h : p 3; · simp [h]
    · simp [h]; rfl
  · rw [r4]; dsimp only [b4]; by_cases h : p 4; · simp [h]
    · simp [h]; rfl
  · rw [r5]; dsimp only [b5]; by_cases h : p 5; · simp [h]
    · simp [h]; rfl
  · rw [r6]; dsimp only [b6]; by_cases h : p 6; · simp [h]
    · simp [h]; rfl

private lemma mkMask7_pop (p : Fin 7 → Prop) [DecidablePred p] :
    pop7 ((if p 0 then 1 else 0) + (if p 1 then 2 else 0) + (if p 2 then 4 else 0) +
          (if p 3 then 8 else 0) + (if p 4 then 16 else 0) + (if p 5 then 32 else 0) +
          (if p 6 then 64 else 0)) = (univ.filter p).card := by
  rw [pop7_eq_card _ (mkMask7_lt p)]
  congr 1; ext c
  simp only [mem_filter, mem_univ, true_and, bitAt_mkMask7 p c, decide_eq_true_eq]


private lemma choose2_triple_lb (a b : ℕ) (ha : a ≤ 3) (hb : b ≤ 3) :
    qPairs6 (6 - a - b) ≤ a * (a - 1) / 2 + b * (b - 1) / 2 := by
  have h : ∀ (x y : Fin 4), qPairs6 (6 - x.1 - y.1) ≤ x.1 * (x.1 - 1) / 2 + y.1 * (y.1 - 1) / 2 := by decide
  exact h ⟨a, by omega⟩ ⟨b, by omega⟩



open WTree

private def slotHasW1 (u0 u1 u2 u3 u4 u5 u : ℕ) : Bool :=
  (Nat.beq (cntBit6 u0 u1 u2 u3 u4 u5 0) 1 && bitAt u 0) ||
  (Nat.beq (cntBit6 u0 u1 u2 u3 u4 u5 1) 1 && bitAt u 1) ||
  (Nat.beq (cntBit6 u0 u1 u2 u3 u4 u5 2) 1 && bitAt u 2) ||
  (Nat.beq (cntBit6 u0 u1 u2 u3 u4 u5 3) 1 && bitAt u 3) ||
  (Nat.beq (cntBit6 u0 u1 u2 u3 u4 u5 4) 1 && bitAt u 4) ||
  (Nat.beq (cntBit6 u0 u1 u2 u3 u4 u5 5) 1 && bitAt u 5) ||
  (Nat.beq (cntBit6 u0 u1 u2 u3 u4 u5 6) 1 && bitAt u 6)

private def detZeroBon (u0 u1 u2 u3 u4 u5 : ℕ) (i c : ℕ) : ℕ :=
  let ui := match i with | 0 => u0 | 1 => u1 | 2 => u2 | 3 => u3 | 4 => u4 | _ => u5
  if Nat.blt c 5 && Nat.beq (cntBit6 u0 u1 u2 u3 u4 u5 c) 0 && slotHasW1 u0 u1 u2 u3 u4 u5 ui then 1 else 0

private def pair10 (c1 c2 : ℕ) : ℕ :=
  match c1, c2 with
  | 0, 1 => 0 | 0, 2 => 1 | 0, 3 => 2 | 0, 4 => 3
  | 1, 2 => 4 | 1, 3 => 5 | 1, 4 => 6
  | 2, 3 => 7 | 2, 4 => 8 | _, _ => 9

private def bonM2 (u0 u1 u2 u3 u4 u5 c1 c2 i c : ℕ) : ℕ :=
  if Nat.beq i 5 && (Nat.beq c c1 || Nat.beq c c2) then 1
  else detZeroBon u0 u1 u2 u3 u4 u5 i c

private def isValid6N1 (k0 k1 k2 k3 k4 k5 : ℕ) : Bool :=
  let d0 := stateDeg k0; let d1 := stateDeg k1; let d2 := stateDeg k2
  let d3 := stateDeg k3; let d4 := stateDeg k4; let d5 := stateDeg k5
  if !Nat.beq (d0 + d1 + d2 + d3 + d4 + d5) 9 then false else
  let u0 := stateU k0; let u1 := stateU k1; let u2 := stateU k2
  let u3 := stateU k3; let u4 := stateU k4; let u5 := stateU k5
  let w0 := cntBit6 u0 u1 u2 u3 u4 u5 0; let w1 := cntBit6 u0 u1 u2 u3 u4 u5 1
  let w2 := cntBit6 u0 u1 u2 u3 u4 u5 2; let w3 := cntBit6 u0 u1 u2 u3 u4 u5 3
  let w4 := cntBit6 u0 u1 u2 u3 u4 u5 4; let w5 := cntBit6 u0 u1 u2 u3 u4 u5 5
  let w6 := cntBit6 u0 u1 u2 u3 u4 u5 6
  if !(Nat.ble w0 w1 && Nat.ble w1 w2 && Nat.ble w2 w3 && Nat.ble w3 w4 &&
       Nat.ble w5 w6 && Nat.ble w6 3) then false else
  if !(Nat.ble (cntBoth6 u0 u1 u2 u3 u4 u5 5 6) 1) then false else
  if !(Nat.ble (cntBoth6 u0 u1 u2 u3 u4 u5 0 5) 2 && Nat.ble (cntBoth6 u0 u1 u2 u3 u4 u5 1 5) 2 &&
       Nat.ble (cntBoth6 u0 u1 u2 u3 u4 u5 2 5) 2 && Nat.ble (cntBoth6 u0 u1 u2 u3 u4 u5 3 5) 2 &&
       Nat.ble (cntBoth6 u0 u1 u2 u3 u4 u5 4 5) 2 && Nat.ble (cntBoth6 u0 u1 u2 u3 u4 u5 0 6) 2 &&
       Nat.ble (cntBoth6 u0 u1 u2 u3 u4 u5 1 6) 2 && Nat.ble (cntBoth6 u0 u1 u2 u3 u4 u5 2 6) 2 &&
       Nat.ble (cntBoth6 u0 u1 u2 u3 u4 u5 3 6) 2 && Nat.ble (cntBoth6 u0 u1 u2 u3 u4 u5 4 6) 2) then false else
  let qp := qPairs6 w0 + qPairs6 w1 + qPairs6 w2 + qPairs6 w3 + qPairs6 w4 + qPairs3 w5 + qPairs3 w6
  let qtri := qTri6 w0 + qTri6 w1 + qTri6 w2 + qTri6 w3 + qTri6 w4 + qTri3 w5 + qTri3 w6
  Nat.ble qp 21 && Nat.ble (3 * qtri) 21 && !(Nat.beq w0 0 && Nat.blt 6 qtri)

private def isMA (key : ℕ) : Bool :=
  match key with
  | 106226622 => true
  | 106227376 => true
  | 106229812 => true
  | 106230827 => true
  | 106230885 => true
  | 106231668 => true
  | 106232509 => true
  | 106233292 => true
  | 106233321 => true
  | 106234191 => true
  | 106235032 => true
  | 106251011 => true
  | 106251765 => true
  | 106254201 => true
  | 106255216 => true
  | 106255274 => true
  | 106256057 => true
  | 106257681 => true
  | 106258580 => true
  | 106270180 => true
  | 106270905 => true
  | 106271717 => true
  | 106275342 => true
  | 106275371 => true
  | 106275400 => true
  | 106276067 => true
  | 106276096 => true
  | 106276125 => true
  | 106276154 => true
  | 106276908 => true
  | 106277749 => true
  | 106278590 => true
  | 106279431 => true
  | 106279547 => true
  | 106279576 => true
  | 106279605 => true
  | 106279634 => true
  | 106280388 => true
  | 106280417 => true
  | 106281229 => true
  | 106282911 => true
  | 106282940 => true
  | _ => false

private def isM2 (key : ℕ) : Bool :=
  Nat.beq key 106221402 || Nat.beq key 106222127 || Nat.beq key 106222939

set_option maxRecDepth 200000 in
private def wTree0 : WTree := N 1924178 (N 1675962 (N 1116730 (N 1091588 (N 1070562 (N 1068793 (N 1066239 (N 1062757 (nl 1061945 0x14b88d93b7e 0x14b88b93b7e) (N 1065400 (L 0x14b88793b7e) (nl 1066237 0x11a9b193b7e 0x194b88793b7e))) (N 1068760 (nl 1067919 0x12a9b193b7e 0x18e84d33b7e) (N 1068764 (L 0x851aac117e7f) (nl 1068765 0x11a9b193b7e 0x141e89299bff)))) (N 1068881 (N 1068822 (nl 1068821 0x111c8531bb7f 0x1011c8531bb7f) (N 1068851 (L 0x11acb193b7e) (nl 1068880 0x111c8531bb7f 0x11aab193b7e))) (N 1069722 (nl 1069721 0x144a3d119bff 0x11aaa9a3b7e) (N 1070533 (L 0x145238ba1bff) (nl 1070534 0x11ca69a3b7e 0x145434ba1bff))))) (N 1090626 (N 1089876 (N 1086331 (nl 1070563 0x311a94d63b7e 0x145234ba2bff) (N 1087143 (L 0x15388b93b7e) (nl 1089702 0x15388793b7e 0x11aab193b7e))) (N 1090539 (nl 1089905 0x111c85917b7f 0x11aab193b7e) (N 1090541 (L 0x198a395a3b7e) (nl 1090597 0x12aab193b7e 0x14a6b193b7e)))) (N 1090688 (N 1090631 (nl 1090630 0x311aab193b7e 0x11a9b193b7e) (N 1090659 (L 0x141e89495bff) (nl 1090687 0x111c85517b7f 0x1011c85517b7f))) (N 1090747 (N 1090717 (L 0x11acb193b7e) (nl 1090746 0x111c85517b7f 0x11aab193b7e)) (N 1091471 (L 0x14523d115bff) (nl 1091587 0x11b89993b7e 0x11aaa9a3b7e)))))) (N 1114295 (N 1114089 (N 1092428 (N 1092312 (nl 1092311 0x144a38da1bff 0xf11b89993b7e) (N 1092399 (L 0x11e86933b7e) (nl 1092400 0x11ca69a3b7e 0x144c34da1bff))) (N 1111531 (nl 1092429 0x191a94d63b7e 0x144a34da2bff) (N 1114062 (L 0x1638878bb7e) (nl 1114087 0x11acb18bb7e 0x198a399a3b7e)))) (N 1114207 (N 1114174 (nl 1114145 0x12aab18bb7e 0x14a6b18bb7e) (N 1114178 (L 0x491aab193b7e) (nl 1114179 0x11a9b18bb7e 0x14349d08dbff))) (N 1114236 (nl 1114235 0x291c84b2bb7f 0x1191c84b2bb7f) (N 1114265 (L 0x11acb18bb7e) (nl 1114294 0x291c84b2bb7f 0x11a9b18bb7e))))) (N 1115078 (N 1115046 (N 1115017 (nl 1115015 0x14329d10dbff 0x311aaa3a3b7e) (N 1115019 (L 0x12a9b18bb7e) (nl 1115020 0x11a9b18bb7e 0x142e8948dbff))) (N 1115075 (nl 1115048 0x112c8550fb7f 0x591c84b33b7f) (N 1115076 (L 0x12acb18bb7e) (nl 1115077 0x1491c84b33b7f 0x11acb18bb7e)))) (N 1116697 (N 1115860 (nl 1115858 0x14525d10dbff 0x12b8998bb7e) (N 1115918 (L 0x11b8998bb7e) (nl 1115919 0x11aca9a3b7e 0x141a98da1bff))) (N 1116700 (N 1116698 (L 0x18e84d2bb7e) (nl 1116699 0xf12b8998bb7e 0x12e8692bb7e)) (N 1116701 (L 0xf11b8998bb7e) (nl 1116702 0x11e8692bb7e 0x144e84d0dbff))))))) (N 1164695 (N 1162955 (N 1139466 (N 1138567 (N 1116758 (nl 1116731 0x11cc69a3b7e 0x141c94da1bff) (N 1116759 (L 0x21ac69a3b7e) (nl 1116760 0x11a5712bb7e 0x141a94da2bff))) (N 1138684 (nl 1138683 0x1538c91bb7e 0x14b2d11bb7e) (N 1139406 (L 0x14523d115bff) (nl 1139408 0x1638c51bb7e 0x14b8c51bb7e)))) (N 1141091 (N 1140307 (nl 1139467 0x1534d11bb7e 0x14525d10dbff) (N 1141086 (L 0x11acb11bb7e) (nl 1141090 0x18e8591bb7e 0x1568691bb7e))) (N 1141147 (nl 1141119 0x144e84d0dbff 0x11cc711bb7e) (N 1141148 (L 0x21ac711bb7e) (nl 1162865 0x11ac711bb7e 0x14e2b09bb7e))))) (N 1163797 (N 1163073 (N 1163043 (nl 1162956 0xf1538c91bb7e 0x1568a89bb7e) (N 1163044 (L 0x14d2d09bb7e) (nl 1163072 0x14543d095bff 0x11a9b09bb7e))) (N 1163794 (nl 1163793 0x14523d096bff 0x14e1b09bb7e) (N 1163795 (L 0xf1638c51bb7e) (nl 1163796 0x1668a49bb7e 0xf14b8c51bb7e)))) (N 1163855 (N 1163826 (nl 1163798 0x14e8a49bb7e 0x142e8948dbff) (N 1163827 (L 0x1554d09bb7e) (nl 1163854 0x14545d08dbff 0x2534d09bb7e))) (N 1164638 (N 1163856 (L 0x11acb09bb7e) (nl 1164634 0x14525d08ebff 0x18e8989bb7e)) (N 1164639 (L 0x1568a89bb7e) (nl 1164667 0x144e88c8dbff 0x11ccb09bb7e)))))) (N 1654129 (N 1646527 (N 1165480 (N 1165475 (nl 1164696 0x21acb09bb7e 0x11acb09bb7e) (N 1165478 (L 0x28e8589bb7e) (nl 1165479 0x2568689bb7e 0x11d8589bb7e))) (N 1165508 (nl 1165507 0x144e84c8ebff 0x21cc709bb7e) (N 1165536 (L 0x11cc709bb7e) (nl 1626256 0x21ac709bb7e 0x19c239993e7e)))) (N 1651575 (N 1648093 (nl 1647281 0x14b18dc377e 0x14b28bc377e) (N 1650736 (L 0x14b487c377e) (nl 1651573 0x11a9a9c377e 0x194b88793e7e))) (N 1654096 (nl 1653255 0x12a9a5c377e 0x14f04d5377e) (N 1654100 (L 0x3d1aac117e7f) (nl 1654101 0x191a9b193e7e 0x141e8a2997ff))))) (N 1655898 (N 1654217 (N 1654158 (nl 1654157 0x111c4535377f 0x1011c4535377f) (N 1654187 (L 0x11aca3c377e) (nl 1654216 0x111c2535377f 0x11aaa3c377e))) (N 1655058 (nl 1655057 0x14323535377f 0x11aaa9c377e) (N 1655869 (L 0x14c238b897ff) (nl 1655870 0x11ca69c377e 0x14c434b897ff)))) (N 1675038 (N 1670829 (nl 1655899 0x191a9711be7e 0x142a3594b77f) (N 1671667 (L 0x14b28dc377e) (nl 1672479 0x15328bc377e 0x153487c377e))) (N 1675875 (N 1675212 (L 0x11aaa9c377e) (nl 1675241 0x111c2595377f 0x11aaa9c377e)) (N 1675877 (L 0x19c239593e7e) (nl 1675933 0x12aaa5c377e 0x14a6a5c377e)))))))) (N 1749131 (N 1700412 (N 1696867 (N 1676923 (N 1676024 (N 1675967 (nl 1675966 0x194b88793e7e 0x11a9a5c377e) (N 1675995 (L 0x141e8a4957ff) (nl 1676023 0x111c4555377f 0x1011c4555377f))) (N 1676082 (nl 1676053 0x11aca5c377e 0x111c1555377f) (N 1676083 (L 0x11a9a5c377e) (nl 1676807 0x142a3555377f 0x11b199c377e)))) (N 1677736 (N 1677647 (nl 1676924 0x11aaa9c377e 0x14c238d857ff) (N 1677648 (L 0xf11b199c377e) (nl 1677735 0x11f0595377e 0x11ca69c377e))) (N 1677765 (nl 1677764 0x14c434d857ff 0x191a94d53e7e) (N 1695189 (L 0x14323594777f) (nl 1696027 0x14b48dc377e 0x15348bc377e))))) (N 1699572 (N 1699510 (N 1699423 (nl 1699398 0x163487c377e 0x11aca9c377e) (N 1699425 (L 0x19c23998be7e) (nl 1699481 0x12aaa9c377e 0x14a6a9c377e))) (N 1699515 (nl 1699514 0x194b88b8be7e 0x11a9a9c377e) (N 1699543 (L 0x14361b08d7ff) (nl 1699571 0x111c4594b77f 0x1011c4594b77f)))) (N 1700353 (N 1699630 (nl 1699601 0x11aca9c377e 0x111c1594b77f) (N 1699631 (L 0x11aaa9c377e) (nl 1700351 0x142a3594b77f 0x194b8878be7e))) (N 1700382 (N 1700355 (L 0x12a9a5c377e) (nl 1700356 0x11a9a5c377e 0x142e8a48d7ff)) (N 1700384 (L 0x112c4554b77f) (nl 1700411 0x111c4554777f 0x12aca5c377e)))))) (N 1724020 (N 1702036 (N 1701254 (N 1700414 (nl 1700413 0x1011c4554777f 0x11aca5c377e) (N 1701194 (L 0x14c25c50d7ff) (nl 1701196 0x12b199c377e 0x11b199c377e))) (N 1702033 (nl 1701255 0x11aca9c377e 0x141b88d857ff) (N 1702034 (L 0x14f04d4b77e) (nl 1702035 0xf12b199c377e 0x12f0594b77e)))) (N 1702094 (N 1702038 (nl 1702037 0xf11b199c377e 0x11f0594b77e) (N 1702066 (L 0x14c614d0d7ff) (nl 1702067 0x11cc69c377e 0x141d84d857ff))) (N 1702096 (nl 1702095 0x21ac69c377e 0x11a5594b77e) (N 1723903 (L 0x141a5594b77f) (nl 1724019 0x1531e11b77e 0x11aae15377e))))) (N 1726483 (N 1725643 (N 1724744 (nl 1724742 0x141a9691b77f 0x1631e11b77e) (N 1724802 (L 0x1531e11b77e) (nl 1724803 0x11ace15377e 0x141ac651777f))) (N 1726426 (nl 1726422 0x11a5994b77e 0x18f0591b77e) (N 1726427 (L 0x11f0595377e) (nl 1726455 0x141b1591b77f 0x11c5594b77e)))) (N 1748379 (N 1748201 (nl 1726484 0x21a5594b77e 0x11a5594b77e) (N 1748291 (L 0x14f0a89b77e) (nl 1748292 0xf1531e11b77e 0x1570a89b77e))) (N 1748409 (N 1748380 (L 0x11cae0d377e) (nl 1748408 0x1041a9691b77f 0x11a9a89b77e)) (N 1749129 (L 0x141a9a89b77f) (nl 1749130 0x14f0a49b77e 0xf1631e11b77e))))))) (N 1895524 (N 1750844 (N 1749974 (N 1749163 (N 1749133 (nl 1749132 0x1670a49b77e 0xf1531e11b77e) (N 1749134 (L 0x14f0a49b77e) (nl 1749162 0x142e8a48d7ff 0x11cce0d377e))) (N 1749191 (nl 1749190 0x1041ac651777f 0x21ace0d377e) (N 1749192 (L 0x11aca49777e) (nl 1749970 0x141aca49777f 0x18f0989b77e)))) (N 1750811 (N 1750003 (nl 1749975 0x11f098d377e 0x141b1989b77f) (N 1750031 (L 0x11c598cb77e) (nl 1750032 0x21a598cb77e 0x11a598cb77e))) (N 1750815 (nl 1750814 0x28f0589b77e 0x21f058d377e) (N 1750816 (L 0x11d1589b77e) (nl 1750843 0x141d1589b77f 0x21c558cb77e))))) (N 1821343 (N 1775200 (N 1772681 (nl 1750872 0x11c558cb77e 0x21a558cb77e) (N 1773518 (L 0x11a9a99377e) (nl 1773520 0x194b88793e7e 0x12a9a59377e))) (N 1797820 (nl 1796983 0x18f04d3377e 0x11aaa99377e) (N 1797822 (L 0x198a395a3e7e) (nl 1797878 0x12aaa59377e 0x14a6a59377e)))) (N 1894713 (N 1821370 (nl 1821368 0x11aca98b77e 0x198a399a3e7e) (N 1821426 (L 0x12aaa98b77e) (nl 1870146 0x14a6a98b77e 0x14f0a89b77e))) (N 1895467 (N 1894742 (L 0x111c2595377f) (nl 1895463 0x11aaa9c377e 0x194b88793e7e)) (N 1895468 (L 0x11a9a5c377e) (nl 1895496 0x2c36186b1f7f 0x111c4555377f)))))) (N 1921534 (N 1899759 (N 1897990 (N 1896308 (nl 1895525 0x1011c4555377f 0x11aca5c377e) (N 1897148 (L 0x11b199c377e) (nl 1897149 0xf11b199c377e 0x11f0595377e))) (N 1898106 (nl 1898077 0x191a9b193e7e 0x111c2535377f) (N 1898107 (L 0x11aaa3c377e) (nl 1898947 0x14323535377f 0x11aaa9c377e)))) (N 1919852 (N 1900629 (nl 1899788 0x11ca69c377e 0x311b84d33e7e) (N 1900630 (L 0x11a9a5c377e) (nl 1901471 0x1433187a17ff 0x142a3555377f))) (N 1919883 (nl 1919854 0x194b8878be7e 0x12a9a5c377e) (N 1919912 (L 0x112c4554b77f) (nl 1920695 0x12aca5c377e 0x12b199c377e))))) (N 1922438 (N 1922379 (N 1921536 (nl 1921535 0x14f04d4b77e 0xf12b199c377e) (N 1922375 (L 0x12f0594b77e) (nl 1922377 0xcd1a9c11be7f 0x192a9b18be7e))) (N 1922408 (nl 1922380 0x191a9b18be7e 0x5c6628695f7f) (N 1922436 (L 0x111c4534b77f) (nl 1922437 0x1011c4534b77f 0x11aca3c377e)))) (N 1923336 (N 1922495 (nl 1922466 0x141a5d1497ff 0x592c24733e7f) (N 1922496 (L 0x11aaa3c377e) (nl 1923278 0x142a3d1497ff 0x11aca9c377e))) (N 1924119 (N 1923337 (L 0x11aaa9c377e) (nl 1924118 0x14c238b897ff 0x21ac69c377e)) (N 1924148 (L 0x11a5594b77e) (nl 1924149 0x11ca69c377e 0x14c434b897ff))))))))) (N 2453920 (N 2402586 (N 2337950 (N 1972085 (N 1971153 (N 1946885 (N 1946768 (nl 1945923 0x142a3594b77f 0x18f04d3377e) (N 1946826 (L 0x11b1e13377e) (nl 1946884 0x11ace15377e 0x11aae15377e))) (N 1948537 (nl 1947725 0x14323633377f 0x191a9b11be7e) (N 1948566 (L 0x191c9711be7e) (nl 1970312 0x191a9711be7e 0x28f04cb377e)))) (N 1971214 (N 1971157 (nl 1971156 0x14f0a29b77e 0xf11b1e13377e) (N 1971158 (L 0x11f0a2b377e) (nl 1971186 0x141e8a2997ff 0x11cce0d377e))) (N 1971244 (nl 1971215 0x21ace0d377e 0x191acb09be7e) (N 1971245 (L 0x11cae0d377e) (nl 1971274 0x104323633377f 0x14323a2b377f))))) (N 2336147 (N 2330173 (N 1972925 (nl 1972114 0x191c9b09be7e 0x191a9b09be7e) (N 1972926 (L 0x1a1c9709be7e) (nl 2329419 0x191c9709be7e 0x14b88d93e7e))) (N 2333628 (nl 2330985 0x14b88b93e7e 0x14b88793e7e) (N 2334465 (L 0x11a9b193e7e) (nl 2334467 0x311aab193e7e 0x12a9b193e7e)))) (N 2337049 (N 2336992 (nl 2336988 0x18e8591be7e 0x3d1a9c11be7f) (N 2336993 (L 0x11a9b193e7e) (nl 2337021 0x2c1e8a2997ff 0x111c4531be7f))) (N 2337108 (N 2337050 (L 0x1011c4531be7f) (nl 2337079 0x11acb193e7e 0x291c2535377f)) (N 2337109 (L 0x11aab193e7e) (nl 2337949 0x2c323535377f 0x11aab193e7e)))))) (N 2379850 (N 2377994 (N 2354446 (N 2338762 (nl 2338761 0x146238b89f7f 0x11ca7193e7e) (N 2338790 (L 0x146434b89f7f) (nl 2338791 0x11a9711be7e 0x2c2a3594b77f))) (N 2355490 (nl 2354653 0x1c239993e7e 0x11b89993e7e) (N 2355492 (L 0x14b88793e7e) (nl 2357172 0x12b89593e7e 0x14e84d53e7e)))) (N 2379158 (N 2378832 (nl 2378201 0x1c239993e7e 0x11b89993e7e) (N 2378955 (L 0x1c239993e7e) (nl 2379129 0x11b89993e7e 0x111c25917e7f))) (N 2379767 (nl 2379672 0x11b89993e7e 0x1c239593e7e) (N 2379792 (L 0x11b89593e7e) (nl 2379794 0x14b88793e7e 0x12b89593e7e))))) (N 2380724 (N 2379940 (N 2379883 (nl 2379879 0x1c269593e7e 0x14b88793e7e) (N 2379884 (L 0x11b89593e7e) (nl 2379912 0x74329475377f 0x111c45517e7f))) (N 2379970 (nl 2379941 0x1011c45517e7f 0x11b89593e7e) (N 2379999 (L 0x291c1555377f) (nl 2380000 0x11b89593e7e 0x2c2a3555377f)))) (N 2381565 (N 2380841 (nl 2380840 0x15388d93e7e 0x15388d93e7e) (N 2381474 (L 0x146238d85f7f) (nl 2381564 0x14e84d53e7e 0xf15388d93e7e))) (N 2381681 (N 2381652 (L 0x15684d53e7e) (nl 2381653 0x15584d93e7e 0x146434d85f7f)) (N 2381682 (L 0x11a94d53e7e) (nl 2402354 0x2c323594777f 0x1c25998be7e))))))) (N 2405984 (N 2404270 (N 2403432 (N 2403340 (N 2403192 (nl 2402588 0x14b88d8be7e 0x12b8998be7e) (N 2403220 (L 0x1c25998be7e) (nl 2403315 0x1c23998be7e 0x11b8998be7e))) (N 2403398 (nl 2403342 0x14b88b8be7e 0x12b8998be7e) (N 2403427 (L 0x1c26998be7e) (nl 2403431 0x14b88b8be7e 0x11b8998be7e)))) (N 2403547 (N 2403488 (nl 2403460 0x14361988df7f 0x291c4594b77f) (N 2403489 (L 0x1191c4594b77f) (nl 2403518 0x11b8998be7e 0x291c1594b77f))) (N 2404152 (nl 2403548 0x11b8998be7e 0x2c2a3594b77f) (N 2404154 (L 0x14b8878be7e) (nl 2404268 0x12b8958be7e 0x14b8878be7e))))) (N 2405113 (N 2404328 (N 2404273 (nl 2404272 0x12b8958be7e 0x11b8938be7e) (N 2404299 (L 0x2c2e8a48d7ff) (nl 2404301 0x112c4550fe7f 0x291c4554777f))) (N 2404330 (nl 2404329 0x12b8958be7e 0x1191c4554777f) (N 2404331 (L 0x11b8938be7e) (nl 2405111 0x742ac474b77f 0x16388d8be7e)))) (N 2405951 (N 2405172 (nl 2405171 0x14b88d8be7e 0x14b88d8be7e) (N 2405834 (L 0x146258789f7f) (nl 2405950 0x14e84d4be7e 0x14e84d4be7e))) (N 2405954 (N 2405952 (L 0xf16388d8be7e) (nl 2405953 0x16684d4be7e 0xf14b88d8be7e)) (N 2405955 (L 0x14e84d4be7e) (nl 2405983 0x146614d0df7f 0x14d84d8be7e)))))) (N 2452208 (N 2428720 (N 2427936 (N 2406012 (nl 2406011 0x146454789f7f 0x24b84d8be7e) (N 2406013 (L 0x11ac4b4be7e) (nl 2427820 0x2c1a5594b77f 0x1538c91be7e))) (N 2428659 (nl 2427937 0x11aad153e7e 0x2c1a9691b77f) (N 2428661 (L 0x1638c51be7e) (nl 2428719 0x14b8c51be7e 0x11acd153e7e)))) (N 2430372 (N 2430339 (nl 2429560 0x2c1ac651777f 0x11ac8b4be7e) (N 2430343 (L 0x1c68471be7e) (nl 2430344 0x15684d53e7e 0x2c1b1591b77f))) (N 2430401 (nl 2430400 0x11cc4b4be7e 0x21ac4b4be7e) (N 2451364 (L 0x11ac4b4be7e) (nl 2452118 0x18e8989be7e 0x18e8989be7e))))) (N 2453049 (N 2452326 (N 2452296 (nl 2452209 0xf1538c91be7e 0x11e898d3e7e) (N 2452297 (L 0x11cad0d3e7e) (nl 2452325 0x11c1a9691b77f 0x191a9a89b77e))) (N 2453046 (nl 2452930 0x2c1a9a89b77f 0x18e8949be7e) (N 2453047 (L 0x18e8949be7e) (nl 2453048 0xf1638c51be7e 0x12e894d3e7e)))) (N 2453107 (N 2453051 (nl 2453050 0xf14b8c51be7e 0x11e894d3e7e) (N 2453079 (L 0x146618699f7f) (nl 2453080 0x11ccd0d3e7e 0x11c1ac651777f))) (N 2453887 (N 2453108 (L 0x21acd0d3e7e) (nl 2453109 0x11a594d3e7e 0x2c1aca49777f)) (N 2453891 (L 0x1c68869be7e) (nl 2453892 0x15688cd3e7e 0x2c1b1989b77f)))))))) (N 2533903 (N 2508672 (N 2500900 (N 2476598 (N 2454732 (N 2453949 (nl 2453948 0x11cc8acbe7e 0x21ac8acbe7e) (N 2454728 (L 0x11ac8acbe7e) (nl 2454731 0x2c68469be7e 0x25684cd3e7e))) (N 2454760 (nl 2454733 0x14d8469be7e 0x2c1d1589b77f) (N 2454761 (L 0x21cc4acbe7e) (nl 2454789 0x11cc4acbe7e 0x21ac4acbe7e)))) (N 2483326 (N 2477437 (nl 2477435 0x11b89993e7e 0x14b88793e7e) (N 2479117 (L 0x12b89593e7e) (nl 2483322 0x18e84d33e7e 0x254b1c11b77f))) (N 2483355 (nl 2483327 0x11a9b193e7e 0x2c1e8a2997ff) (N 2483383 (L 0x111c4531be7f) (nl 2483384 0x1011c4531be7f 0x11acb193e7e))))) (N 2505193 (N 2503419 (N 2501737 (nl 2501712 0x11b89993e7e 0x11b89593e7e) (N 2501739 (L 0x14b88793e7e) (nl 2501795 0x12b89593e7e 0x1c269593e7e))) (N 2504467 (nl 2504438 0x18e84d33e7e 0x111c25917e7f) (N 2505188 (L 0x11aab193e7e) (nl 2505192 0x311aab193e7e 0x11a9b193e7e)))) (N 2506873 (N 2505249 (nl 2505221 0x2c329475377f 0x111c45517e7f) (N 2505250 (L 0x1011c45517e7f) (nl 2506033 0x11acb193e7e 0x11b89993e7e))) (N 2507802 (N 2506874 (L 0xf11b89993e7e) (nl 2507715 0x11e86933e7e 0x11a9b193e7e)) (N 2507831 (L 0x291c2535377f) (nl 2507832 0x11aab193e7e 0x2c323535377f)))))) (N 2531259 (N 2528740 (N 2511196 (N 2509513 (nl 2509484 0x11aaa9a3e7e 0x11ca69a3e7e) (N 2510354 (L 0x311b84d33e7e) (nl 2510355 0x11a9a5a3e7e 0x143298791f7f))) (N 2526099 (nl 2526097 0x2c2a3555377f 0x14b8878be7e) (N 2527779 (L 0x12b8958be7e) (nl 2528736 0x18e84d2be7e 0x491aab193e7e)))) (N 2529577 (N 2528769 (nl 2528741 0x11a9b18be7e 0x14361988df7f) (N 2528797 (L 0x291c4594b77f) (nl 2528798 0x1191c4594b77f 0x11acb18be7e))) (N 2529608 (nl 2529579 0x311aaa3a3e7e 0x12a9b18be7e) (N 2529637 (L 0x112c4550fe7f) (nl 2530420 0x12acb18be7e 0x12b8998be7e))))) (N 2532163 (N 2532104 (N 2531261 (nl 2531260 0x18e84d2be7e 0xf12b8998be7e) (N 2532100 (L 0x12e8692be7e) (nl 2532102 0x9d1a9c11be7f 0x12a9b18be7e))) (N 2532133 (nl 2532105 0x11a9b18be7e 0x5c6618699eff) (N 2532161 (L 0x291c4534b77f) (nl 2532162 0x1191c4534b77f 0x11acb18be7e)))) (N 2533061 (N 2532220 (nl 2532191 0x1432cc30df7f 0x592c24733e7f) (N 2532221 (L 0x11a9b18be7e) (nl 2533003 0x2c2a3d1497ff 0x11aca9a3e7e))) (N 2533844 (N 2533062 (L 0x11aaa9a3e7e) (nl 2533843 0x146238b89f7f 0x21ac69a3e7e)) (N 2533873 (L 0x11a5712be7e) (nl 2533874 0x11ca69a3e7e 0x146434b89f7f))))))) (N 2629658 (N 2580882 (N 2558291 (N 2556551 (N 2553968 (nl 2553129 0x2c2a3594b77f 0x1538c91be7e) (N 2555648 (L 0x1638c51be7e) (nl 2556493 0x18e8591be7e 0x1538c31be7e))) (N 2556610 (nl 2556609 0x1534d11be7e 0x14b2d11be7e) (N 2557450 (L 0x2c323633377f) (nl 2558262 0x11a9b11be7e 0x11c9711be7e)))) (N 2578357 (N 2577518 (nl 2577517 0x11a9711be7e 0xf1538c91be7e) (N 2578355 (L 0x1568a89be7e) (nl 2578356 0x14e1b09be7e 0xf1638c51be7e))) (N 2580037 (nl 2579196 0x1668a49be7e 0x18e8989be7e) (N 2580878 (L 0x28e8589be7e) (nl 2580881 0x14e1b09be7e 0xf1538c31be7e))))) (N 2582650 (N 2580969 (N 2580911 (nl 2580883 0x1568a29be7e 0x2c1e8a2997ff) (N 2580939 (L 0x1554d09be7e) (nl 2580940 0x2534d09be7e 0x11acb09be7e))) (N 2580999 (nl 2580970 0x14d2d09be7e 0x11c323633377f) (N 2581810 (L 0x2c323a2b377f) (nl 2581839 0x11c9b09be7e 0x11a9b09be7e)))) (N 2605387 (N 2602744 (nl 2582651 0x21c9709be7e 0x11c9709be7e) (N 2605271 (L 0x311aab193e7e) (nl 2605358 0x11a9b193e7e 0x291c2633377f))) (N 2607040 (N 2605388 (L 0x11aaa3a3e7e) (nl 2606228 0x2c323633377f 0x11aaa9a3e7e)) (N 2607069 (L 0x11ca69a3e7e) (nl 2629656 0x311b84d33e7e 0xcd1a9c11bb7f)))))) (N 2702828 (N 2654049 (N 2629718 (N 2629661 (nl 2629660 0x12a9b18be7e 0x11a9b18be7e) (N 2629689 (L 0x2c368a28d7ff) (nl 2629717 0x291c4632b77f 0x1191c4632b77f))) (N 2630559 (nl 2629719 0x11aca3a3e7e 0x2c925d10d7ff) (N 2631399 (L 0x11aca9a3e7e) (nl 2631400 0x21ac69a3e7e 0x11a55963e7e)))) (N 2678439 (N 2678434 (nl 2654107 0x11b8c333e7e 0x11acd153e7e) (N 2678437 (L 0x14e1b09be7e) (nl 2678438 0xf11b8c333e7e 0x11e8a2b3e7e))) (N 2678495 (nl 2678467 0x2c368a28d7ff 0x11ccd0d3e7e) (N 2678496 (L 0x21acd0d3e7e) (nl 2702827 0x11a5b0b3e7e 0x318a395a3e7e))))) (N 2704597 (N 2702943 (N 2702884 (nl 2702856 0xbc368928dbff 0xd12c8472bb7f) (N 2702885 (L 0x1c12c8472bb7f) (nl 2702914 0x11aca3a3e7e 0x592c4472be7f))) (N 2703784 (nl 2702944 0x11aaa3a3e7e 0x2c323d1457ff) (N 2703785 (L 0x11aaa9a3e7e) (nl 2704596 0x143239985f7f 0x11ca69a3e7e)))) (N 2728985 (N 2705466 (nl 2704626 0x143435985f7f 0x2c323594777f) (N 2705467 (L 0x11a9a5a3e7e) (nl 2728173 0x2c33887857ff 0x314b8871be7e))) (N 2753373 (N 2729014 (L 0x314d8471be7e) (nl 2729855 0x314b8471be7e 0x311a9b11be7e)) (N 2753374 (L 0x324d8469be7e) (nl 2754215 0x314d8469be7e 0x311c9b09be7e)))))))))

set_option maxRecDepth 200000 in
private def wTree1 : WTree := N 3945881 (N 3749058 (N 3188142 (N 3111464 (N 3064456 (N 3043548 (N 3041779 (N 3041659 (N 3040822 (N 3037451 (L 0x14b88d93e7e) (nl 3038263 0x15388b93e7e 0x15388793e7e)) (N 3040996 (L 0x11aab193e7e) (nl 3041025 0x111c1591be7f 0x11aab193e7e))) (N 3041746 (N 3041661 (L 0x19c239593e7e) (nl 3041717 0x12aab193e7e 0x14a6b193e7e)) (N 3041750 (L 0x194b88793e7e) (nl 3041751 0x11a9b193e7e 0x44323535377f)))) (N 3042591 (N 3041837 (N 3041807 (L 0x111c45517e7f) (nl 3041808 0x1011c45517e7f 0x11acb193e7e)) (N 3041866 (L 0x411c2535377f) (nl 3041867 0x11aab193e7e 0x44323535377f))) (N 3043431 (N 3042707 (L 0x11b89993e7e) (nl 3042708 0x11aab193e7e 0x146238d85eff)) (N 3043519 (nl 3043432 0xf11b89993e7e 0x1568691be7e) (nl 3043520 0x11ca7193e7e 0x146434d85eff))))) (N 3062771 (N 3062021 (N 3061093 (N 3043549 (L 0x11a9711be7e) (nl 3060886 0x442a3594b77f 0x1c239993e7e)) (N 3061724 (L 0x11b89993e7e) (nl 3061847 0x1c239993e7e 0x11b89993e7e))) (N 3062659 (N 3062050 (L 0x111c1591be7f) (nl 3062564 0x11b89993e7e 0x1c239593e7e)) (N 3062686 (nl 3062684 0x11b89593e7e 0x14b88793e7e) (nl 3062742 0x12b89593e7e 0x1c269593e7e)))) (N 3062862 (N 3062804 (N 3062775 (L 0x14b88793e7e) (nl 3062776 0x11b89593e7e 0x442a3555377f)) (N 3062832 (L 0x111c4531be7f) (nl 3062833 0x1011c4531be7f 0x11b89593e7e))) (N 3063616 (N 3062891 (L 0x411c1555377f) (nl 3062892 0x11b89593e7e 0x442a3555377f)) (N 3063733 (nl 3063732 0x15388d93e7e 0x15388d93e7e) (nl 3064366 0x146238b89eff 0x14e84d53e7e)))))) (N 3109780 (N 3087077 (N 3085272 (N 3064545 (N 3064457 (L 0xf15388d93e7e) (nl 3064544 0x15684d53e7e 0x15584d93e7e)) (N 3064573 (L 0x146434b89eff) (nl 3064574 0x11a94d53e7e 0x44323594777f))) (N 3085598 (N 3085395 (L 0x1c239993e7e) (nl 3085569 0x11b89993e7e 0x111c25917e7f)) (N 3087072 (nl 3087070 0x11b89993e7e 0x15388793e7e) (nl 3087073 0x13389593e7e 0x14b88793e7e)))) (N 3088752 (N 3087134 (N 3087078 (L 0x11b89593e7e) (nl 3087106 0xbc323633377f 0x111c45517e7f)) (N 3087135 (L 0x1011c45517e7f) (nl 3087918 0x11b89593e7e 0x15388d93e7e))) (N 3109606 (N 3088758 (L 0x15684d53e7e) (nl 3088759 0xf15388d93e7e 0x15684d53e7e)) (N 3109660 (nl 3109632 0x1c26998be7e 0x1c25998be7e) (nl 3109755 0x1c23998be7e 0x11b8998be7e))))) (N 3110620 (N 3109900 (N 3109867 (N 3109782 (L 0x14b88d8be7e) (nl 3109838 0x12b8998be7e 0x1c26998be7e)) (N 3109871 (L 0x14b88d8be7e) (nl 3109872 0x11b8998be7e 0x442a3594b77f))) (N 3109958 (N 3109928 (L 0x411c4594b77f) (nl 3109929 0x1311c4594b77f 0x11b8998be7e)) (N 3109988 (nl 3109987 0x411c1594b77f 0x11b8998be7e) (nl 3110618 0x442a3594b77f 0x15388b8be7e)))) (N 3110683 (N 3110626 (N 3110621 (L 0x1338998be7e) (nl 3110625 0x14b88b8be7e 0x11b8998be7e)) (N 3110654 (L 0xbc2a3594b77f) (nl 3110682 0x411c4594b77f 0x1311c4594b77f))) (N 3111433 (N 3111430 (L 0x11b8998be7e) (nl 3111432 0x15388787e7e 0x1338938be7e)) (N 3111438 (nl 3111437 0x14b8878be7e 0x11b8938be7e) (nl 3111462 0x8c2ac474b77f 0x14b8878be7e))))))) (N 3158648 (N 3113149 (N 3112305 (N 3111521 (N 3111493 (N 3111466 (L 0x12b8958be7e) (nl 3111467 0x11b8938be7e 0x442e8a48d7ff)) (N 3111495 (L 0x112c4550fe7f) (nl 3111520 0x411c4554777f 0x1c26938be7e))) (N 3111524 (N 3111522 (L 0x1012c4550fe7f) (nl 3111523 0x12b8958be7e 0x1311c4554777f)) (N 3111525 (L 0x11b8938be7e) (nl 3112278 0x8c2ac474b77f 0x14b88d8be7e)))) (N 3113118 (N 3112365 (N 3112307 (L 0x16388d8be7e) (nl 3112361 0x14b88d8be7e 0x1c2c8d8be7e)) (N 3112366 (L 0x14b88d8be7e) (nl 3113112 0x146268785eff 0x15684b4be7e))) (N 3113145 (N 3113119 (L 0xf14b88d8be7e) (nl 3113144 0x14e84d4be7e 0x14e84d4be7e)) (N 3113147 (nl 3113146 0xf16388d8be7e 0x16684d4be7e) (nl 3113148 0xf14b88d8be7e 0x14e84d4be7e))))) (N 3135853 (N 3113206 (N 3113178 (N 3113173 (L 0xbc2a3594b77f) (nl 3113177 0x1c4c4d8be7e 0x14d84d8be7e)) (N 3113202 (L 0x146464785eff) (nl 3113205 0x2c2c4d8be7e 0x24b84d8be7e))) (N 3134376 (N 3113207 (L 0x11ac4b4be7e) (nl 3134260 0x441a5594b77f 0x1538c91be7e)) (N 3135014 (nl 3134377 0x11aad153e7e 0x441a9691b77f) (nl 3135826 0x1538c91be7e 0x14b8c51be7e)))) (N 3137533 (N 3135913 (N 3135855 (L 0x1638c51be7e) (nl 3135909 0x14b8c51be7e 0x1c2cc51be7e)) (N 3135914 (L 0x11acd153e7e) (nl 3136754 0x441ac651777f 0x11ac8b4be7e))) (N 3137566 (N 3137537 (L 0x1c68471be7e) (nl 3137538 0x15684d53e7e 0x441b1591b77f)) (N 3137595 (nl 3137594 0x11cc4b4be7e 0x21ac4b4be7e) (nl 3158558 0x11ac4b4be7e 0x18e8989be7e)))))) (N 3161085 (N 3160241 (N 3159396 (N 3158737 (N 3158649 (L 0xf1538c91be7e) (nl 3158736 0x11e898d3e7e 0x11cad0d3e7e)) (N 3158765 (L 0x1341a9691b77f) (nl 3158766 0x311a9a89b77e 0x441a9a89b77f))) (N 3160208 (N 3159402 (L 0x1968989be7e) (nl 3159403 0xf1538c91be7e 0x11e898d3e7e)) (N 3160215 (nl 3160214 0x1968929be7e 0xf14b8c51be7e) (nl 3160240 0x11e894d3e7e 0x18e8949be7e)))) (N 3160273 (N 3160244 (N 3160242 (L 0xf1638c51be7e) (nl 3160243 0x12e894d3e7e 0xf14b8c51be7e)) (N 3160245 (L 0x11e894d3e7e) (nl 3160269 0xbc323a2b377f 0x1c4cc49be7e))) (N 3160301 (N 3160274 (L 0x11ccd0d3e7e) (nl 3160298 0x1341ac651777f 0x2c2cc49be7e)) (N 3160303 (nl 3160302 0x21acd0d3e7e 0x11a692d3e7e) (nl 3161081 0x441aca49777f 0x1c68869be7e))))) (N 3183792 (N 3161925 (N 3161142 (N 3161086 (L 0x15688cd3e7e) (nl 3161114 0x441b1989b77f 0x11cc8acbe7e)) (N 3161143 (L 0x21ac8acbe7e) (nl 3161922 0x11ac8acbe7e 0x2c68469be7e))) (N 3161954 (N 3161926 (L 0x25684cd3e7e) (nl 3161927 0x14d8469be7e 0x441d1589b77f)) (N 3161983 (nl 3161955 0x21cc4acbe7e 0x11cc4acbe7e) (nl 3183038 0x21ac4acbe7e 0x11b89993e7e)))) (N 3187330 (N 3184631 (N 3184604 (L 0x11b89993e7e) (nl 3184629 0x11b89593e7e 0x14b88793e7e)) (N 3184687 (L 0x12b89593e7e) (nl 3186311 0x1c269593e7e 0x18e84d33e7e))) (N 3188084 (N 3187359 (L 0x111c1591be7f) (nl 3188080 0x11aab193e7e 0x194b88793e7e)) (N 3188113 (nl 3188085 0x11a9b193e7e 0x44323535377f) (nl 3188141 0x411c4535377f 0x1311c4535377f)))))))) (N 3285698 (N 3236862 (N 3212589 (N 3193247 (N 3190723 (N 3189766 (N 3188925 (L 0x11acb193e7e) (nl 3189765 0x11b89993e7e 0xf11b89993e7e)) (N 3190607 (L 0x11e86933e7e) (nl 3190694 0x11a9b193e7e 0x411c1555377f))) (N 3192376 (N 3190724 (L 0x11aab193e7e) (nl 3191564 0x442a3555377f 0x11aaa9a3e7e)) (N 3192405 (L 0x11ca69a3e7e) (nl 3193246 0x311a94d5377e 0x11a9a5a3e7e)))) (N 3212386 (N 3209017 (N 3194088 (L 0x143298791eff) (nl 3209015 0x442a3555377f 0x15388793e7e)) (N 3210697 (L 0x13389593e7e) (nl 3212382 0x19684d33e7e 0x198a395a3e7e))) (N 3212443 (N 3212387 (L 0x11aab193e7e) (nl 3212415 0xbc2a3653377f 0x111c45517e7f)) (N 3212473 (nl 3212444 0x1011c45517e7f 0x11acb193e7e) (nl 3212560 0x11a9b193e7e 0x411c2633377f))))) (N 3235992 (N 3233377 (N 3214242 (N 3212590 (L 0x11aab193e7e) (nl 3213430 0x44323633377f 0x11aaa9a3e7e)) (N 3214271 (L 0x11ca69a3e7e) (nl 3233375 0x191a94d63e7e 0x15388787e7e))) (N 3235934 (N 3235057 (L 0x1338938be7e) (nl 3235930 0x19684b2be7e 0x198a399a3e7e)) (N 3235963 (nl 3235935 0x11aab187e7e 0x142e2988deff) (nl 3235991 0x291c44b2be7f 0x1191c44b2be7f)))) (N 3236773 (N 3236137 (N 3236021 (L 0x11acb18be7e) (nl 3236108 0x11a9b18be7e 0x411c1594b77f)) (N 3236138 (L 0x11a9b18be7e) (nl 3236771 0x442a3594b77f 0x198a395a3e7e))) (N 3236830 (N 3236802 (L 0x12aab18be7e) (nl 3236829 0x112c4550fe7f 0x14a6b18be7e)) (N 3236858 (nl 3236831 0x1012c4550fe7f 0x12acb18be7e) (nl 3236860 0x311aaa3c377e 0x12a9b18be7e)))))) (N 3260526 (N 3237820 (N 3236949 (N 3236919 (N 3236863 (L 0x11a9b18be7e) (nl 3236891 0x442c3d0c97ff 0x411c4534b77f)) (N 3236920 (L 0x1311c4534b77f) (nl 3236921 0x11acb18be7e 0x14625c50deff))) (N 3237670 (N 3236978 (L 0x591c24b33d7f) (nl 3236979 0x11a9b18be7e 0x442a3d1497ff)) (N 3237761 (nl 3237703 0x1c26998be7e 0x11b8998be7e) (nl 3237819 0x11aca9a3e7e 0x11aaa9a3e7e)))) (N 3238573 (N 3238543 (N 3238511 (L 0x146238d85eff) (nl 3238540 0x2c26598be7e 0x18e84d2be7e)) (N 3238544 (L 0xf11b8998be7e) (nl 3238545 0x11e8692be7e 0x442a3594b77f))) (N 3238631 (N 3238601 (L 0x11cc69a3e7e) (nl 3238602 0x21ac69a3e7e 0x11a5712be7e)) (N 3238661 (nl 3238632 0x11ca69a3e7e 0x146434d85eff) (nl 3260323 0x442a3594b77f 0x1538c91be7e))))) (N 3284886 (N 3261368 (N 3261251 (N 3261162 (L 0x14b2d11be7e) (nl 3261218 0x1638c51be7e 0x18acd11be7e)) (N 3261309 (L 0x14b8c51be7e) (nl 3261367 0x1534d11be7e 0x14b2d11be7e))) (N 3263020 (N 3262208 (L 0x44323633377f) (nl 3262933 0x11a9b11be7e 0x1568691be7e)) (N 3284711 (nl 3263049 0x11c9711be7e 0x11a9711be7e) (nl 3284712 0xf1538c91be7e 0x1568a89be7e)))) (N 3285607 (N 3285550 (N 3284915 (L 0x14d2d09be7e) (nl 3285549 0x11a9b09be7e 0x14e2b09be7e)) (N 3285551 (L 0xf1638c51be7e) (nl 3285578 0x1668a49be7e 0x18ccd09be7e))) (N 3285640 (N 3285636 (L 0x28acd09be7e) (nl 3285639 0x14e1b09be7e 0xf14b8c51be7e)) (N 3285669 (nl 3285641 0x14e8a49be7e 0x44323a2b377f) (nl 3285697 0x1554d09be7e 0x2534d09be7e))))))) (N 3338711 (N 3334418 (N 3310116 (N 3286597 (N 3285757 (N 3285727 (L 0x11acb09be7e) (nl 3285728 0x14d2d09be7e 0x134323633377f)) (N 3286481 (L 0x44323a2b377f) (nl 3286568 0x1568a89be7e 0x11c9b09be7e))) (N 3287408 (N 3287321 (L 0x11a9b09be7e) (nl 3287322 0x2568689be7e 0x11d8589be7e)) (N 3309938 (nl 3287409 0x21c9709be7e 0x11c9709be7e) (nl 3310029 0x19c239593e7e 0x11a9b193e7e)))) (N 3312639 (N 3310986 (N 3310145 (L 0x411c2633377f) (nl 3310146 0x11a9a5a3e7e 0x44323633377f)) (N 3311798 (L 0x11aaa9a3e7e) (nl 3311827 0x11ca69a3e7e 0x191b84d33e7e))) (N 3315192 (N 3312668 (L 0x418c2473377f) (nl 3315191 0x11aaa3a3e7e 0x11a9a5a3e7e)) (N 3334414 (nl 3316033 0x143298791eff 0x442a3653377f) (nl 3334416 0x194b8878be7e 0x12a9b18be7e))))) (N 3336157 (N 3335259 (N 3334475 (N 3334419 (L 0x11a9b18be7e) (nl 3334447 0x44343d0c57ff 0x591c24b33d7f)) (N 3334476 (L 0x1491c24b33d7f) (nl 3334477 0x11aca5a3e7e 0xbc2ac474b77f))) (N 3336099 (N 3335317 (L 0x11b8998be7e) (nl 3336096 0x11aca9a3e7e 0x14e14d63e7e)) (N 3336101 (nl 3336100 0xf11b8998be7e 0x11e8594be7e) (nl 3336129 0x44323594777f 0x11cc69a3e7e)))) (N 3336999 (N 3336942 (N 3336158 (L 0x21ac69a3e7e) (nl 3336941 0x11a55963e7e 0x11a9b18be7e)) (N 3336970 (L 0x4436886c57ff) (nl 3336998 0x411c4554777f 0x1311c4554777f))) (N 3337058 (N 3337028 (L 0x11aca3a3e7e) (nl 3337057 0x592c24733d7f 0x11aaa3a3e7e)) (N 3337899 (nl 3337898 0x44323d1457ff 0x11aaa9a3e7e) (nl 3338710 0x146238b89eff 0x11ca69a3e7e)))))) (N 3411065 (N 3384878 (N 3361446 (N 3339581 (N 3338740 (L 0x146434b89eff) (nl 3339580 0x146234b8aeff 0x11a9a5a3e7e)) (N 3360489 (L 0x4433887857ff) (nl 3361330 0x11e85953e7e 0x11b8c333e7e))) (N 3363099 (N 3361447 (L 0x11aad153e7e) (nl 3362287 0x442a3555377f 0x191a9b11be7e)) (N 3363969 (nl 3363128 0x191c9711be7e 0x191a9711be7e) (nl 3384877 0x191a9b11be7e 0x21e858d3e7e)))) (N 3386647 (N 3385806 (N 3385718 (L 0x11d84cb3e7e) (nl 3385719 0xf11b8c333e7e 0x11e8a2b3e7e)) (N 3385807 (L 0x11cad0d3e7e) (nl 3385836 0x1342a3555377f 0x442a394d377f))) (N 3387488 (N 3386676 (L 0x191c9b09be7e) (nl 3387487 0x191a9b09be7e 0x1a1c9709be7e)) (N 3410195 (nl 3388329 0x191c9709be7e 0x191c9b09be7e) (nl 3410225 0x592c4472bd7f 0x44338c30d7ff))))) (N 3748186 (N 3743865 (N 3412748 (N 3411877 (L 0x11aaa9a3e7e) (nl 3412747 0x11ca69a3e7e 0x11a9a5a3e7e)) (N 3437136 (L 0x4433887857ff) (nl 3461496 0x491a69963d7e 0x491c698e3d7e))) (N 3748074 (N 3744703 (L 0x14b88d93d7e) (nl 3745543 0x15388b93d7e 0x16388793d7e)) (N 3748101 (nl 3748099 0x11acb193d7e 0x19c239993d7e) (nl 3748157 0x12aab193d7e 0x14a6b193d7e)))) (N 3748277 (N 3748219 (N 3748190 (L 0x194b88b93d7e) (nl 3748191 0x11a9b193d7e 0x5c323535377f)) (N 3748247 (L 0x111c1591bd7f) (nl 3748248 0x1011c1591bd7f 0x11acb193d7e))) (N 3749027 (N 3748306 (L 0x111c1591bd7f) (nl 3748307 0x11aab193d7e 0x5c1a6535377f)) (N 3749031 (nl 3749029 0x194b88793d7e 0x12a9b193d7e) (nl 3749032 0x11a9b193d7e 0x5c2a3594b77f))))))))) (N 3844785 (N 3794413 (N 3770895 (N 3769004 (N 3750711 (N 3749870 (N 3749088 (N 3749060 (L 0x112c4550fd7f) (nl 3749087 0x111c45517d7f 0x12acb18bd7e)) (N 3749089 (L 0x1011c45517d7f) (nl 3749090 0x11acb193d7e 0x5c2a3594b77f))) (N 3749931 (N 3749872 (L 0x12b8998bd7e) (nl 3749930 0x11b89993d7e 0x11acb193d7e)) (N 3750709 (L 0x141ac8d85dff) (nl 3750710 0x18e8591bd7e 0xf12b8998bd7e)))) (N 3750770 (N 3750714 (N 3750712 (L 0x14e8691bd7e) (nl 3750713 0xf11b89993d7e 0x1568691bd7e)) (N 3750742 (L 0x5c2a3594b77f) (nl 3750743 0x11cc7193d7e 0x141cc4d85dff))) (N 3768138 (N 3750771 (L 0x21ac7193d7e) (nl 3750772 0x11ac711bd7e 0x5c2a3594b77f)) (N 3768372 (nl 3768370 0x1c259593d7e 0x14b88d93d7e) (nl 3768976 0x12b89593d7e 0x1c259393d7e))))) (N 3769332 (N 3769215 (N 3769126 (N 3769099 (L 0x1c239993d7e) (nl 3769124 0x11b89993d7e 0x14b88b93d7e)) (N 3769182 (L 0x12b89393d7e) (nl 3769211 0x1c269393d7e 0x14b88b93d7e))) (N 3769272 (N 3769216 (L 0x11b89993d7e) (nl 3769244 0x5c2a3555377f 0x111c1591bd7f)) (N 3769302 (nl 3769273 0x1011c1591bd7f 0x11b89993d7e) (nl 3769331 0x111c1591bd7f 0x11b89993d7e)))) (N 3770057 (N 3770052 (N 3769936 (L 0x5c1a5555377f) (nl 3769938 0x14b88793d7e 0x12b89593d7e)) (N 3770054 (L 0x14b88793d7e) (nl 3770056 0x12b89593d7e 0x11b89593d7e))) (N 3770112 (N 3770083 (L 0x5c323594777f) (nl 3770085 0x292c4550fd7f 0x111c4531bd7f)) (N 3770114 (nl 3770113 0x12b89593d7e 0x1011c4531bd7f) (nl 3770115 0x11b89593d7e 0x5c323594777f)))))) (N 3792792 (N 3771795 (N 3771735 (N 3770956 (N 3770897 (L 0x14b88d93d7e) (nl 3770955 0x15388d93d7e 0x15388d93d7e)) (N 3771618 (L 0x146258789dff) (nl 3771734 0x14e84d53d7e 0x14e84d53d7e))) (N 3771738 (N 3771736 (L 0xf14b88d93d7e) (nl 3771737 0x14e84d53d7e 0xf15388d93d7e)) (N 3771767 (nl 3771739 0x15684d53d7e 0x5c323594777f) (nl 3771768 0x15584d93d7e 0x146454789dff)))) (N 3792647 (N 3792498 (N 3771796 (L 0x25384d93d7e) (nl 3771797 0x11a94d53d7e 0x5c323594777f)) (N 3792524 (L 0x1c269593d7e) (nl 3792552 0x1c259593d7e 0x1c239993d7e))) (N 3792730 (N 3792672 (L 0x11b89993d7e) (nl 3792674 0x14b88d93d7e 0x12b89593d7e)) (N 3792763 (nl 3792759 0x1c269593d7e 0x14b88d93d7e) (nl 3792764 0x11b89993d7e 0x5c2a3594b77f))))) (N 3793575 (N 3793510 (N 3792850 (N 3792820 (L 0x411c1591bd7f) (nl 3792821 0x1311c1591bd7f 0x11b89993d7e)) (N 3792879 (L 0x111c25917d7f) (nl 3792880 0x11b89993d7e 0x5c1a5594b77f))) (N 3793517 (N 3793512 (L 0x15388b93d7e) (nl 3793513 0x13389393d7e 0x14b88b93d7e)) (N 3793546 (nl 3793518 0x11b89993d7e 0xa42ac474b77f) (nl 3793574 0x111c25917d7f 0x1011c25917d7f)))) (N 3794354 (N 3794325 (N 3794322 (L 0x11b89993d7e) (nl 3794324 0x15388793d7e 0x13389593d7e)) (N 3794329 (L 0x14b88793d7e) (nl 3794330 0x11b89593d7e 0xd42a3594b77f))) (N 3794359 (N 3794356 (L 0x14b88793d7e) (nl 3794358 0x12b89593d7e 0x11b89593d7e)) (N 3794387 (nl 3794385 0x5c1a5594b77f 0x411c45517d7f) (nl 3794412 0x111c45517d7f 0x1c269593d7e))))))) (N 3817960 (N 3796098 (N 3796010 (N 3795197 (N 3794416 (N 3794414 (L 0x1311c45517d7f) (nl 3794415 0x12b89593d7e 0x1011c45517d7f)) (N 3794417 (L 0x11b89593d7e) (nl 3795170 0x5c1a5594b77f 0x15388d93d7e))) (N 3795257 (N 3795199 (L 0x14b88d93d7e) (nl 3795253 0x15388d93d7e 0x1c2a8d93d7e)) (N 3795258 (L 0x15388d93d7e) (nl 3796004 0x146268785dff 0x15684d53d7e)))) (N 3796040 (N 3796037 (N 3796011 (L 0xf15388d93d7e) (nl 3796036 0x15684d53d7e 0x14e84d53d7e)) (N 3796038 (L 0xf14b88d93d7e) (nl 3796039 0x14e84d53d7e 0xf15388d93d7e))) (N 3796069 (N 3796041 (L 0x15684d53d7e) (nl 3796065 0x5c1a5594b77f 0x1c4a4d93d7e)) (N 3796094 (nl 3796070 0x15584d93d7e 0x146464785dff) (nl 3796097 0x2c2a4d93d7e 0x25384d93d7e))))) (N 3817210 (N 3817150 (N 3817032 (N 3796099 (L 0x11aa4b53d7e) (nl 3816912 0x5c1a5594b77f 0x1c25998bd7e)) (N 3817034 (L 0x14b88d8bd7e) (nl 3817148 0x12b8998bd7e 0x14b88d8bd7e))) (N 3817179 (N 3817152 (L 0x12b8998bd7e) (nl 3817153 0x11b8998bd7e 0x5c1a9691b77f)) (N 3817208 (nl 3817181 0x412c2590fd7f 0x591c1711b77f) (nl 3817209 0x12b8998bd7e 0x1491c1711b77f)))) (N 3817878 (N 3817872 (N 3817211 (L 0x11b8998bd7e) (nl 3817870 0x5c1a9691b77f 0x15388b8bd7e)) (N 3817873 (L 0x1338998bd7e) (nl 3817877 0x14b88b8bd7e 0x11b8998bd7e))) (N 3817906 (N 3817902 (L 0xd4323633377f) (nl 3817904 0x14b88b8bd7e 0x12b8998bd7e)) (N 3817933 (nl 3817907 0x11b8998bd7e 0x5c1ac651777f) (nl 3817935 0x112c2590fd7f 0x591c4711b77f)))))) (N 3820400 (N 3818801 (N 3818710 (N 3817963 (N 3817961 (L 0x1c26998bd7e) (nl 3817962 0x1012c2590fd7f 0x12b8998bd7e)) (N 3817964 (L 0x1491c4711b77f) (nl 3817965 0x11b8998bd7e 0x5c1ac651777f))) (N 3818718 (N 3818714 (L 0x1638878bd7e) (nl 3818716 0x14b8878bd7e 0x12b8958bd7e)) (N 3818745 (nl 3818719 0x11b8938bd7e 0x5c1b1591b77f) (nl 3818774 0x12b8958bd7e 0x112c4550fd7f)))) (N 3819642 (N 3819557 (N 3818802 (L 0x1c26938bd7e) (nl 3818803 0x1012c4550fd7f 0x12b8958bd7e)) (N 3819559 (L 0x16388d8bd7e) (nl 3819586 0x14b88d8bd7e 0x16388d8bd7e))) (N 3820396 (N 3819644 (L 0x1c2c8d8bd7e) (nl 3820392 0x16388d8bd7e 0x16684d4bd7e)) (N 3820398 (nl 3820397 0x14e84d4bd7e 0xf16388d8bd7e) (nl 3820399 0x16684d4bd7e 0xf14b88d8bd7e))))) (N 3841600 (N 3820456 (N 3820426 (N 3820401 (L 0x14e84d4bd7e) (nl 3820425 0x5c1b1591b77f 0x14e84d4bd7e)) (N 3820427 (L 0xf16388d8bd7e) (nl 3820454 0x16684d4bd7e 0x1c4c4d8bd7e))) (N 3820485 (N 3820483 (L 0x16584d8bd7e) (nl 3820484 0x2c2c4d8bd7e 0x26384d8bd7e)) (N 3841541 (nl 3841539 0x12ac474bd7e 0x14b8c91bd7e) (nl 3841599 0x1538c91bd7e 0x11acd153d7e)))) (N 3842354 (N 3842295 (N 3842266 (L 0x5c1a9691b77f) (nl 3842293 0x1538c91bd7e 0x14b8c91bd7e)) (N 3842349 (L 0x1538c91bd7e) (nl 3842353 0x1c2ac91bd7e 0x11acd153d7e))) (N 3843134 (N 3843105 (L 0x5c1ac651777f) (nl 3843107 0x1638c51bd7e 0x14b8c51bd7e)) (N 3843192 (nl 3843190 0x1638c51bd7e 0x1c2cc51bd7e) (nl 3844033 0x12acd14bd7e 0x12ac874bd7e)))))))) (N 3897947 (N 3867581 (N 3866681 (N 3865928 (N 3844872 (N 3844814 (N 3844789 (L 0x1c68471bd7e) (nl 3844790 0x15684d53d7e 0x5c1b1591b77f)) (N 3844816 (L 0x1c68471bd7e) (nl 3844845 0x16684d4bd7e 0x12cc474bd7e))) (N 3865810 (N 3844873 (L 0x342c4d4bd7e) (nl 3844874 0x22ac474bd7e 0x12ac474bd7e)) (N 3865926 (L 0x18e8989bd7e) (nl 3865927 0x18e8989bd7e 0xf14b8c91bd7e)))) (N 3865987 (N 3865931 (N 3865929 (L 0x12e898cbd7e) (nl 3865930 0xf1538c91bd7e 0x11e898d3d7e)) (N 3865959 (L 0x5c1a9a89b77f) (nl 3865960 0x11ccd0d3d7e 0x14c1a9691b77f))) (N 3866648 (N 3865988 (L 0x21acd0d3d7e) (nl 3865989 0x11a598cbd7e 0x5c1a9a89b77f)) (N 3866655 (nl 3866654 0x1968989bd7e 0xf1538c91bd7e) (nl 3866680 0x11e898d3d7e 0x18e8989bd7e))))) (N 3867492 (N 3866713 (N 3866684 (N 3866682 (L 0xf14b8c91bd7e) (nl 3866683 0x12e898cbd7e 0xf1538c91bd7e)) (N 3866685 (L 0x11e898d3d7e) (nl 3866709 0x5c1aca49777f 0x1c4ac89bd7e))) (N 3866741 (N 3866714 (L 0x11ccd0d3d7e) (nl 3866738 0x14c1ac651777f 0x2c2ac89bd7e)) (N 3866743 (nl 3866742 0x21acd0d3d7e 0x11a698c7d7e) (nl 3867488 0x5c1aca49777f 0x1a68949bd7e)))) (N 3867521 (N 3867495 (N 3867493 (L 0x18e8949bd7e) (nl 3867494 0xf1638c51bd7e 0x12e894d3d7e)) (N 3867496 (L 0xf14b8c51bd7e) (nl 3867497 0x11e894d3d7e 0x5c1b1989b77f))) (N 3867550 (N 3867522 (L 0x18e8949bd7e) (nl 3867523 0xf1638c51bd7e 0x12e894d3d7e)) (N 3867579 (nl 3867552 0x1c4cc49bd7e 0x12ccd0cbd7e) (nl 3867580 0x2c2cc49bd7e 0x22acd0cbd7e)))))) (N 3891071 (N 3869179 (N 3868393 (N 3868338 (N 3868333 (L 0x19623b09bd7e) (nl 3868337 0x1c68869bd7e 0x15688cd3d7e)) (N 3868362 (L 0x5c1b1989b77f) (nl 3868364 0x1c68869bd7e 0x16688ccbd7e))) (N 3868422 (N 3868420 (L 0x12cc86cbd7e) (nl 3868421 0x342c8ccbd7e 0x22ac86cbd7e)) (N 3869177 (nl 3869174 0x12ac86cbd7e 0x2c68469bd7e) (nl 3869178 0x25684cd3d7e 0x14d8469bd7e)))) (N 3869234 (N 3869205 (N 3869203 (L 0x5c1d1589b77f) (nl 3869204 0x2c68469bd7e 0x26684ccbd7e)) (N 3869232 (L 0x1658469bd7e) (nl 3869233 0x344c4ccbd7e 0x22cc46cbd7e))) (N 3890315 (N 3869261 (L 0x12cc46cbd7e) (nl 3869262 0x2c2c469bd7e 0x22ac46cbd7e)) (N 3891044 (nl 3890317 0x14b88d93d7e 0x12b89593d7e) (nl 3891069 0x11b89993d7e 0x14b88b93d7e))))) (N 3895392 (N 3894524 (N 3891883 (N 3891127 (L 0x12b89393d7e) (nl 3891881 0x1c269393d7e 0x14b88793d7e)) (N 3893563 (L 0x12b89593d7e) (nl 3894520 0x18e84d33d7e 0x194b88b93d7e))) (N 3894581 (N 3894525 (L 0x11a9b193d7e) (nl 3894553 0x5c323535377f 0x111c1591bd7f)) (N 3895361 (nl 3894582 0x1011c1591bd7f 0x11acb193d7e) (nl 3895363 0x194b88793d7e 0x12a9b193d7e)))) (N 3897884 (N 3897043 (N 3895421 (L 0x591c2595377f) (nl 3896204 0x12a9b193d7e 0x12b89593d7e)) (N 3897044 (L 0x18e84d33d7e) (nl 3897045 0xf12b89593d7e 0x12e86533d7e))) (N 3897889 (N 3897886 (L 0x551aac15377f) (nl 3897888 0x12a9b193d7e 0x11a9b193d7e)) (N 3897945 (nl 3897917 0x5c2a3555377f 0x111c4531bd7f) (nl 3897946 0x1011c4531bd7f 0x11acb193d7e))))))) (N 3921436 (N 3919030 (N 3915457 (N 3898846 (N 3898005 (N 3897975 (L 0x5c2a3555377f) (nl 3898004 0x592c2555377f 0x11aab193d7e)) (N 3898787 (L 0x5c1a5555377f) (nl 3898845 0x11aca9a3d7e 0x11aaa9a3d7e))) (N 3899657 (N 3899627 (L 0x146238b89dff) (nl 3899628 0x21ac69a3d7e 0x11a57133d7e)) (N 3899687 (nl 3899658 0x11ca69a3d7e 0x146434b89dff) (nl 3915455 0x5c1a5555377f 0x15388b93d7e)))) (N 3918827 (N 3917949 (N 3916267 (L 0x13389393d7e) (nl 3916269 0x15388793d7e 0x13389593d7e)) (N 3918822 (L 0x19684d33d7e) (nl 3918826 0x198a399a3d7e 0x11aab193d7e))) (N 3918884 (N 3918855 (L 0xec2aa475377f) (nl 3918883 0x111c25917d7f 0x1011c25917d7f)) (N 3919000 (nl 3918913 0x11acb193d7e 0x11a9b193d7e) (nl 3919029 0x111c25917d7f 0x11aab193d7e))))) (N 3919812 (N 3919723 (N 3919694 (N 3919663 (L 0xec2aa475377f) (nl 3919665 0x198a395a3d7e 0x12aab193d7e)) (N 3919721 (L 0x292c24733d7f) (nl 3919722 0x14a6b193d7e 0x1192c24733d7f))) (N 3919754 (N 3919750 (L 0x12aab193d7e) (nl 3919752 0x311aab193d7e 0x12a9b193d7e)) (N 3919783 (nl 3919755 0x11a9b193d7e 0x5c2a3594b77f) (nl 3919811 0x111c45517d7f 0x1011c45517d7f)))) (N 3920595 (N 3919870 (N 3919813 (L 0x11acb193d7e) (nl 3919841 0x5c2a3594b77f 0x592c2594b77f)) (N 3919871 (L 0x11aab193d7e) (nl 3920562 0x5c1a5594b77f 0x1c269593d7e))) (N 3920712 (N 3920653 (L 0x11b89993d7e) (nl 3920711 0x11aca9a3d7e 0x11aaa9a3d7e)) (N 3921432 (nl 3921403 0x146238d85dff 0x2c265593d7e) (nl 3921435 0x18e84d33d7e 0xf11b89993d7e)))))) (N 3943361 (N 3943211 (N 3921524 (N 3921493 (N 3921437 (L 0x11e86933d7e) (nl 3921465 0x5c2a3594b77f 0x11cc69a3d7e)) (N 3921494 (L 0x21ac69a3d7e) (nl 3921523 0x11a57133d7e 0x11ca69a3d7e))) (N 3942337 (N 3921553 (L 0x146434d85dff) (nl 3940655 0x5c1a5594b77f 0x1638878bd7e)) (N 3943186 (nl 3943182 0x1a684d2bd7e 0x198a599a3d7e) (nl 3943187 0x11acb18bd7e 0xd42a3653377f)))) (N 3943298 (N 3943269 (N 3943213 (L 0x198a399a3d7e) (nl 3943242 0x12aab18bd7e 0x112c2590fd7f)) (N 3943270 (L 0x14a6b18bd7e) (nl 3943271 0x1012c2590fd7f 0x12acb18bd7e))) (N 3943303 (N 3943300 (L 0x491aaa39377e) (nl 3943302 0x12a9b18bd7e 0x11a9b18bd7e)) (N 3943359 (nl 3943331 0x5c323633377f 0x291c44b2bd7f) (nl 3943360 0x1191c44b2bd7f 0x11acb18bd7e))))) (N 3944984 (N 3944170 (N 3943419 (N 3943389 (L 0x5c323633377f) (nl 3943418 0x59342633377f 0x11a9b18bd7e)) (N 3944141 (L 0x5c1a6633377f) (nl 3944144 0x12a9b18bd7e 0x5c9234b3377f))) (N 3944200 (N 3944172 (L 0x112c4550fd7f) (nl 3944199 0x591d04b3377f 0x12acb18bd7e)) (N 3944202 (nl 3944201 0x1491d04b3377f 0x11acb18bd7e) (nl 3944982 0x5c1b24b3377f 0x12b8998bd7e)))) (N 3945823 (N 3945043 (N 3945040 (L 0x11b8998bd7e) (nl 3945042 0x12a9a9a3d7e 0x11aca9a3d7e)) (N 3945821 (L 0x141ac8d85dff) (nl 3945822 0x18e84d2bd7e 0xf12b8998bd7e))) (N 3945826 (N 3945824 (L 0x12e8692bd7e) (nl 3945825 0xf11b8998bd7e 0x11e8692bd7e)) (N 3945854 (nl 3945852 0x5c2a3692b77f 0x12c969a3d7e) (nl 3945855 0x11cc69a3d7e 0x141cc4d85dff)))))))))) (N 5165274 (N 4479077 (N 4022473 (N 3992980 (N 3991989 (N 3968588 (N 3967691 (N 3967575 (N 3945882 (L 0x192ac4763d7e) (nl 3945884 0x21ac69a3d7e 0x5c2a3692b77f)) (N 3967602 (L 0x1538c91bd7e) (nl 3967658 0x14b8c91bd7e 0x18acd11bd7e))) (N 3967808 (N 3967749 (L 0x1538c91bd7e) (nl 3967807 0x1534d11bd7e 0x14b2d11bd7e)) (N 3968530 (L 0x5c1a6633377f) (nl 3968532 0x1638c51bd7e 0x14b8c51bd7e)))) (N 3970214 (N 3969431 (N 3968590 (L 0x14b4d11bd7e) (nl 3968591 0x1534d11bd7e 0x5c2a3594b77f)) (N 3970210 (L 0x11acb11bd7e) (nl 3970212 0x18e8591bd7e 0x14e8691bd7e))) (N 3970271 (N 3970215 (L 0x1568691bd7e) (nl 3970243 0x5c2a3594b77f 0x11cc711bd7e)) (N 3991963 (nl 3970272 0x21ac711bd7e 0x11ac711bd7e) (nl 3991964 0xf1538c91bd7e 0x1568a89bd7e))))) (N 3992168 (N 3992079 (N 3992018 (N 3991990 (L 0x14e2b09bd7e) (nl 3991991 0xf14b8c91bd7e 0x14e8a89bd7e)) (N 3992047 (L 0x18ccd09bd7e) (nl 3992076 0x28acd09bd7e 0x14e1b09bd7e))) (N 3992109 (N 3992080 (L 0xf1538c91bd7e) (nl 3992081 0x1568a89bd7e 0x5c323a2b377f)) (N 3992138 (nl 3992137 0x1554d09bd7e 0x2534d09bd7e) (nl 3992167 0x11acb09bd7e 0x14d2d09bd7e)))) (N 3992921 (N 3992918 (N 3992197 (L 0x14c1a6633377f) (nl 3992917 0x5c1a6a2b377f 0x14e1b09bd7e)) (N 3992919 (L 0xf1638c51bd7e) (nl 3992920 0x1668a49bd7e 0xf14b8c51bd7e))) (N 3992950 (N 3992922 (L 0x14e8a49bd7e) (nl 3992948 0x5c2a398cb77f 0x14d4d09bd7e)) (N 3992977 (nl 3992951 0x1554d09bd7e 0x14c2a3594b77f) (nl 3992978 0x12acb08fd7e 0x2534d09bd7e)))))) (N 4017367 (N 3994631 (N 3993819 (N 3993762 (N 3993758 (L 0x5c2a398cb77f) (nl 3993760 0x18e8989bd7e 0x14e8a89bd7e)) (N 3993763 (L 0x1568a89bd7e) (nl 3993791 0x5c2a398cb77f 0x11ccb09bd7e))) (N 3994600 (N 3993820 (L 0x21acb09bd7e) (nl 3994599 0x11acb09bd7e 0x28e8589bd7e)) (N 3994602 (nl 3994601 0x24e8689bd7e 0x12d8588fd7e) (nl 3994604 0x2568689bd7e 0x5c2c358cb77f)))) (N 4016585 (N 4016378 (N 3994632 (L 0x21cc709bd7e) (nl 3994660 0x11cc709bd7e 0x21ac709bd7e)) (N 4016469 (L 0x19c239993d7e) (nl 4016556 0x11a9b193d7e 0x291c24b33d7f))) (N 4017308 (N 4016586 (L 0x11aaa9a3d7e) (nl 4017306 0xd42ac474b77f 0x194b88793d7e)) (N 4017311 (nl 4017310 0x12a9b193d7e 0x11a9b193d7e) (nl 4017339 0x5c323594777f 0x59342594777f))))) (N 4019834 (N 4018991 (N 4018151 (N 4017368 (L 0x149342594777f) (nl 4017369 0x11aca5a3d7e 0x5c323594777f)) (N 4018209 (L 0x11b89993d7e) (nl 4018988 0x11aca9a3d7e 0x14e14d63d7e))) (N 4019021 (N 4018992 (L 0xf11b89993d7e) (nl 4018993 0x11e85953d7e 0x5c323594777f)) (N 4019050 (nl 4019049 0x11cc69a3d7e 0x21ac69a3d7e) (nl 4019833 0x11a55963d7e 0x11a9b193d7e)))) (N 4019950 (N 4019891 (N 4019862 (L 0xec6234b4b77f) (nl 4019890 0x592c2554777f 0x1492c2554777f)) (N 4019920 (L 0x11aca3a3d7e) (nl 4019949 0x59344554777f 0x11aaa3a3d7e))) (N 4021602 (N 4020790 (L 0xec1ac4b4b77f) (nl 4020791 0x11aaa9a3d7e 0x145238b91dff)) (N 4021632 (nl 4021603 0x11ca69a3d7e 0x145434b91dff) (nl 4022472 0xec1ac4b4b77f 0x11a9a5a3d7e))))))) (N 4093030 (N 4045963 (N 4044223 (N 4043377 (N 4041755 (N 4041697 (L 0x143298791dff) (nl 4041726 0x12a9b18bd7e 0x292c4472bd7f)) (N 4042538 (L 0x12aca5a3d7e) (nl 4042596 0x12b8998bd7e 0x12a9a9a3d7e))) (N 4043408 (N 4043378 (L 0x14e14d63d7e) (nl 4043379 0xf12b8998bd7e 0x12e8594bd7e)) (N 4043437 (L 0x12c969a3d7e) (nl 4044220 0x192b8472bd7e 0x12a9b18bd7e)))) (N 4044281 (N 4044278 (N 4044249 (L 0xd4a23531b77f) (nl 4044251 0x413444727d7f 0x59350473377f)) (N 4044279 (L 0x12aca3a3d7e) (nl 4044280 0x149350473377f 0x11aca3a3d7e))) (N 4045122 (N 4044339 (L 0x5c2b2473377f) (nl 4045121 0x5c8a6473377f 0x11aca9a3d7e)) (N 4045180 (nl 4045179 0x141ac8b89dff 0x11aaa9a3d7e) (nl 4045961 0x146238b89dff 0x21ac69a3d7e))))) (N 4070350 (N 4068611 (N 4067766 (N 4045991 (L 0x5c2a3653377f) (nl 4045992 0x11ca69a3d7e 0x146434b89dff)) (N 4067768 (L 0x18e84d33d7e) (nl 4068609 0x12e85553d7e 0x12b8c333d7e))) (N 4068727 (N 4068669 (L 0x11b8c333d7e) (nl 4068670 0x11acd153d7e 0x5c2a3555377f)) (N 4069510 (nl 4068728 0x11aad153d7e 0x5c1a5555377f) (nl 4069568 0x11a59963d7e 0x191a9b11bd7e)))) (N 4092996 (N 4092155 (N 4070351 (L 0x21a55963d7e) (nl 4070380 0x11a55963d7e 0x191c9711bd7e)) (N 4092156 (L 0x28e84cb3d7e) (nl 4092157 0x22e854d3d7e 0x19658469bd7e))) (N 4092999 (N 4092997 (L 0x14e1b09bd7e) (nl 4092998 0xf12b8c333d7e 0x12e8a2b3d7e)) (N 4093001 (nl 4093000 0xf11b8c333d7e 0x11e8a2b3d7e) (nl 4093029 0x5c2a394d377f 0x11ccd0d3d7e)))))) (N 4455587 (N 4117446 (N 4093898 (N 4093087 (N 4093057 (L 0x14c2a3555377f) (nl 4093059 0x21acd0d3d7e 0x5c2a394d377f)) (N 4093088 (L 0x11cad0d3d7e) (nl 4093870 0x14c1a5555377f 0x11c598e3d7e))) (N 4094739 (N 4093899 (L 0x21a598e3d7e) (nl 4093928 0x11a598e3d7e 0x191c9b09bd7e)) (N 4117390 (nl 4094768 0x21a558e3d7e 0x1a1c9709bd7e) (nl 4117418 0xecc628a8d7ff 0x592d0472b77f)))) (N 4119128 (N 4118288 (N 4117448 (L 0x1492d0472b77f) (nl 4117506 0xec4b4471b77f 0x5ca25472b77f)) (N 4118346 (L 0x11aca9a3d7e) (nl 4118347 0x11aaa9a3d7e 0x143239985dff))) (N 4142735 (N 4119158 (L 0x21ac69a3d7e) (nl 4119159 0x11ca69a3d7e 0x143435985dff)) (N 4167935 (nl 4143547 0x314b8871bd7e 0x314d8471bd7e) (nl 4455471 0x324d8469bd7e 0x11a9e192f7e))))) (N 4476496 (N 4457211 (N 4456312 (N 4455588 (L 0x11aae192f7e) (nl 4456310 0x142a3598af7f 0x12a9e192f7e)) (N 4456370 (L 0x11a9e192f7e) (nl 4456371 0x11ace192f7e 0x141a55592f7f))) (N 4457995 (N 4457990 (L 0x11a5998af7e) (nl 4457994 0x14f04d92f7e 0x11f05992f7e)) (N 4458051 (nl 4458023 0x141a94d92f7f 0x11c5598af7e) (nl 4458052 0x21a5598af7e 0x11a5598af7e)))) (N 4477396 (N 4477335 (N 4476612 (L 0x11a9c9c2f7e) (nl 4476613 0x11aac9c2f7e 0x142a3598af7f)) (N 4477337 (L 0x12a9c5c2f7e) (nl 4477395 0x11a9c5c2f7e 0x11acc5c2f7e))) (N 4479019 (N 4478236 (L 0x141a55592f7f) (nl 4479015 0x11ac8dc2f7e 0x14f04d92f7e)) (N 4479048 (nl 4479020 0x15704d92f7e 0x141a94d92f7f) (nl 4479076 0x11cc4dc2f7e 0x21ac4dc2f7e)))))))) (N 4650494 (N 4573212 (N 4525241 (N 4503317 (N 4501637 (N 4500161 (N 4500044 (L 0x11ac4dc2f7e) (nl 4500160 0x11a9c9c2f7e 0x11aac9c2f7e)) (N 4500798 (L 0x143235986f7f) (nl 4501610 0x11aac9c2f7e 0x11acc5c2f7e))) (N 4501697 (N 4501639 (L 0x12aac5c2f7e) (nl 4501693 0x11aac3c2f7e 0x14a6c5c2f7e)) (N 4501698 (L 0x11acc5c2f7e) (nl 4502538 0x141a65392f7f 0x11ac8dc2f7e)))) (N 4524431 (N 4503350 (N 4503321 (L 0x14f04d92f7e) (nl 4503322 0x15704d92f7e 0x141aa4b92f7f)) (N 4503378 (L 0x11cc4dc2f7e) (nl 4503379 0x21ac4dc2f7e 0x11ac4dc2f7e))) (N 4524492 (N 4524433 (L 0x12a9c9c2f7e) (nl 4524491 0x11a9c9c2f7e 0x11acc9c2f7e)) (N 4525185 (nl 4525158 0x141a5598af7f 0x11acc9c2f7e) (nl 4525187 0x12aac9c2f7e 0x11aac9c2f7e))))) (N 4527708 (N 4526082 (N 4525997 (N 4525245 (L 0x14a6c9c2f7e) (nl 4525246 0x11acc9c2f7e 0x141a65986f7f)) (N 4525999 (L 0x12acc5c2f7e) (nl 4526026 0x11acc5c2f7e 0x12aac5c2f7e))) (N 4527677 (N 4526084 (L 0x14a6c5c2f7e) (nl 4526925 0x12acc5c2f7e 0x12ac87c2f7e)) (N 4527682 (nl 4527681 0x14f04d8af7e 0x14f04d8af7e) (nl 4527706 0x141ac4b8af7f 0x14f04d8af7e)))) (N 4549634 (N 4527765 (N 4527737 (L 0x16704d8af7e) (nl 4527764 0x12cc47c2f7e 0x30ac4dc2f7e)) (N 4527766 (L 0x22ac47c2f7e) (nl 4548880 0x12ac47c2f7e 0x11a9c91af7e))) (N 4552097 (N 4550473 (L 0x11aac916f7e) (nl 4552070 0x12acc50ef7e 0x14f0471af7e)) (N 4573207 (nl 4552153 0x1670471af7e 0x382c471af7e) (nl 4573211 0x14f0c89af7e 0x1570c89af7e)))))) (N 4576486 (N 4574802 (N 4573966 (N 4573269 (N 4573240 (L 0x141a9c89af7f) (nl 4573268 0x11c9c89af7e 0x21a9c89af7e)) (N 4573961 (L 0x11a9c89af7e) (nl 4573965 0x14f0c89af7e 0x1570c89af7e))) (N 4574023 (N 4573994 (L 0x141aac896f7f) (nl 4574022 0x11cac896f7e 0x21aac896f7e)) (N 4574777 (nl 4574773 0x11aac896f7e 0x14f0c49af7e) (nl 4574778 0x14f0c49af7e 0x141acc29af7f)))) (N 4575618 (N 4574860 (N 4574804 (L 0x14f0c49af7e) (nl 4574833 0x1670c49af7e 0x12ccc48ef7e)) (N 4574861 (L 0x382cc49af7e) (nl 4574862 0x22acc48ef7e 0x12acc48ef7e))) (N 4576458 (N 4575645 (L 0x14f0869af7e) (nl 4575701 0x1670869af7e 0x382c869af7e)) (N 4576484 (nl 4576459 0x24f0469af7e 0x14f0469af7e) (nl 4576485 0x3470469af7e 0x2670469af7e))))) (N 4626107 (N 4605169 (N 4601805 (N 4576513 (L 0x1670469af7e) (nl 4576542 0x384c469af7e 0x382c469af7e)) (N 4602644 (L 0x11a9e192f7e) (nl 4604324 0x12a9e192f7e 0x14f04d92f7e))) (N 4605286 (N 4605227 (L 0x11a9e192f7e) (nl 4605285 0x11ace192f7e 0x11aae192f7e)) (N 4606938 (nl 4606126 0x143235392f7f 0x311a98dc2f7e) (nl 4606967 0x311c94dc2f7e 0x311a94dc2f7e)))) (N 4627151 (N 4627002 (N 4626310 (L 0x11aae192f7e) (nl 4626946 0x11aae192f7e 0x12aae192f7e)) (N 4627035 (L 0x14a6e192f7e) (nl 4627093 0x11a9e192f7e 0x11ace192f7e))) (N 4628717 (N 4627152 (L 0x11aae192f7e) (nl 4627992 0x142a35592f7f 0x191a98dc2f7e)) (N 4628833 (nl 4628804 0x11f05992f7e 0x191c94dc2f7e) (nl 4650467 0x191a94dc2f7e 0x11ace18af7e))))))) (N 4751501 (N 4700198 (N 4653104 (N 4651422 (N 4650641 (N 4650550 (L 0x12aae18af7e) (nl 4650583 0x14a6e18af7e 0x11a9e18af7e)) (N 4650699 (L 0x11ace18af7e) (nl 4650700 0x11a9e18af7e 0x142a3598af7f))) (N 4651482 (N 4651424 (L 0x12a9e18af7e) (nl 4651480 0x11a9e18af7e 0x12ace18af7e)) (N 4652323 (nl 4651483 0x11ace18af7e 0x5c2a3598af7f) (nl 4653102 0x11a5998af7e 0x14f04d8af7e)))) (N 4675088 (N 4653135 (N 4653106 (L 0x12f0598af7e) (nl 4653107 0x11f0598af7e 0x442a3598af7f)) (N 4653163 (L 0x11c5598af7e) (nl 4653164 0x21a5598af7e 0x11a5598af7e))) (N 4699270 (N 4675871 (L 0x11a9e11af7e) (nl 4677495 0x11ace11af7e 0x11f0591af7e)) (N 4699448 (nl 4699361 0x14f0c89af7e 0x1570c89af7e) (nl 4699477 0x11c9e09af7e 0x11a9e09af7e))))) (N 4724649 (N 4700260 (N 4700203 (N 4700200 (L 0x14f0c49af7e) (nl 4700202 0x1670c49af7e 0x14f0c49af7e)) (N 4700231 (L 0x44323c2b2f7f) (nl 4700259 0x11cce09af7e 0x21ace09af7e))) (N 4701883 (N 4701043 (L 0x11ace09af7e) (nl 4701880 0x11f0989af7e 0x30f0589af7e)) (N 4723866 (nl 4701884 0x21f0589af7e 0x11f0589af7e) (nl 4724591 0x11aac9c2f7e 0x11a9c5c2f7e)))) (N 4728883 (N 4727230 (N 4726273 (L 0x11acc5c2f7e) (nl 4727114 0x11f05992f7e 0x191a9e192f7e)) (N 4727231 (L 0x11aac3c2f7e) (nl 4728071 0x143235392f7f 0x311a98d92f7e))) (N 4748978 (N 4728912 (L 0x311c94d92f7e) (nl 4729753 0x311a94d92f7e 0x491a699c2f7e)) (N 4750658 (nl 4749036 0x12a9c5c2f7e 0x12acc5c2f7e) (nl 4750660 0x14f04d8af7e 0x12f0598af7e)))))) (N 4826439 (N 4799436 (N 4752402 (N 4751562 (N 4751503 (L 0x192a9e18af7e) (nl 4751561 0x191a9e18af7e 0x11acc3c2f7e)) (N 4751619 (L 0x5c2a35592f7f) (nl 4751620 0x11aac3c2f7e 0x5c1a55592f7f))) (N 4753243 (N 4752460 (L 0x11a599c2f7e) (nl 4753242 0x311a98dc2f7e 0x21a559c2f7e)) (N 4775950 (nl 4753272 0x11a559c2f7e 0x311c94dc2f7e) (nl 4776008 0x11a5e132f7e 0x191a9e11af7e)))) (N 4800339 (N 4800282 (N 4800277 (L 0x30f04cb2f7e) (nl 4800281 0x14f0c29af7e 0x11f0c2b2f7e)) (N 4800310 (L 0x442a3c4b2f7f) (nl 4800338 0x11c5e0b2f7e 0x21a5e0b2f7e))) (N 4824728 (N 4800368 (L 0x11a5e0b2f7e) (nl 4824670 0x191c9e09af7e 0x492a9c58af7e)) (N 4824787 (nl 4824786 0x11acc3c2f7e 0x11aac3c2f7e) (nl 4825627 0xec1ac4b8af7f 0xd91ac8b8af7e))))) (N 5163594 (N 5162868 (N 5162752 (N 5162661 (L 0xd91cc4b8af7e) (nl 5162751 0x14f0c919f7e 0xf11a9e192f7e)) (N 5162839 (L 0x1570c919f7e) (nl 5162840 0x11cae191f7e 0x1042a3598af7f))) (N 5163590 (N 5162869 (L 0x491a693c1f7e) (nl 5163589 0x141a9c919f7f 0x14f0c519f7e)) (N 5163592 (nl 5163591 0xf12a9e192f7e 0x1670c519f7e) (nl 5163593 0xf11a9e192f7e 0x14f0c519f7e)))) (N 5164430 (N 5163650 (N 5163622 (L 0x5c1a9c919f7f) (nl 5163623 0x11cce191f7e 0x1041a55592f7f)) (N 5163651 (L 0x21ace191f7e) (nl 5163652 0x11a59591f7e 0x141acc515f7f))) (N 5164463 (N 5164434 (L 0x14f08d91f7e) (nl 5164435 0x11f09991f7e 0x141a98d91f7f)) (N 5164492 (nl 5164491 0x11c59989f7e 0x21a59989f7e) (nl 5165271 0x11a59989f7e 0x24f04d91f7e))))))))) (N 5283765 (N 5232525 (N 5208891 (N 5184677 (N 5183893 (N 5182932 (N 5165303 (N 5165275 (L 0x21f05991f7e) (nl 5165276 0x11f05919f7e 0x141c94d91f7f)) (N 5165304 (L 0x21c55989f7e) (nl 5165332 0x11c55989f7e 0x21a55989f7e))) (N 5183777 (N 5183686 (L 0x14f0c919f7e) (nl 5183776 0x14f0c919f7e 0xf11a9c9c2f7e)) (N 5183864 (L 0x1570c919f7e) (nl 5183865 0x11cac9c1f7e 0x1042a3598af7f)))) (N 5184617 (N 5184614 (N 5183894 (L 0x491a595c1f7e) (nl 5184498 0x141a9c919f7f 0x14f0c519f7e)) (N 5184615 (L 0x14f0c519f7e) (nl 5184616 0xf12a9c5c2f7e 0x1670c519f7e))) (N 5184647 (N 5184618 (L 0xf11a9c5c2f7e) (nl 5184619 0x14f0c519f7e 0x5c1aac915f7f)) (N 5184675 (nl 5184648 0x11ccc5c1f7e 0x1041a55592f7f) (nl 5184676 0x21acc5c1f7e 0x11a595c1f7e))))) (N 5186357 (N 5185517 (N 5185460 (N 5185455 (L 0x141acc319f7f) (nl 5185459 0x14f08d91f7e 0x15708d91f7e)) (N 5185488 (L 0x141a98d91f7f) (nl 5185516 0x11cc8dc1f7e 0x21ac8dc1f7e))) (N 5186300 (N 5186296 (L 0x11ac8dc1f7e) (nl 5186299 0x24f04d91f7e 0x25704d91f7e)) (N 5186328 (nl 5186301 0x14f04719f7e 0x141c94d91f7f) (nl 5186329 0x21cc4dc1f7e 0x11cc4dc1f7e)))) (N 5207441 (N 5207325 (N 5207234 (L 0x21ac4dc1f7e) (nl 5207324 0x14f0c915f7e 0xf11a9c9c2f7e)) (N 5207412 (L 0x1570c915f7e) (nl 5207413 0x11cac9c1f7e 0x1043235986f7f))) (N 5208078 (N 5207442 (L 0x491a699c1f7e) (nl 5208072 0x141aac915f7f 0x1570c915f7e)) (N 5208884 (nl 5208079 0xf11aac9c2f7e 0x1570c915f7e) (nl 5208890 0x1570c515f7e 0xf11acc5c2f7e)))))) (N 5210659 (N 5208979 (N 5208921 (N 5208918 (N 5208916 (L 0x1570c515f7e) (nl 5208917 0x14f0c515f7e 0xf12aac5c2f7e)) (N 5208919 (L 0x1670c515f7e) (nl 5208920 0xf11aac3c2f7e 0x1570c515f7e))) (N 5208950 (N 5208945 (L 0x5c2acc50df7f) (nl 5208949 0x14c6c5c1f7e 0x11ccc5c1f7e)) (N 5208977 (nl 5208974 0x1041a65392f7f 0x24a6c5c1f7e) (nl 5208978 0x21acc5c1f7e 0x11a693c1f7e)))) (N 5209819 (N 5209762 (N 5209757 (L 0x141acc515f7f) (nl 5209761 0x14f08d91f7e 0x15708d91f7e)) (N 5209790 (L 0x141aa8b91f7f) (nl 5209818 0x11cc8dc1f7e 0x21ac8dc1f7e))) (N 5210602 (N 5210598 (L 0x11ac8dc1f7e) (nl 5210601 0x24f04d91f7e 0x25704d91f7e)) (N 5210630 (nl 5210603 0x15704715f7e 0x141ca4b91f7f) (nl 5210631 0x21cc4dc1f7e 0x11cc4dc1f7e))))) (N 5232432 (N 5231714 (N 5231711 (N 5231594 (L 0x21ac4dc1f7e) (nl 5231710 0x14f0c90df7e 0x14f0c90df7e)) (N 5231712 (L 0xf12a9c9c2f7e) (nl 5231713 0x1670c90df7e 0xf11a9c9c2f7e))) (N 5231744 (N 5231715 (L 0x1570c90df7e) (nl 5231743 0x14329c90df7f 0x11ccc9c1f7e)) (N 5231772 (nl 5231771 0x1041a5598af7f 0x21acc9c1f7e) (nl 5231773 0x11a599c1f7e 0x142acc50df7f)))) (N 5232467 (N 5232464 (N 5232438 (L 0x1570c90df7e) (nl 5232439 0xf11acc9c2f7e 0x1570c90df7e)) (N 5232465 (L 0x14f0c90df7e) (nl 5232466 0xf12aac9c2f7e 0x1670c90df7e))) (N 5232493 (N 5232468 (L 0xf11aac9c2f7e) (nl 5232469 0x1570c90df7e 0x142aac90df7f)) (N 5232498 (nl 5232497 0x14c6c9c1f7e 0x11ccc9c1f7e) (nl 5232522 0x1041a65986f7f 0x24a6c9c1f7e))))))) (N 5257669 (N 5234206 (N 5233334 (N 5233278 (N 5233272 (N 5232526 (L 0x21acc9c1f7e) (nl 5232527 0x11a699c1f7e 0x1432cc30df7f)) (N 5233276 (L 0x1670c50df7e) (nl 5233277 0x14f0c50df7e 0xf12acc5c2f7e))) (N 5233281 (N 5233279 (L 0x1670c50df7e) (nl 5233280 0xf11acc5c2f7e 0x14f0c50df7e)) (N 5233306 (nl 5233305 0x142acc50df7f 0x14f0c50df7e) (nl 5233307 0xf12aac5c2f7e 0x1670c50df7e)))) (N 5234121 (N 5233364 (N 5233336 (L 0x14c6c5c1f7e) (nl 5233363 0x12ccc5c1f7e 0x24a6c5c1f7e)) (N 5233365 (L 0x22acc5c1f7e) (nl 5234117 0x192a395c1f7e 0x14f08d89f7e))) (N 5234148 (N 5234122 (L 0x14f08d89f7e) (nl 5234146 0x141ac8b89f7f 0x14f08d89f7e)) (N 5234204 (nl 5234177 0x16708d89f7e 0x12cc87c1f7e) (nl 5234205 0x30ac8dc1f7e 0x22ac87c1f7e))))) (N 5256099 (N 5234988 (N 5234962 (N 5234958 (L 0x12ac87c1f7e) (nl 5234961 0x24f04d89f7e 0x24f04d89f7e)) (N 5234963 (L 0x14f04d0df7e) (nl 5234987 0x141cc4b89f7f 0x24f04d89f7e))) (N 5235017 (N 5234989 (L 0x26704d89f7e) (nl 5235016 0x16704d0df7e 0x30cc4dc1f7e)) (N 5235045 (nl 5235018 0x22cc47c1f7e 0x12cc47c1f7e) (nl 5235046 0x24a647c1f7e 0x22ac47c1f7e)))) (N 5256853 (N 5256132 (N 5256103 (L 0x14f0c919f7e) (nl 5256104 0x1570c919f7e 0x141a9c919f7f)) (N 5256160 (L 0x11c9c919f7e) (nl 5256161 0x21a9c919f7e 0x11a9c919f7e))) (N 5256886 (N 5256857 (L 0x14f0c919f7e) (nl 5256858 0x1570c919f7e 0x141aac915f7f)) (N 5256915 (nl 5256914 0x11cac915f7e 0x21aac915f7e) (nl 5257665 0x11aac915f7e 0x14f0c519f7e)))))) (N 5281245 (N 5259376 (N 5257753 (N 5257696 (N 5257670 (L 0x14f0c519f7e) (nl 5257694 0x141acc319f7f 0x14f0c519f7e)) (N 5257725 (L 0x1670c519f7e) (nl 5257752 0x12ccc50df7e 0x382cc519f7e))) (N 5258537 (N 5257754 (L 0x22acc50df7e) (nl 5258510 0x12acc50df7e 0x14f08719f7e)) (N 5259350 (nl 5258593 0x16708719f7e 0x382c8719f7e) (nl 5259351 0x24f04719f7e 0x14f04719f7e)))) (N 5280491 (N 5259405 (N 5259377 (L 0x34704719f7e) (nl 5259378 0x26704719f7e 0x16704719f7e)) (N 5259434 (L 0x384c4719f7e) (nl 5280488 0x382c4719f7e 0x24f0c899f7e))) (N 5280520 (N 5280492 (L 0x2570c899f7e) (nl 5280493 0x11f09899f7e 0x141c9c899f7f)) (N 5280549 (nl 5280521 0x21c9c899f7e 0x11c9c899f7e) (nl 5281242 0x21a9c899f7e 0x24f0c899f7e))))) (N 5282112 (N 5282054 (N 5281274 (N 5281246 (L 0x2570c899f7e) (nl 5281247 0x11f09899f7e 0x141cac895f7f)) (N 5281275 (L 0x21cac895f7e) (nl 5281303 0x11cac895f7e 0x21aac895f7e))) (N 5282059 (N 5282057 (L 0x24f0c499f7e) (nl 5282058 0x24f0c499f7e 0x11f09299f7e)) (N 5282084 (nl 5282083 0x141ccc299f7f 0x24f0c499f7e) (nl 5282085 0x2670c499f7e 0x12f0948df7e)))) (N 5282899 (N 5282141 (N 5282113 (L 0x384cc499f7e) (nl 5282114 0x22ccc48df7e 0x12ccc48df7e)) (N 5282142 (L 0x1a4a3e099f7e) (nl 5282898 0x22acc48df7e 0x24f08699f7e))) (N 5282926 (N 5282924 (L 0x14f08699f7e) (nl 5282925 0x34708699f7e 0x26708699f7e)) (N 5282982 (nl 5282953 0x16708699f7e 0x384c8699f7e) (nl 5283739 0x382c8699f7e 0x24f04699f7e)))))))) (N 5382369 (N 5335997 (N 5314218 (N 5311605 (N 5309085 (N 5304877 (N 5283766 (L 0x24f04699f7e) (nl 5283794 0x26704699f7e 0x384c4699f7e)) (N 5305631 (L 0x14f0c919f7e) (nl 5306443 0x14f0c919f7e 0x14f0c519f7e))) (N 5309924 (N 5309086 (L 0xf11a9e192f7e) (nl 5309923 0x11f0c931f7e 0x14f0c519f7e)) (N 5309925 (L 0xf12a9e192f7e) (nl 5310764 0x12f0c531f7e 0x14f08d91f7e)))) (N 5312507 (N 5312450 (N 5312446 (L 0x24f04d91f7e) (nl 5312449 0x14f0c319f7e 0xf11a9e192f7e)) (N 5312451 (L 0x11f0c331f7e) (nl 5312479 0x442a3c531f7f 0x11cce191f7e))) (N 5312538 (N 5312508 (L 0x21ace191f7e) (nl 5312537 0x311a595c1f7e 0x11cae191f7e)) (N 5313378 (nl 5312567 0x1043235392f7f 0x14323c331f7f) (nl 5313407 0x311c98dc1f7e 0x311a98dc1f7e))))) (N 5334312 (N 5333562 (N 5330829 (N 5314219 (L 0x321c94dc1f7e) (nl 5330017 0x311c94dc1f7e 0x1570c915f7e)) (N 5333387 (L 0x1570c515f7e) (nl 5333388 0xf11aae192f7e 0x11f0c931f7e))) (N 5334226 (N 5333591 (L 0x11cae191f7e) (nl 5334225 0x491a693c1f7e 0x14f0c515f7e)) (N 5334254 (nl 5334227 0xf12aae192f7e 0x12f0c531f7e) (nl 5334283 0x14c6e191f7e 0x24a6e191f7e)))) (N 5334374 (N 5334317 (N 5334315 (L 0x14f0c515f7e) (nl 5334316 0xf11a9e192f7e 0x11f0c531f7e)) (N 5334345 (L 0x44323c331f7f) (nl 5334373 0x11cce191f7e 0x21ace191f7e))) (N 5334433 (N 5334403 (L 0x11a59591f7e) (nl 5334404 0x11cae191f7e 0x1042a35592f7f)) (N 5335244 (nl 5335157 0x142a3c531f7f 0x11f09991f7e) (nl 5335273 0x191c98dc1f7e 0x191a98dc1f7e)))))) (N 5358705 (N 5357863 (N 5357748 (N 5336085 (N 5335998 (L 0x21f05991f7e) (nl 5336084 0x11f04d31f7e 0x1a1c94dc1f7e)) (N 5355217 (L 0x191c94dc1f7e) (nl 5357747 0x1670c50df7e 0xf11ace18af7e))) (N 5357775 (N 5357773 (L 0x11f0c929f7e) (nl 5357774 0x14f0c90df7e 0xf12aae18af7e)) (N 5357831 (nl 5357802 0x12f0c929f7e 0x14c6e189f7e) (nl 5357860 0x24a6e189f7e 0x14f0c90df7e)))) (N 5357951 (N 5357893 (N 5357864 (L 0xf11a9e18af7e) (nl 5357865 0x11f0c929f7e 0x14329c90df7f)) (N 5357921 (L 0x11cce189f7e) (nl 5357922 0x21ace189f7e 0x11a59989f7e))) (N 5358701 (N 5357952 (L 0x11c9e189f7e) (nl 5357981 0x1042a3598af7f 0x142a3c929f7f)) (N 5358703 (nl 5358702 0x14f0c50df7e 0xf12a9e18af7e) (nl 5358704 0x12f0c529f7e 0xf11a9e18af7e))))) (N 5359603 (N 5358762 (N 5358734 (N 5358706 (L 0x11f0c525f7e) (nl 5358732 0x5c2a3c929f7f 0x12cce189f7e)) (N 5358735 (L 0x11cce189f7e) (nl 5358761 0x14c2a3598af7f 0x311a693c1f7e))) (N 5359544 (N 5358764 (L 0x21ace189f7e) (nl 5359542 0x5c2a3c929f7f 0x14f08d89f7e)) (N 5359547 (nl 5359546 0x12f09989f7e 0x11f09989f7e) (nl 5359575 0x442a39989f7f 0x11c59989f7e)))) (N 5360388 (N 5360384 (N 5359604 (L 0x21a59989f7e) (nl 5360383 0x11a59989f7e 0x24f04d89f7e)) (N 5360385 (L 0x22f05989f7e) (nl 5360386 0x192f04729f7e 0x21f05989f7e))) (N 5360444 (N 5360415 (L 0x442c35989f7f) (nl 5360416 0x21c55989f7e 0x11c55989f7e)) (N 5382253 (nl 5382162 0x21a55989f7e 0x14f0c919f7e) (nl 5382340 0x1570c919f7e 0x11c9e119f7e))))))) (N 5456257 (N 5408323 (N 5406641 (N 5383151 (N 5383094 (N 5383090 (L 0x11a9e119f7e) (nl 5383092 0x14f0c519f7e 0x1670c519f7e)) (N 5383095 (L 0x14f0c519f7e) (nl 5383123 0x44323c331f7f 0x11cce119f7e))) (N 5384772 (N 5383152 (L 0x21ace119f7e) (nl 5383935 0x11ace119f7e 0x11f09919f7e)) (N 5384776 (nl 5384775 0x30f05919f7e 0x21f05919f7e) (nl 5406551 0x11f05919f7e 0x24f0c899f7e)))) (N 5407481 (N 5406729 (N 5406642 (L 0x2570c899f7e) (nl 5406728 0x11f09899f7e 0x21c9e099f7e)) (N 5407479 (L 0x11c9e099f7e) (nl 5407480 0x24f0c499f7e 0x2670c499f7e))) (N 5407511 (N 5407482 (L 0x12f0948df7e) (nl 5407484 0x24f0c499f7e 0x44343c2b1f7f)) (N 5407540 (nl 5407512 0x21cce099f7e 0x11cce099f7e) (nl 5408320 0x21ace099f7e 0x30f09899f7e))))) (N 5432713 (N 5431868 (N 5409164 (N 5408324 (L 0x21f09899f7e) (nl 5409161 0x11f09899f7e 0x24f04c8df7e)) (N 5431118 (L 0x21f05899f7e) (nl 5431147 0x11cac9c1f7e 0x491a693c1f7e))) (N 5431873 (N 5431871 (L 0x194f0c515f7e) (nl 5431872 0xf11a9c5c2f7e 0x11f0c531f7e)) (N 5431929 (nl 5431901 0x44323c331f7f 0x11ccc5c1f7e) (nl 5431930 0x21acc5c1f7e 0x11a595c1f7e)))) (N 5434483 (N 5434394 (N 5433553 (L 0x11f09991f7e) (nl 5433554 0x21f05991f7e 0x11f04d31f7e)) (N 5434395 (L 0x1091a9e192f7e) (nl 5434482 0x11f0c331f7e 0x11cac3c1f7e))) (N 5435352 (N 5434512 (L 0x1043235392f7f) (nl 5435323 0x14323c331f7f 0x311c98d91f7e)) (N 5436164 (nl 5436163 0x311a98d91f7e 0x321c94d91f7e) (nl 5437005 0x311c94d91f7e 0x491c699c1f7e)))))) (N 5460523 (N 5458783 (N 5457100 (N 5456288 (N 5456258 (L 0x194f0c50df7e) (nl 5456259 0xf12a9c5c2f7e 0x12f0c529f7e)) (N 5456317 (L 0x12ccc5c1f7e) (nl 5457098 0x311a693c1f7e 0x14f08d89f7e))) (N 5457941 (N 5457939 (L 0x12f09989f7e) (nl 5457940 0x24f04d89f7e 0x22f05989f7e)) (N 5458781 (nl 5458780 0x192f04729f7e 0x491e1c531f7e) (nl 5458782 0x1092a9e18af7e 0x12f0c329f7e)))) (N 5458843 (N 5458813 (N 5458784 (L 0x1091a9e18af7e) (nl 5458785 0x11f0c329f7e 0x5c2a3c531f7f)) (N 5458814 (L 0x11ccc3c1f7e) (nl 5458841 0x14c2a35592f7f 0x21acc3c1f7e))) (N 5459654 (N 5458871 (L 0x5c2a3c531f7f) (nl 5458872 0x11cac3c1f7e 0x14c1a55592f7f)) (N 5459683 (nl 5459682 0x11c599c1f7e 0x21a599c1f7e) (nl 5459712 0x11a599c1f7e 0x311c98dc1f7e))))) (N 5507563 (N 5483202 (N 5483169 (N 5460552 (L 0x21a559c1f7e) (nl 5482328 0x321c94dc1f7e 0x30f04d31f7e)) (N 5483173 (L 0x14f0c319f7e) (nl 5483174 0x11f0c331f7e 0x442a3c531f7f))) (N 5483260 (N 5483230 (L 0x11c5e131f7e) (nl 5483231 0x21a5e131f7e 0x11a5e131f7e)) (N 5507558 (nl 5506717 0x191c9e119f7e 0x1a4f04699f7e) (nl 5507561 0x24f0c299f7e 0x21f0c2b1f7e)))) (N 5531952 (N 5507619 (N 5507590 (L 0x442c3c4b1f7f) (nl 5507591 0x21c5e0b1f7e 0x11c5e0b1f7e)) (N 5507648 (L 0x21a5e0b1f7e) (nl 5531950 0x1a1c9e099f7e 0x1392a9c58af7e))) (N 5532038 (N 5531980 (L 0xec4a3c919f7f) (nl 5532008 0x11ccc3c1f7e 0x21acc3c1f7e)) (N 5532879 (nl 5532039 0x11cac3c1f7e 0x1dc1ac4b8af7f) (nl 5533719 0xd91cc8b89f7e 0xda1cc4b89f7e))))))))))

set_option maxRecDepth 200000 in
private def wTree2 : WTree := N 23476281 (N 22744727 (N 22066011 (N 22040868 (N 22020684 (N 22018915 (N 22015551 (N 22012096 (nl 22011342 0xa94a38df3e78 0x14b18df3774) (nl 22012908 0x14b28bf3774 0x14b487f3774)) (N 22016390 (nl 22016388 0x11a9a9f3774 0xc11a98ddbe78) (N 22018070 (L 0x12a9a5f3774) (nl 22018911 0x14d14df3774 0x3314947f1f74)))) (N 22019002 (N 22018944 (nl 22018916 0x492a395f3e74 0x4434947f3737) (N 22018972 (L 0x1945e1b97f4) (nl 22018973 0x2925e1b97f4 0x11aca3f3774))) (N 22019032 (nl 22019031 0x1943e1b97f4 0x11aaa3f3774) (N 22019872 (L 0x1432393f3737) (nl 22019873 0x11aaa9f3774 0x145238bf3737))))) (N 22040056 (N 22035644 (N 22020713 (nl 22020685 0x11ca69f3774 0x145434bf3737) (nl 22020714 0x1c234bf27f4 0x145234bf3757)) (N 22037294 (nl 22036482 0x14b28df3774 0x15328bf3774) (N 22039853 (L 0x153487f3774) (nl 22040027 0x11aaa9f3774 0x1943e1b57f4)))) (N 22040781 (N 22040692 (nl 22040690 0x11aaa9f3774 0x491a599ebe74) (N 22040748 (L 0x12aaa5f3774) (nl 22040777 0x14a6a5f3774 0x311aaa3bbe74))) (N 22040810 (nl 22040782 0x11a9a5f3774 0x2c34947f3737) (N 22040838 (L 0x1945e1b57f4) (nl 22040839 0x2925e1b57f4 0x11aca5f3774)))))) (N 22064325 (N 22042551 (N 22041738 (N 22040898 (nl 22040897 0x1943e1b57f4 0x11a9a5f3774) (nl 22041622 0x142a395f3737 0x11b199f3774)) (N 22042462 (nl 22041739 0x11aaa9f3774 0x144a38df3737) (N 22042463 (L 0xf11b199f3774) (nl 22042550 0x11d159f3774 0x11ca69f3774)))) (N 22061682 (N 22042580 (nl 22042579 0x144c34df3737 0x1c234df27f4) (N 22060004 (L 0x144a34df3757) (nl 22060842 0x14b48deb774 0x15348beb774))) (N 22064238 (nl 22064213 0x163487eb774 0x11aca9eb774) (N 22064240 (L 0x491aca3bbe74) (nl 22064296 0x12aaa9eb774 0x14a6a9eb774))))) (N 22065168 (N 22064387 (N 22064330 (nl 22064329 0x491aaa3bbe74 0x11a9a9eb774) (N 22064358 (L 0x445434be7737) (nl 22064386 0x1945e1ad7f4 0x2925e1ad7f4))) (N 22064445 (nl 22064416 0x11aca9eb774 0x18c3e1ad7f4) (N 22064446 (L 0x11aaa9eb774) (nl 22065166 0x2c5238be7737 0xc11a98dbbe78)))) (N 22065226 (N 22065171 (nl 22065170 0x12a9a5eb774 0x11a9a5eb774) (N 22065197 (L 0x2c34947e7737) (nl 22065199 0x18c5e1ad7f4 0x1945e1ad7f4))) (N 22065228 (nl 22065227 0x12aca5eb774 0x2925e1ad7f4) (N 22065229 (L 0x11aca5eb774) (nl 22066009 0x141a595eb6b7 0x12b199eb774))))))) (N 22113948 (N 22089617 (N 22066881 (N 22066849 (N 22066070 (nl 22066069 0x11b199eb774 0x11aca9eb774) (nl 22066848 0x141a98deb6b7 0x14d14deb774)) (N 22066851 (nl 22066850 0xf12b199eb774 0x12d159eb774) (N 22066852 (L 0xf11b199eb774) (nl 22066853 0x11d159eb774 0x141c94deb6b7)))) (N 22088718 (N 22066909 (nl 22066882 0x11cc69eb774 0x141c94deb6b7) (N 22066910 (L 0x21ac69eb774) (nl 22066911 0x11b84dea7f4 0x141a94deb6d7))) (N 22088835 (nl 22088834 0x11a9e15f774 0x191aac97be74) (N 22089557 (L 0x2c323537be67) (nl 22089559 0x12a9e15f774 0x11a9e15f774))))) (N 22113106 (N 22091242 (N 22090458 (nl 22089618 0x11a5e17b774 0x2c1a5557be67) (N 22091237 (L 0x191ac8d7be72) (nl 22091241 0x14f04d5f774 0x11f04d7b774))) (N 22091298 (nl 22091270 0x2c1a94d7be67 0x191cc4d7be72) (N 22091299 (L 0x1a1ac4d7be72) (nl 22113016 0x191ac4d7be72 0x194e28afbe74)))) (N 22113224 (N 22113194 (nl 22113107 0xf11a9e15f774 0x11f098df774) (N 22113195 (L 0x191cac8fbe74) (nl 22113223 0x11c323537be67 0x491a692fbe74))) (N 22113945 (nl 22113944 0x2c32392fbe67 0x311e292fbe74) (N 22113946 (L 0xf12a9e15f774) (nl 22113947 0x12f094df774 0xf11a9e15f774)))))) (N 22115687 (N 22114790 (N 22114005 (N 22113977 (nl 22113949 0x11f094df774 0x2c32986fbe67) (nl 22113978 0x11c5e0fb774 0x11c1a5557be67)) (N 22114007 (nl 22114006 0x21a5e0fb774 0x11a594df774) (N 22114785 (L 0x2c1a594fbe67) (nl 22114789 0x14f08cdf774 0x11f08cfb774)))) (N 22115629 (N 22114846 (nl 22114818 0x2c1a98cfbe67 0x191cc8cfbe72) (N 22114847 (L 0x1a1ac8cfbe72) (nl 22115626 0x191ac8cfbe72 0x24f04cdf774))) (N 22115631 (nl 22115630 0x21f04cfb774 0x11c94cdf774) (N 22115658 (L 0x2c1c94cfbe67) (nl 22115659 0x1a1cc4cfbe72 0x191cc4cfbe72))))) (N 22743944 (N 22721987 (N 22719468 (nl 22719261 0x1a1ac4cfbe72 0x614a3a99f778) (N 22720305 (L 0x191a9a99f774) (nl 22720307 0x911a98df3e78 0x192a9a59f774))) (N 22743016 (nl 22742809 0x194d14d9f774 0x14a38df3e74) (N 22743647 (L 0x11a98df3e74) (nl 22743770 0x15238bf3e74 0x11aa8bf3e74)))) (N 22744609 (N 22744487 (nl 22743973 0x1543c9f1f74 0x191aaa9f3774) (N 22744582 (L 0x192aaa5f3774) (nl 22744607 0x191aca5f3774 0x194a3a5f3774))) (N 22744694 (nl 22744665 0x12aa87f3e74 0x14a687f3e74) (N 22744698 (L 0x311a9a5bbe74) (nl 22744699 0x191a9a5f3774 0x1434947f3737)))))))) (N 22817023 (N 22769088 (N 22768007 (N 22746289 (N 22744814 (N 22744756 (nl 22744755 0x1545c5f1f74 0x2525c5f1f74) (nl 22744785 0x11a595f3e74 0x1543c3f1f74)) (N 22745539 (nl 22744815 0x191a9a5f3774 0x1432987f3737) (N 22745655 (L 0x11a98df3e74) (nl 22745656 0x11a98df3e74 0x145238bf3737)))) (N 22746496 (N 22746380 (nl 22746379 0x198c359f3774 0xf11a98df3e74) (N 22746467 (L 0x11c94df3e74) (nl 22746468 0x11c94df3e74 0x145434bf3737))) (N 22767169 (nl 22746497 0x15234bf2f74 0x145234bf3757) (N 22767401 (L 0x194b48deb774) (nl 22767403 0x194b18deb774 0x192b199eb774))))) (N 22768303 (N 22768213 (N 22768130 (nl 22768035 0x191aca9eb774 0x16238bebe74) (N 22768155 (L 0x11ac8bebe74) (nl 22768157 0x194a3a9eb774 0x192aaa9eb774))) (N 22768246 (nl 22768242 0x194a6a9eb774 0x491a9a5bbe74) (N 22768247 (L 0x191a9a9eb774) (nl 22768275 0x444c34deb6b7 0x1545c9e9f74)))) (N 22768967 (N 22768333 (nl 22768304 0x2525c9e9f74 0x11a599ebe74) (N 22768362 (L 0x1543c9e9f74) (nl 22768363 0x191aaa9eb774 0x145238be7737))) (N 22769083 (nl 22768969 0x194a5a5eb774 0x12ac87ebe74) (N 22769085 (L 0x911a98dbbe78) (nl 22769087 0x192a9a5eb774 0x191a9a5eb774)))))) (N 22770799 (N 22769986 (N 22769144 (N 22769116 (nl 22769114 0x1434947e7737 0x1645c5e9f74) (nl 22769143 0x1545c5e9f74 0x192aca5eb774)) (N 22769146 (nl 22769145 0x2525c5e9f74 0x11a595ebe74) (N 22769926 (L 0x1452587e7737) (nl 22769928 0x192b199eb774 0x11a98debe74)))) (N 22770767 (N 22770649 (nl 22769987 0x11ac8debe74 0x1452587e7737) (N 22770765 (L 0x198c559eb774) (nl 22770766 0x194d14deb774 0x1092b199eb774))) (N 22770769 (nl 22770768 0x192d159eb774 0xf11a98debe74) (N 22770770 (L 0x11c94debe74) (nl 22770798 0x1434947e7737 0x11cc4debe74))))) (N 22793535 (N 22792751 (N 22770827 (nl 22770826 0x1454547e7737 0x21ac4debe74) (N 22770828 (L 0x152547eaf74) (nl 22792635 0x1452547e7757 0x11a9c97be74))) (N 22793474 (nl 22792752 0x11aac97be74 0x14323537be67) (N 22793476 (L 0x12a9c57be74) (nl 22793534 0x11a9c57be74 0x11acc57be74)))) (N 22795187 (N 22795154 (nl 22794375 0x141a5557be67 0x11ac8d7be72) (N 22795158 (L 0x14e14d7be74) (nl 22795159 0x15614d7be74 0x141a94d7be67))) (N 22795216 (nl 22795215 0x11cc4d7be72 0x21ac4d7be72) (N 22816179 (L 0x11ac4d7be72) (nl 22816933 0x14e18cfbe74 0x14e28afbe74))))))) (N 23451893 (N 22818706 (N 22817863 (N 22817140 (N 22817111 (nl 22817024 0xf11a9c97be74 0x11e198fbe74) (nl 22817112 0x11cac8fbe74 0x104323537be67)) (N 22817745 (nl 22817141 0x491a594fbe74 0x1432392fbe67) (N 22817861 (L 0x14e486fbe74) (nl 22817862 0x311e194fbe74 0xf12a9c57be74)))) (N 22817895 (N 22817865 (nl 22817864 0x12e194fbe74 0xf11a9c57be74) (N 22817866 (L 0x11e194fbe74) (nl 22817894 0x1432986fbe67 0x11ccc4fbe74))) (N 22817923 (nl 22817922 0x1041a5557be67 0x21acc4fbe74) (N 22817924 (L 0x11a594fbe74) (nl 22818702 0x141a594fbe67 0x14e18cfbe74))))) (N 22819576 (N 22819543 (N 22818735 (nl 22818707 0x15618cfbe74 0x141a98cfbe67) (N 22818763 (L 0x11cc8cfbe72) (nl 22818764 0x21ac8cfbe72 0x11ac8cfbe72))) (N 22819547 (nl 22819546 0x24e14cfbe74 0x25614cfbe74) (N 22819548 (L 0x11c94cfbe74) (nl 22819575 0x141c94cfbe67 0x21cc4cfbe72)))) (N 23450413 (N 23450087 (nl 22819604 0x11cc4cfbe72 0x21ac4cfbe72) (N 23450210 (L 0x614a38df3e78) (nl 23450384 0x311a9a99f774 0x1543c9f1ef4))) (N 23451887 (nl 23451885 0x491a699ebd74 0x912ac87ebd78) (N 23451888 (L 0x192a395f3e74) (nl 23451892 0x311a9a59f774 0x311a9a59f774)))))) (N 23474743 (N 23474447 (N 23452733 (N 23451949 (nl 23451921 0x142ca47f36b7 0x1546c3f1ef4) (nl 23451950 0x2526c3f1ef4 0x11a693f3e74)) (N 23453573 (nl 23453567 0x11aa8bf3e74 0x314d14d9f774) (N 23453574 (L 0xf11aa8bf3e74) (nl 23474421 0x11ca4bf3e74 0x311aca9eb774)))) (N 23474653 (N 23474570 (nl 23474475 0x191ac8debe74 0x16238debe74) (N 23474595 (L 0x11ac8debe74) (nl 23474597 0x194a38debe74 0x192a399ebe74))) (N 23474686 (nl 23474682 0x194a38debe74 0x311aaa9eb774) (N 23474687 (L 0x11a98debe74) (nl 23474715 0x141c94deb6b7 0x1545c9e9ef4))))) (N 23475469 (N 23475433 (N 23474773 (nl 23474744 0x2525c9e9ef4 0x11a599ebe74) (N 23474802 (L 0x1543c9e9ef4) (nl 23474803 0x311aaa9eb774 0x144a38deb6b7))) (N 23475436 (nl 23475435 0x314b18deb774 0x1932399ebe74) (N 23475440 (L 0x311b199eb774) (nl 23475441 0x11aa8bebe74 0x141ca4beb6b7)))) (N 23476248 (N 23475498 (nl 23475497 0x1546c9e9ef4 0x2526c9e9ef4) (N 23476245 (L 0x11a699ebe74) (nl 23476247 0x191a595ebe74 0x132c87ebe74))) (N 23476253 (nl 23476252 0x311aca5eb774 0x191a595ebe74) (N 23476277 (L 0x2c1c555eb6b7) (nl 23476279 0x311a9a5eb774 0x12aa87ebe74))))))))) (N 24207164 (N 23525901 (N 23500670 (N 23477959 (N 23476340 (N 23476335 (N 23476308 (nl 23476282 0x311a9a5eb774 0x142ca47eb6b7) (nl 23476310 0x1646c5e9ef4 0x1546c3e9ef4)) (N 23476337 (nl 23476336 0x14a687ebe74 0x2626c5e9ef4) (N 23476338 (L 0x192a395ebe74) (nl 23476339 0x2526c3e9ef4 0x11a693ebe74)))) (N 23477180 (N 23477120 (nl 23477093 0x144a687eb6b7 0x11ac8debe74) (N 23477122 (L 0x12aa87ebe74) (nl 23477176 0x11aa8bebe74 0x14a687ebe74))) (N 23477927 (nl 23477181 0x11ac8debe74 0x144a687eb6b7) (N 23477933 (L 0x191c559ebe74) (nl 23477934 0xf11ac8debe74 0x11cc4debe74))))) (N 23478017 (N 23477963 (N 23477961 (nl 23477960 0x194c34debe74 0xf12aa87ebe74) (nl 23477962 0x12ca47ebe74 0xf11aa8bebe74)) (N 23477988 (nl 23477964 0x11ca4bebe74 0x142ca47eb6b7) (N 23477992 (L 0x14c647ebe74) (nl 23477993 0x11cc4debe74 0x144c647eb6b7)))) (N 23499191 (N 23478021 (nl 23478020 0x24a647ebe74 0x21ac4debe74) (N 23478022 (L 0x14a647eaef4) (nl 23499075 0x144a647eb6d7 0x11a9c97be74))) (N 23499829 (nl 23499192 0x11aac97be74 0x142a3557be67) (N 23500641 (L 0x11aac97be74) (nl 23500668 0x11acc57be74 0x12aac57be74)))))) (N 23524217 (N 23502409 (N 23501569 (N 23500728 (nl 23500724 0x11aac37be74 0x14a6c57be74) (nl 23500729 0x11acc57be74 0x141a6537be67)) (N 23502352 (nl 23502348 0x11ac8d7be72 0x14e24d7be74) (N 23502353 (L 0x14e24d7be74) (nl 23502381 0x141aa4b7be67 0x11cc4d7be72)))) (N 23523551 (N 23523373 (nl 23502410 0x21ac4d7be72 0x11ac4d7be72) (N 23523463 (L 0x14e28cfbe74) (nl 23523464 0xf11a9c97be74 0x11e198fbe74))) (N 23523580 (nl 23523552 0x11cac8fbe74 0x1042a3557be67) (N 23523581 (L 0x491a698fbd74) (nl 23524211 0x142a394fbe67 0x15628afbe74))))) (N 23525060 (N 23525055 (N 23525023 (nl 23524218 0xf11aac97be74 0x11e298fbe74) (N 23525029 (L 0x156486fbe74) (nl 23525030 0xf11acc57be74 0x11e494fbe74))) (N 23525057 (nl 23525056 0x14e286fbe74 0xf12aac57be74) (N 23525058 (L 0x12e294fbe74) (nl 23525059 0xf11aac37be74 0x11e292fbe74)))) (N 23525116 (N 23525088 (nl 23525084 0x142aa86fbe67 0x14c6c4fbe74) (N 23525089 (L 0x11ccc4fbe74) (nl 23525113 0x1041a6537be67 0x24a6c4fbe74))) (N 23525118 (nl 23525117 0x21acc4fbe74 0x11a692fbe74) (N 23525896 (L 0x141a692fbe67) (nl 23525900 0x14e28cfbe74 0x14e28cfbe74))))))) (N 24182779 (N 24181996 (N 23526770 (N 23526737 (N 23525957 (nl 23525929 0x141aa8afbe67 0x11cc8cfbe72) (nl 23525958 0x21ac8cfbe72 0x11ac8cfbe72)) (N 23526741 (nl 23526740 0x24e24cfbe74 0x24e24cfbe74) (N 23526742 (L 0x11ca4afbe74) (nl 23526769 0x141ca4afbe67 0x21cc4cfbe72)))) (N 24181963 (N 24181727 (nl 23526798 0x11cc4cfbe72 0x21ac4cfbe72) (N 24181847 (L 0x6162587ebd78) (nl 24181849 0x311a599ebd74 0x311a599ebd74))) (N 24181967 (nl 24181965 0x791aa8bebd78 0x3132399ebd74) (N 24181968 (L 0x11a98debd74) (nl 24181994 0xa49434bb97fc 0x1645c5e9df4))))) (N 24182717 (N 24182685 (N 24182024 (nl 24182023 0x1545c9e9df4 0x311a699ebd74) (N 24182025 (L 0x2525c9e9df4) (nl 24182026 0x11a599ebd74 0xa49238bb97fc))) (N 24182688 (nl 24182687 0x191a599ebd74 0x191a599ebd74) (N 24182692 (L 0x311a599ebd74) (nl 24182693 0x11ac8bebd74 0xa435147b97fc)))) (N 24182750 (N 24182721 (nl 24182719 0x311a98debd74 0x192a399ebd74) (N 24182722 (L 0x11aa8bebd74) (nl 24182748 0xa494547b97fc 0x1646c3e9df4))) (N 24182776 (nl 24182775 0x1546c9e9df4 0x311a599ebd74) (N 24182777 (L 0x2626c3e9df4) (nl 24182778 0x192a399ebd74 0x2526c9e9df4)))))) (N 24185212 (N 24183616 (N 24183531 (N 24183525 (nl 24182780 0x11a699ebd74 0xa492587b97fc) (nl 24183529 0x494b18d9f774 0x311a595ebd74)) (N 24183534 (nl 24183533 0x12ac87ebd74 0x191a595ebd74) (N 24183560 (L 0xa435147b97fc) (nl 24183589 0x12aa87ebd74 0x1646c5e9df4)))) (N 24184401 (N 24183618 (nl 24183617 0x14a687ebd74 0x2626c5e9df4) (N 24184372 (L 0x192a395ebd74) (nl 24184374 0x12ac87ebd74 0x11ac8debd74))) (N 24184459 (nl 24184457 0x12aa87ebd74 0x14a687ebd74) (N 24185207 (L 0x12ac87ebd74) (nl 24185211 0x494d14d9f774 0x311c559ebd74))))) (N 24185298 (N 24185240 (N 24185214 (nl 24185213 0xf12ac87ebd74 0x12cc47ebd74) (N 24185215 (L 0xf11ac8debd74) (nl 24185216 0x11cc4debd74 0xa435147b97fc))) (N 24185242 (nl 24185241 0x194c34debd74 0xf12aa87ebd74) (N 24185269 (L 0x12ca47ebd74) (nl 24185271 0x14c647ebd74 0x12cc47ebd74)))) (N 24206414 (N 24185300 (nl 24185299 0x24a647ebd74 0x22ac47ebd74) (N 24206354 (L 0x162647eadf4) (nl 24206356 0x12a9c97bd74 0x11a9c97bd74))) (N 24207081 (nl 24206415 0x11acc97bd74 0x141a55577d67) (N 24207108 (L 0x11acc97bd74) (nl 24207110 0x12aac97bd74 0x11aac97bd74)))))))) (N 24234048 (N 24231524 (N 24230741 (N 24209600 (N 24207922 (N 24207169 (nl 24207168 0x14a6c97bd74 0x11acc97bd74) (nl 24207920 0x141a65377d67 0x12acc57bd74)) (N 24208005 (nl 24207949 0x11acc57bd74 0x12aac57bd74) (N 24208007 (L 0x14a6c57bd74) (nl 24208848 0x12acc57bd74 0x12ac877bd74)))) (N 24209660 (N 24209605 (nl 24209604 0x14e44d7bd74 0x15644d7bd74) (N 24209629 (L 0x2c1a55577d67) (nl 24209631 0x14e24d7bd74 0x16624d7bd74))) (N 24209688 (nl 24209687 0x12cc477bd74 0x30ac4d7bd74) (N 24209689 (L 0x22ac477bd74) (nl 24230625 0x12ac477bd74 0x14e48cfbd74))))) (N 24230804 (N 24230746 (N 24230743 (nl 24230742 0x14e18cfbd74 0xf12a9c97bd74) (N 24230744 (L 0x12e198fbd74) (nl 24230745 0xf11a9c97bd74 0x11e198fbd74))) (N 24230775 (nl 24230774 0x141a98cf7d67 0x11ccc8fbd74) (N 24230802 (L 0x1041a55577d67) (nl 24230803 0x21acc8fbd74 0x11a598fbd74)))) (N 24231496 (N 24231469 (nl 24231463 0x141a594f7d67 0x15648afbd74) (N 24231470 (L 0xf11acc97bd74) (nl 24231495 0x11e498fbd74 0x14e28afbd74))) (N 24231498 (nl 24231497 0xf12aac97bd74 0x12e298fbd74) (N 24231499 (L 0xf11aac97bd74) (nl 24231500 0x11e298fbd74 0x141aa8af7d67)))))) (N 24232394 (N 24232308 (N 24231556 (N 24231529 (nl 24231528 0x14c6c8fbd74 0x11ccc8fbd74) (nl 24231553 0x1041a65377d67 0x24a6c8fbd74)) (N 24231558 (nl 24231557 0x21acc8fbd74 0x11a698fbd74) (N 24232303 (L 0x141a692f7d67) (nl 24232307 0x166486fbd74 0x14e486fbd74)))) (N 24232336 (N 24232310 (nl 24232309 0xf12acc57bd74 0x12e494fbd74) (N 24232311 (L 0xf11acc57bd74) (nl 24232312 0x11e494fbd74 0x2c1a594f7d67))) (N 24232338 (nl 24232337 0x14e286fbd74 0xf12aac57bd74) (N 24232365 (L 0x12e294fbd74) (nl 24232367 0x14c6c4fbd74 0x12ccc4fbd74))))) (N 24233236 (N 24233153 (N 24232396 (nl 24232395 0x24a6c4fbd74 0x22acc4fbd74) (N 24233148 (L 0x192a394fbd74) (nl 24233152 0x14e48cfbd74 0x15648cfbd74))) (N 24233179 (nl 24233177 0x2c1a594f7d67 0x14e28cfbd74) (N 24233208 (L 0x16628cfbd74) (nl 24233235 0x12cc86fbd74 0x30ac8cfbd74)))) (N 24233994 (N 24233989 (nl 24233237 0x22ac86fbd74 0x12ac86fbd74) (N 24233992 (L 0x24e44cfbd74) (nl 24233993 0x25644cfbd74 0x11cc4cfbd74))) (N 24234019 (nl 24234018 0x2c1c554f7d67 0x24e24cfbd74) (N 24234020 (L 0x26624cfbd74) (nl 24234047 0x12ca46fbd74 0x30cc4cfbd74))))))) (N 24941328 (N 24938809 (N 24916968 (N 24913695 (N 24234076 (nl 24234049 0x22cc46fbd74 0x12cc46fbd74) (nl 24234077 0x24a646fbd74 0x22ac46fbd74)) (N 24915288 (nl 24914449 0x11a5c53ef74 0x11a6c33ef74) (N 24916885 (L 0x192a3e13ef74) (nl 24916912 0x11f04d3ef74 0x12f0473ef74)))) (N 24938083 (N 24938026 (nl 24938022 0x3826473ef74 0x311e2e0bef74) (N 24938027 (L 0x11f0c8bef74) (nl 24938055 0x8c323c2bef7c 0x11c5c4bef74))) (N 24938776 (nl 24938084 0x21a5c4bef74 0x11a5c4bef74) (N 24938780 (L 0x311f0c8bef74) (nl 24938781 0x11f0c8bef74 0x74323c2bef7c))))) (N 24939676 (N 24939593 (N 24938838 (nl 24938837 0x11c6c2bef74 0x21a6c2bef74) (N 24939588 (L 0x11a6c2bef74) (nl 24939592 0x311e4e0bef74 0x11f0c4bef74))) (N 24939619 (nl 24939617 0x741a5c4bef7c 0x311e1e0bef74) (N 24939648 (L 0x12f0c4bef74) (nl 24939675 0x192c3e0bef74 0x3826c4bef74)))) (N 24941273 (N 24940433 (nl 24939677 0x1a2a3e0bef74 0x192a3e0bef74) (N 24940460 (L 0x11f08cbef74) (nl 24940516 0x12f086bef74 0x382686bef74))) (N 24941299 (nl 24941274 0x21f04cbef74 0x11f04cbef74) (N 24941300 (L 0x30f04cbef74) (nl 24941301 0x22f046bef74 0x12f046bef74)))))) (N 25646874 (N 25646057 (N 25645307 (N 25645303 (nl 24941357 0x384646bef74 0x382646bef74) (nl 25645306 0x321e2e0bdf74 0x21f0c8bdf74)) (N 25645335 (nl 25645308 0x11f08cbdf74 0x8c343c2bdf7c) (N 25645336 (L 0x21c5c4bdf74) (nl 25645364 0x11c5c4bdf74 0x21a5c4bdf74)))) (N 25646090 (N 25646061 (nl 25646060 0x321f0c8bdf74 0x21f0c8bdf74) (N 25646062 (L 0x11f08abdf74) (nl 25646089 0x74343c2bdf7c 0x21c6c2bdf74))) (N 25646869 (nl 25646118 0x11c6c2bdf74 0x21a6c2bdf74) (N 25646872 (L 0x321e4e0bdf74) (nl 25646873 0x21f0c4bdf74 0x491f08cbdf74))))) (N 25647714 (N 25646928 (N 25646899 (nl 25646898 0x741c5c4bdf7c 0x321e1e0bdf74) (N 25646900 (L 0x22f0c4bdf74) (nl 25646927 0x12f086bdf74 0x3846c4bdf74))) (N 25646956 (nl 25646929 0x1a2c3e0bdf74 0x192c3e0bdf74) (N 25646957 (L 0x321a5e0bdf74) (nl 25647713 0x1a2a3e0bdf74 0x21f08cbdf74)))) (N 25647797 (N 25647740 (nl 25647739 0x11f08cbdf74 0x30f08cbdf74) (N 25647741 (L 0x22f086bdf74) (nl 25647768 0x12f086bdf74 0x384686bdf74))) (N 25648580 (nl 25648554 0x382686bdf74 0x21f04cbdf74) (N 25648581 (L 0x321f04cbdf74) (nl 25648609 0x22f046bdf74 0x384646bdf74)))))))))

set_option maxRecDepth 200000 in
private def wTree3 : WTree := N 44016227 (N 43324806 (N 43275190 (N 43251671 (N 43228931 (N 42566948 (N 42542588 (N 42526700 (N 42519040 (L 0x194b18dbbe78) (nl 42519852 0x194a3a9bbe78 0x194a5a5bbe78)) (N 42527539 (nl 42527537 0x11a9a9f3766 0xc11a98ddbe78) (nl 42529219 0x12a9a5f3766 0x14d14df3766))) (N 42551002 (N 42543426 (L 0x194a38df3e78) (nl 42544238 0x191aa8bf3e78 0x314a5a5bbe78)) (N 42551841 (nl 42551839 0x11aaa9f3766 0x491a599ebe78) (nl 42551897 0x12aaa5f3766 0x14a6a5f3766)))) (N 42624165 (N 42575362 (N 42567786 (L 0x311ac8bebe78) (nl 42568626 0x191ac8bebe78 0x192ac87ebe78)) (N 42575389 (nl 42575387 0x11aca9eb5e6 0x491aca3bbe78) (nl 42575445 0x12aaa9eb5e6 0x14a6a9eb5e6))) (N 43226412 (N 43224726 (L 0x194e28afbe78) (nl 43226205 0x311a98df3e78 0x311aa8bf3e78)) (N 43227249 (nl 43227017 0x191a9a99f778 0x491aa8bf3e78) (nl 43227251 0x491a98df3e78 0x192a9a59f778))))) (N 43250591 (N 43237346 (N 43231456 (N 43230617 (L 0x194d14d9f778) (nl 43231454 0x191a9a99f778 0x911a98df3e74)) (N 43237341 (nl 43233136 0x192a9a59f778 0x194d14d9f778) (nl 43237345 0x3314947f1ef8 0x492a395f3e78))) (N 43237403 (N 43237374 (L 0x8c34947f36b7) (nl 43237402 0x11c5e1b9f6c 0x21a5e1b9f6c)) (N 43249753 (nl 43249028 0x311a595f3e78 0x194a3a9f3778) (nl 43249960 0x14a38df3e66 0x11a98df3e66)))) (N 43251526 (N 43250917 (N 43250714 (L 0x15238bf3e66) (nl 43250888 0x11aa8bf3e66 0x1543c9f1f66)) (N 43251403 (nl 43251377 0x11aa8bf3e66 0x14a687f3e66) (nl 43251431 0x152587f3e66 0x192aaa5f3778))) (N 43251609 (N 43251551 (L 0x191aca5f3778) (nl 43251553 0x194a3a5f3778 0x12aa87f3e66)) (N 43251642 (nl 43251638 0x14a687f3e66 0x311a9a5bbe78) (nl 43251643 0x191a9a5f3778 0x1436187f1f2f)))))) (N 43259240 (N 43253440 (N 43252599 (N 43251729 (N 43251699 (L 0x11c5e1b5f6c) (nl 43251700 0x21a5e1b5f6c 0x191aca5f3778)) (N 43251759 (nl 43251758 0x1543c3f1f66 0x191a9a5f3778) (nl 43252483 0x14323c3f2f2f 0x11a98df3e66))) (N 43253323 (N 43252600 (L 0x11a98df3e66) (nl 43253233 0x149238bf372f 0x198ca4df3778)) (N 43253411 (nl 43253324 0xf11a98df3e66 0x11c94df3e66) (nl 43253412 0x11c94df3e66 0x149434bf372f)))) (N 43255814 (N 43254919 (N 43253441 (L 0x15234bf2f66) (nl 43254165 0x149234bf374f 0x11a98df3e66)) (N 43255756 (nl 43255731 0x11aa8bf3e66 0x191aca5f3778) (nl 43255758 0x194a3a5f3778 0x12aa87f3e66))) (N 43258486 (N 43257438 (L 0x14a687f3e66) (nl 43258457 0x198c359f3778 0x1543c9f1f66)) (N 43259211 (nl 43259207 0x191b299f3778 0x311aaa3bbe78) (nl 43259212 0x191b195f3778 0x2c36187f17be))))) (N 43264374 (N 43261821 (N 43260052 (N 43259268 (L 0x11c5e1b5f6c) (nl 43259269 0x21a5e1b5f6c 0x11a595f3e66)) (N 43260893 (nl 43260892 0x11a98df3e66 0xf11a98df3e66) (nl 43261734 0x11c94df3e66 0x318a395bbe78))) (N 43262691 (N 43261850 (L 0x1543c3f1f66) (nl 43261851 0x191aaa3f3778 0x14323c3f2f2f)) (N 43263532 (nl 43263503 0x191aaa9f3778 0x191ca69f3778) (nl 43264373 0x15234bf2f66 0x191a9a5f3778)))) (N 43274951 (N 43274113 (N 43265215 (L 0x1433187f372f) (nl 43273388 0x1433147f374f 0x194a5a9eb778)) (N 43274347 (nl 43274345 0x194b48deb778 0x194b18deb778) (nl 43274925 0x196318deb778 0x194a6a9eb778))) (N 43275099 (N 43274979 (L 0x191aca9eb778) (nl 43275074 0x16238bebe66 0x11ac8bebe66)) (N 43275157 (nl 43275101 0x194a3a9eb778 0x192aaa9eb778) (nl 43275186 0x194a6a9eb778 0x311a98debe78))))))) (N 43284439 (N 43277711 (N 43276032 (N 43275307 (N 43275247 (N 43275191 (L 0x191a9a9eb778) (nl 43275219 0x5c36186bfe3e 0x11c5e1adf6c)) (N 43275277 (nl 43275248 0x21a5e1adf6c 0x11ac8bebe66) (nl 43275306 0x1543c9e9f65 0x11aa8bebe66))) (N 43275913 (N 43275791 (L 0x14323c3e6f2f) (nl 43275911 0x162587ebe66 0x194a5a5eb778)) (N 43276029 (nl 43276027 0x12ac87ebe66 0x491a98dbbe78) (nl 43276031 0x192a9a5eb778 0x191a9a5eb778)))) (N 43276870 (N 43276087 (N 43276058 (L 0x1436187e5f2f) (nl 43276060 0x1645c5e9f63 0x11c5e1adf6c)) (N 43276089 (nl 43276088 0x12ac87ebe66 0x21a5e1adf6c) (nl 43276090 0x191aca5eb778 0x141a5c5e6f2f))) (N 43276931 (N 43276872 (L 0x196318deb778) (nl 43276930 0x11a98debe66 0x11ac8debe66)) (N 43277709 (nl 43277593 0x1492587e772f 0x198cc4deb778) (nl 43277710 0x194d14deb778 0x1096318deb778))))) (N 43279362 (N 43277771 (N 43277714 (N 43277712 (L 0x196514deb778) (nl 43277713 0xf11a98debe66 0x11c94debe66)) (N 43277743 (nl 43277742 0x1436147e6f2f 0x11cc4debe66) (nl 43277770 0x1494547e772f 0x21ac4debe66))) (N 43278552 (N 43277772 (L 0x152547eaf65) (nl 43278550 0x1492547e774f 0x194b18deb778)) (N 43279304 (nl 43279279 0x192b199eb778 0x11ac8bebe66) (nl 43279306 0x194a3a9eb778 0x192aaa9eb778)))) (N 43282788 (N 43281798 (N 43280116 (L 0x194a6a9eb778) (nl 43280118 0x194a5a5eb778 0x12ac87ebe66)) (N 43282759 (nl 43282755 0x198c559eb778 0x491aaa3bbe78) (nl 43282760 0x191b199eb778 0x5c343c2bfe3e))) (N 43283596 (N 43282816 (L 0x11c5e1adf6c) (nl 43282817 0x21a5e1adf6c 0x11a599ebe66)) (N 43283627 (nl 43283598 0xc11a98dbbb78 0x192b195eb778) (nl 43283656 0x1645c5e9f63 0x192b495eb778)))))) (N 43300478 (N 43286240 (N 43286124 (N 43285280 (N 43285278 (L 0x196318deb778) (nl 43285279 0x194d14deb778 0x1096318deb778)) (N 43286121 (nl 43286119 0x196514deb778 0x3314947e9ef8) (nl 43286123 0x312a395ebe78 0x492a395bbe78))) (N 43286181 (N 43286152 (L 0x5c36186bfe3e) (nl 43286180 0x11c5e1adf6c 0x21a5e1adf6c)) (N 43286210 (nl 43286182 0x191aca3eb778 0x5c323c33fe3e) (nl 43286239 0x1543c3e9f65 0x191aaa3eb778)))) (N 43287893 (N 43287081 (N 43287022 (L 0x14323c3e6f2f) (nl 43287080 0x11a599ebe66 0x191aaa9eb778)) (N 43287863 (nl 43287862 0x149238be772f 0x21a559ebe66) (nl 43287892 0x11ac4beaf63 0x191ca69eb778))) (N 43299695 (N 43287922 (L 0x149434be772f) (nl 43299579 0x149234be774f 0x11a9c97be66)) (N 43300418 (nl 43299696 0x11aac97be66 0x8c2a3557be67) (nl 43300420 0x12a9c57be66 0x11a9c57be66))))) (N 43310628 (N 43302159 (N 43302098 (N 43300479 (L 0x11acc57be66) (nl 43301319 0x8c1a5557be67 0x11a98d7be66)) (N 43302103 (nl 43302102 0x14e14d7be66 0x15614d7be66) (nl 43302131 0x141a94d5fe6e 0x11c94d7be66))) (N 43307987 (N 43302160 (L 0x21a94d7be66) (nl 43307148 0x11a94d7be66 0x11a9c97be66)) (N 43310512 (nl 43309667 0x12a9c57be66 0x14e14d7be66) (nl 43310570 0x191a9e15f778 0x11acc37be66)))) (N 43323967 (N 43312281 (N 43310629 (L 0x11aac37be66) (nl 43311469 0x14323535fe6e 0x311a98d7be78)) (N 43323123 (nl 43312310 0x311c94d7be78 0x311a94d7be78) (nl 43323877 0x14e18cfbe66 0x14e28afbe66))) (N 43324084 (N 43324055 (nl 43323968 0xf11a9c97be66 0x15618afbe66) (nl 43324056 0x11cac8fbe66 0x17c2a3557be67)) (N 43324689 (nl 43324085 0x11aa8afbe66 0x8c2a394fbe67) (nl 43324805 0x14e486fbe66 0x194f086df778)))))))) (N 43983196 (N 43958836 (N 43332374 (N 43325707 (N 43324866 (N 43324809 (N 43324807 (L 0xf12a9c57be66) (nl 43324808 0x166186fbe66 0xf11a9c57be66)) (N 43324838 (nl 43324810 0x156186fbe66 0x1432986dfe6e) (nl 43324839 0x11ccc4fbe66 0x17c1a5557be67))) (N 43325646 (N 43324867 (L 0x21acc4fbe66) (nl 43324868 0x314a686fbe78 0x8c1a594fbe67)) (N 43325651 (nl 43325650 0x14e18cfbe66 0x15618cfbe66) (nl 43325679 0x141a98cdfe6e 0x11c98cfbe66)))) (N 43326520 (N 43326490 (N 43325708 (L 0x21a98cfbe66) (nl 43326487 0x11a98cfbe66 0x24e14cfbe66)) (N 43326492 (nl 43326491 0x25614cfbe66 0x11c94cfbe66) (nl 43326519 0x141c94cdfe6e 0x21c94cfbe66))) (N 43328082 (N 43326548 (L 0x11c94cfbe66) (nl 43327328 0x21a94cfbe66 0x14e18cfbe66)) (N 43331536 (nl 43328894 0x14e28afbe66 0x14e486fbe66) (nl 43331537 0xf11a9c97be66 0x11e198fbe66))))) (N 43335018 (N 43334901 (N 43333215 (N 43332375 (L 0x194f086df778) (nl 43332376 0xf12a9c57be66 0x12e194fbe66)) (N 43334897 (nl 43334056 0x14e18cfbe66 0x24e14cfbe66) (nl 43334900 0x311e194fbe78 0x1091a9e15f778))) (N 43334958 (N 43334902 (L 0x191f092df778) (nl 43334930 0x8c2a394fbe67 0x11ccc2fbe66)) (N 43334988 (nl 43334959 0x21acc2fbe66 0x311a594fbe78) (nl 43334989 0x11cac2fbe66 0x104323535fe6e)))) (N 43957154 (N 43336669 (N 43335829 (L 0x1432392dfe6e) (nl 43335858 0x311c98cfbe78 0x311a98cfbe78)) (N 43956306 (nl 43336670 0x321c94cfbe78 0x311c94cfbe78) (nl 43957031 0x191a98df3e78 0x191aa8bf3e78))) (N 43958655 (N 43957328 (L 0x191a98df3e78) (nl 43957357 0x1543c9f1ee6 0x11a98df3e66)) (N 43958831 (nl 43958829 0x492ac87ebd78 0x492ac87ebd78) (nl 43958832 0x192aa87f3e78 0x311a9a59f778)))))) (N 43981391 (N 43966405 (N 43960517 (N 43958893 (N 43958837 (L 0x311a9a59f778) (nl 43958865 0x142e287f1eaf 0x11c6e1b5eec)) (N 43959677 (nl 43958894 0x21a6e1b5eec 0x194a687f3e78) (nl 43960511 0x11aa8bf3e66 0x191c94df3e78))) (N 43963034 (N 43960518 (L 0xf11aa8bf3e66) (nl 43961359 0x11ca4bf3e66 0x311a9a99f778)) (N 43964716 (nl 43963036 0x912ac87ebd74 0x192a395f3e78) (nl 43966401 0x314d14d9f778 0x491a599ebd78)))) (N 43966608 (N 43966462 (N 43966406 (L 0x491a599ebd78) (nl 43966434 0x7434947f36b7 0x11c6e1b5eec)) (N 43966492 (nl 43966463 0x21a6e1b5eec 0x191a595f3e78) (nl 43966579 0x4932399ebd78 0x14c3c5f1ee6))) (N 43968261 (N 43966609 (L 0x491a699ebd78) (nl 43967449 0x142a3c5f2eaf 0x191a98df3e78)) (N 43980666 (nl 43968290 0x191c94df3e78 0x14a34df2ee6) (nl 43981365 0x191ac8debe78 0x194a687ebe78))))) (N 43981747 (N 43981630 (N 43981539 (N 43981419 (L 0x191ac8debe78) (nl 43981514 0x16238debe66 0x11ac8debe66)) (N 43981597 (nl 43981541 0x194a38debe78 0x192aa87ebe78) (nl 43981626 0x194a38debe78 0x311aaa9eb778))) (N 43981687 (N 43981631 (L 0x11a98debe66) (nl 43981659 0x141e18de9eaf 0x11c5e1adeec)) (N 43981717 (nl 43981688 0x21a5e1adeec 0x11ac8debe66) (nl 43981746 0x1543c9e9ee6 0x11a98debe66)))) (N 43982413 (N 43982379 (N 43982203 (L 0x142a3c5eaeaf) (nl 43982377 0x191ac8bebe78 0x191aa8bebe78)) (N 43982384 (nl 43982380 0x191aa8bebe78 0x315318deb778) (nl 43982385 0x11aa8bebe66 0x141e28be9eaf))) (N 43983043 (N 43982441 (L 0x11c6e1adeec) (nl 43982442 0x21a6e1adeec 0x11ac8bebe66)) (N 43983191 (nl 43983189 0x162687ebe66 0x314a5a5eb778) (nl 43983192 0x132c87ebe66 0x311aca5eb778))))))) (N 43990792 (N 43984908 (N 43984037 (N 43983254 (N 43983223 (N 43983197 (L 0x311aca5eb778) (nl 43983221 0x4436187e57be 0x311a9a5eb778)) (N 43983226 (nl 43983225 0x12aa87ebe66 0x311a9a5eb778) (nl 43983252 0x142e287e9eaf 0x1646c5e9ee3))) (N 43983281 (N 43983279 (L 0x11c6e1adeec) (nl 43983280 0x14a687ebe66 0x2626c5e9ee3)) (N 43983283 (nl 43983282 0x12ac87ebe66 0x21a6e1adeec) (nl 43983284 0x194a687ebe78 0x141a6c3eaeaf)))) (N 43984877 (N 43984120 (N 43984064 (L 0x11ac8debe66) (nl 43984066 0x12aa87ebe66 0x11aa8bebe66)) (N 43984125 (nl 43984124 0x14a687ebe66 0x11ac8debe66) (nl 43984871 0x148a687eb6af 0x191cc4debe78))) (N 43984904 (N 43984878 (L 0xf11ac8debe66) (nl 43984903 0x11cc4debe66 0x194c34debe78)) (N 43984906 (nl 43984905 0xf12aa87ebe66 0x12ca47ebe66) (nl 43984907 0xf11aa8bebe66 0x11ca4bebe66))))) (N 43987394 (N 43984966 (N 43984937 (N 43984932 (L 0x142e247eaeaf) (nl 43984936 0x14c647ebe66 0x11cc4debe66)) (N 43984964 (nl 43984961 0x148c647eb6af 0x24a647ebe66) (nl 43984965 0x21ac4debe66 0x14a647eaee6))) (N 43985746 (N 43985719 (L 0x148a647eb6cf) (nl 43985744 0x11ac8debe66 0x194a38debe78)) (N 43986582 (nl 43985802 0x192a399ebe78 0x194a38debe78) (nl 43986584 0x314b18deb778 0x1932399ebe78)))) (N 43990010 (N 43989949 (N 43987396 (L 0x191a595ebe78) (nl 43989076 0x132c87ebe66 0x191c559ebe78)) (N 43989954 (nl 43989953 0x311b199eb778 0x311b199eb778) (nl 43989982 0x745434beb6b7 0x11c6e1adeec))) (N 43990127 (N 43990011 (L 0x21a6e1adeec) (nl 43990040 0x11a699ebe66 0x3192399eb778)) (N 43990157 (nl 43990156 0x1543c9e9ee6 0x311b299eb778) (nl 43990790 0x44323c3e67be 0x491a599bbd78)))))) (N 43992621 (N 43990997 (N 43990881 (N 43990849 (N 43990821 (L 0x192a395ebe78) (nl 43990848 0x1646c5e9ee3 0x194a687ebe78)) (N 43990877 (nl 43990850 0x2626c5e9ee3 0x192a395ebe78) (nl 43990879 0x311aaa3eb778 0x3132aa3eb778))) (N 43990938 (N 43990882 (L 0x311aaa3eb778) (nl 43990910 0x44343c3e57be 0x11c5e1adeec)) (N 43990940 (nl 43990939 0x21a5e1adeec 0x11a595ebe66) (nl 43990968 0x141a5c5eaeaf 0x14c3c5e9ee6)))) (N 43992530 (N 43991722 (N 43990998 (L 0x311aaa3eb778) (nl 43991689 0x142a3c5eaeaf 0x194a38debe78)) (N 43991838 (nl 43991780 0x11a98debe66 0x11a599ebe66) (nl 43991839 0x191a98debe78 0x148a38deb6af))) (N 43992563 (N 43992559 (L 0x1a4a34debe78) (nl 43992562 0x311ca69eb778 0xf11a98debe66)) (N 43992592 (nl 43992564 0x11c94debe66 0x141e14deaeaf) (nl 43992620 0x11c559ebe66 0x21a559ebe66))))) (N 44008513 (N 44006773 (N 43992680 (N 43992650 (L 0x11ac4deaee3) (nl 43992651 0x191c94debe78 0x148c34deb6af)) (N 44006135 (nl 44006019 0x148a34deb6cf 0x11a9c97be66) (nl 44006136 0x11aac97be66 0x742a3557be67))) (N 44007614 (N 44007585 (L 0x11aac97be66) (nl 44007612 0x11acc57be66 0x12aac57be66)) (N 44007672 (nl 44007668 0x11aac37be66 0x14a6c57be66) (nl 44007673 0x11acc57be66 0x741a5557be67)))) (N 44014342 (N 44009297 (N 44009292 (L 0x11aa8b7be66) (nl 44009296 0x14e24d7be66 0x14e24d7be66)) (N 44009353 (nl 44009325 0x141aa4b5fe6e 0x11ca4b7be66) (nl 44009354 0x21aa4b7be66 0x11aa4b7be66))) (N 44015270 (N 44015181 (nl 44014545 0x11aac97be66 0x11aac97be66) (nl 44015237 0x12aac57be66 0x14a6c57be66)) (N 44015386 (nl 44015328 0x11a9c57be66 0x11acc57be66) (nl 44015387 0x11a9c57be66 0x142a3555fe6e))))))))) (N 44724233 (N 44690561 (N 44039658 (N 44032061 (N 44031967 (N 44030495 (N 44017068 (N 44016952 (L 0x191a98d7be78) (nl 44017039 0x11e1597be66 0x191c94d7be78)) (N 44030407 (nl 44030317 0x191a94d7be78 0x14e28cfbe66) (nl 44030408 0xf11a9c97be66 0x15618cfbe66))) (N 44030525 (N 44030496 (L 0x11cac8fbe66) (nl 44030524 0x1642a3557be67 0x11a98cfbe66)) (N 44031161 (nl 44031155 0x742a394fbe67 0x15628afbe66) (nl 44031162 0xf11aac97be66 0x15628afbe66)))) (N 44032003 (N 44031999 (N 44031973 (L 0x156486fbe66) (nl 44031974 0xf11acc57be66 0x156486fbe66)) (N 44032001 (nl 44032000 0x14e286fbe66 0xf12aac57be66) (nl 44032002 0x166286fbe66 0xf11aac37be66))) (N 44032032 (N 44032004 (L 0x14e286fbe66) (nl 44032028 0x142aa86dfe6e 0x14c6c4fbe66)) (N 44032057 (nl 44032033 0x11ccc4fbe66 0x1641a5557be67) (nl 44032060 0x24a6c4fbe66 0x21acc4fbe66))))) (N 44033742 (N 44032902 (N 44032844 (N 44032062 (L 0x194a686fbe78) (nl 44032840 0x741a594fbe67 0x14e28cfbe66)) (N 44032873 (nl 44032845 0x14e28cfbe66 0x141aa8adfe6e) (nl 44032901 0x11ca8afbe66 0x21aa8afbe66))) (N 44033685 (N 44033681 (L 0x11aa8afbe66) (nl 44033684 0x24e24cfbe66 0x24e24cfbe66)) (N 44033713 (nl 44033686 0x11ca4afbe66 0x141ca4adfe6e) (nl 44033714 0x21ca4afbe66 0x11ca4afbe66)))) (N 44038934 (N 44036172 (N 44034522 (L 0x21aa4afbe66) (nl 44035360 0x14e28cfbe66 0x15628afbe66)) (N 44038731 (nl 44038730 0x156486fbe66 0xf11aac97be66) (nl 44038905 0x11e298fbe66 0x11cac8fbe66))) (N 44039570 (N 44039568 (L 0x491a692fbd78) (nl 44039569 0x194e286fbe78 0xf12aac57be66)) (N 44039626 (nl 44039597 0x12e294fbe66 0x14c6c4fbe66) (nl 44039655 0x24a6c4fbe66 0x311e292df778)))))) (N 44688969 (N 44041427 (N 44039747 (N 44039688 (N 44039659 (L 0xf11a9c57be66) (nl 44039660 0x11e194fbe66 0x2c32986dfe6e)) (N 44039717 (nl 44039716 0x11ccc4fbe66 0x21acc4fbe66) (nl 44039746 0x11a594fbe66 0x11c9c4fbe66))) (N 44040587 (N 44039776 (L 0x1042a3555fe6e) (nl 44040500 0x142a394dfe6e 0x11e198fbe66)) (N 44041340 (nl 44040616 0x191c98cfbe78 0x191a98cfbe78) (nl 44041341 0x21e158fbe66 0x11c94cfbe66)))) (N 44688909 (N 44688671 (N 44041428 (L 0x1a1c94cfbe78) (nl 44687946 0x191c94cfbe78 0xa91a699ebd78)) (N 44688793 (nl 44688791 0x192ac87ebd78 0x311ac8bebd78) (nl 44688907 0x192ac87ebd78 0x311aa8bebd78))) (N 44688938 (N 44688911 (L 0x311aa8bebd78) (nl 44688912 0x11a98de7d66 0x5c9434bb97fc)) (N 44688967 (nl 44688940 0x1645c5e9de6 0x11c5e1addec) (nl 44688968 0x192ac87ebd78 0x21a5e1addec))))) (N 44689719 (N 44689637 (N 44689629 (N 44688970 (L 0x11ac8de7d66) (nl 44689483 0x5c9238bb97fc 0x312ac87ebd78)) (N 44689632 (nl 44689631 0x191ac8bebd78 0x191ac8bebd78) (nl 44689636 0x311ac8debd78 0x11ac8bebd66))) (N 44689665 (N 44689661 (L 0x5c35147b97fc) (nl 44689663 0x311a98debd78 0x311a98debd78)) (N 44689692 (nl 44689666 0x11aa8be7d66 0x5c94547b97fc) (nl 44689694 0x1646c3e9de6 0x1546c9e9de5)))) (N 44690473 (N 44689722 (N 44689720 (L 0x311ac8debd78) (nl 44689721 0x2626c3e9de6 0x196238bebd78)) (N 44689724 (nl 44689723 0x2526c9e9de5 0x11ac8bebd66) (nl 44690469 0x5c92587b97fc 0x192ac87ebd78))) (N 44690478 (N 44690475 (L 0x491b18dbb778) (nl 44690477 0x12ac87ebd66 0x491b18dbb778)) (N 44690533 (nl 44690504 0x5c35147b97fc 0x12aa87e7d66) (nl 44690560 0x1646c5e9de5 0x14a687e7d66))))))) (N 44699001 (N 44697201 (N 44692184 (N 44692151 (N 44691318 (N 44690562 (L 0x2626c5e9de5) (nl 44691316 0x12ac87ebd66 0x12ac87ebd66)) (N 44691401 (nl 44691345 0x11ac8bebd66 0x12aa87e7d66) (nl 44691403 0x14a687e7d66 0x12ac87ebd66))) (N 44692157 (N 44692155 (L 0x192cc47ebd78) (nl 44692156 0x311cc4debd78 0xf12ac87ebd66)) (N 44692159 (nl 44692158 0x12cc47ebd66 0xf11ac8bebd66) (nl 44692160 0x11cc4bebd66 0x5c35147b97fc)))) (N 44692244 (N 44692213 (N 44692185 (L 0x194c34debd78) (nl 44692186 0xf12aa87e7d66 0x12ca47e7d66)) (N 44692242 (nl 44692215 0x14c647e7d66 0x12cc47ebd66) (nl 44692243 0x24a647e7d66 0x22ac47ebd66))) (N 44693834 (N 44692996 (L 0x162647eade5) (nl 44692998 0x311a599ebd78 0x311a599ebd78)) (N 44694674 (nl 44693836 0x191a599ebd78 0x191a599ebd78) (nl 44696356 0x494b18d9f778 0x494d14d9f778))))) (N 44697378 (N 44697289 (N 44697230 (N 44697205 (L 0x311a599ebd78) (nl 44697206 0x191a599ebd78 0xd435147b97fc)) (N 44697261 (nl 44697232 0xa94a38debd78 0x192a399ebd78) (nl 44697288 0x14c6c9e9de6 0x311a599ebd78))) (N 44697319 (N 44697290 (L 0x24a6c9e9de6) (nl 44697317 0x192a399ebd78 0xa91a98debd78)) (N 44697322 (nl 44697321 0x3132399ebd78 0x49323a3bb778) (nl 44697350 0x5c34363b97fc 0x11c5e1addec)))) (N 44698163 (N 44697408 (N 44697379 (L 0x21a5e1addec) (nl 44697380 0x11a599ebd66 0x5c323a3b97fc)) (N 44697438 (nl 44697437 0x1543c9e9de5 0x491a6a3bb778) (nl 44698160 0x5c323a3b97fc 0x3132393ebd78))) (N 44698218 (N 44698189 (L 0x5c9434bb97fc) (nl 44698191 0x1645c5e9de6 0x11c5e1addec)) (N 44698220 (nl 44698219 0x311a693ebd78 0x21a5e1addec) (nl 44698221 0x11a595e7d66 0x5c9238bb97fc)))))) (N 44714866 (N 44699900 (N 44699842 (N 44699061 (N 44699003 (L 0x3132399ebd78) (nl 44699059 0x11a98de7d66 0x192ac87ebd78)) (N 44699840 (nl 44699062 0x11a599ebd66 0x5c9238bb97fc) (nl 44699841 0xa91c94debd78 0x12132399ebd78))) (N 44699845 (N 44699843 (L 0x3134359ebd78) (nl 44699844 0xf11a98de7d66 0x11c94de7d66)) (N 44699873 (nl 44699871 0x5c9434bb97fc 0x192cc47ebd78) (nl 44699874 0x11c559ebd66 0x5c9434bb97fc)))) (N 44714025 (N 44713298 (N 44699901 (L 0x1962547eadf8) (nl 44699903 0x21a559ebd66 0x5c9234bba7fc)) (N 44713358 (nl 44713300 0x12a9c57bd66 0x11a9c97bd66) (nl 44713359 0x11a9c97bd66 0x741a55577d67))) (N 44714108 (N 44714052 (L 0x11acc37bd66) (nl 44714054 0x12aac37bd66 0x11aac977d66)) (N 44714113 (nl 44714112 0x14a6c37bd66 0x11aac977d66) (nl 44714864 0x8c1a55577d67 0x12acc56fd66))))) (N 44721594 (N 44716549 (N 44714951 (N 44714893 (L 0x11acc37bd66) (nl 44714949 0x12aac37bd66 0x14a6c37bd66)) (N 44716544 (nl 44715792 0x12aac37bd66 0x12aa8777d66) (nl 44716548 0x14e4477bd66 0x14e4477bd66))) (N 44716604 (N 44716573 (L 0x5c1a94d5f77c) (nl 44716575 0x14e24b7bd66 0x14e24b7bd66)) (N 44716632 (nl 44716631 0x12ca4777d66 0x30aa4b7bd66) (nl 44716633 0x22aa4777d66 0x12aa4777d66)))) (N 44722549 (N 44721710 (N 44721621 (L 0x11acc96fd66) (nl 44721677 0x12aac96fd66 0x14a6c96fd66)) (N 44721826 (nl 44721768 0x11a9c97bd66 0x11a9c97bd66) (nl 44721827 0x11a9c97bd66 0x5c1a6535f77c))) (N 44722610 (N 44722607 (nl 44722551 0x12a9c57bd66 0x11a9c577d66) (nl 44722609 0x12a9c57bd66 0x11acc577d66)) (N 44724229 (nl 44723450 0x141a5555fcee 0x11a59577d66) (nl 44724231 0x14e14d7bd66 0x12e1557bd66)))))))) (N 44748650 (N 44740181 (N 44738473 (N 44737746 (N 44737686 (N 44724290 (N 44724234 (L 0x11e1597bd66) (nl 44724262 0x141a94d5fcee 0x11c55577d66)) (N 44737569 (nl 44724291 0x21a55577d66 0x11a55577d66) (nl 44737685 0x14e48cefd66 0x14e18cfbd66))) (N 44737689 (N 44737687 (L 0xf12a9c57bd66) (nl 44737688 0x14e18cfbd66 0xf11a9c97bd66)) (N 44737718 (nl 44737690 0x14e18cfbd66 0x141a98cdfcee) (nl 44737719 0x11c9c8fbd66 0x1641a55577d67)))) (N 44738440 (N 44738407 (N 44737747 (L 0x21a9c8fbd66) (nl 44737748 0x11a98cf7d66 0x741a594f7d67)) (N 44738414 (nl 44738413 0x15648aefd66 0xf11acc37bd66) (nl 44738439 0x15648aefd66 0x14e28afbd66))) (N 44738443 (N 44738441 (L 0xf12aac37bd66) (nl 44738442 0x14e28afbd66 0xf11aac977d66)) (N 44738468 (nl 44738444 0x14e28afbd66 0x141aa8adfcee) (nl 44738472 0x14c6c2fbd66 0x11cac8f7d66))))) (N 44739282 (N 44739252 (N 44738501 (N 44738497 (L 0x17c1a55577d67) (nl 44738500 0x24a6c2fbd66 0x21aac8f7d66)) (N 44739247 (nl 44738502 0x11aa8af7d66 0x8c1a594f7d67) (nl 44739251 0x166486efd66 0x14e486fbd66))) (N 44739255 (N 44739253 (L 0xf12acc56fd66) (nl 44739254 0x14e486fbd66 0xf11acc37bd66)) (N 44739280 (nl 44739256 0x14e486fbd66 0x5c1a98cdf77c) (nl 44739281 0x14e286f7d66 0xf12aac37bd66)))) (N 44740096 (N 44739338 (N 44739309 (L 0x166286f7d66) (nl 44739311 0x14c6c2fbd66 0x12cac2fbd66)) (N 44739340 (nl 44739339 0x24a6c2fbd66 0x22aac2fbd66) (nl 44740092 0x12aa86f7d66 0x14e486fbd66))) (N 44740123 (N 44740097 (L 0x14e486fbd66) (nl 44740121 0x5c1a98cdf77c 0x14e28afbd66)) (N 44740179 (nl 44740152 0x14e28afbd66 0x12ca86f7d66) (nl 44740180 0x30aa8afbd66 0x22aa86f7d66)))))) (N 44746156 (N 44742612 (N 44740964 (N 44740937 (N 44740933 (L 0x12aa86f7d66) (nl 44740936 0x24e446fbd66 0x24e446fbd66)) (N 44740962 (nl 44740938 0x191cc4cfbd78 0x5c1c94cdf77c) (nl 44740963 0x24e24afbd66 0x24e24afbd66))) (N 44740993 (N 44740991 (L 0x12ca46f7d66) (nl 44740992 0x30ca4afbd66 0x22ca46f7d66)) (N 44741021 (nl 44741020 0x12ca46f7d66 0x24a646f7d66) (nl 44741774 0x22aa46f7d66 0x14e48cefd66)))) (N 44746037 (N 44745983 (N 44743452 (L 0x15648aefd66) (nl 44745982 0x166486efd66 0xf11acc96fd66)) (N 44746009 (nl 44746008 0x11e498efd66 0x194e28afbd78) (nl 44746010 0xf12aac96fd66 0x12e298efd66))) (N 44746098 (N 44746066 (L 0x14c6c8efd66) (nl 44746095 0x24a6c8efd66 0x311e298fbd78)) (N 44746100 (nl 44746099 0xf11a9c97bd66 0x11e198fbd66) (nl 44746128 0x5c32392df77c 0x11c9c8fbd66))))) (N 44746996 (N 44746938 (N 44746187 (N 44746157 (L 0x21a9c8fbd66) (nl 44746186 0x11a598efd66 0x11c9c8fbd66)) (N 44746936 (nl 44746216 0x14c1a6535f77c 0x5c1a692df77c) (nl 44746937 0x311e292fbd78 0xf12a9c57bd66))) (N 44746941 (N 44746939 (L 0x12e194fbd66) (nl 44746940 0xf11a9c577d66 0x11e194f7d66)) (N 44746969 (nl 44746967 0x2c36186bfcbe 0x12c9c4fbd66) (nl 44746970 0x11ccc4f7d66 0x1041a5555fcee)))) (N 44747810 (N 44747777 (N 44746997 (L 0x311a692fbd78) (nl 44746999 0x21acc4f7d66 0x141a594dfcee)) (N 44747781 (nl 44747779 0x14e18cfbd66 0x12e194fbd66) (nl 44747782 0x11e198fbd66 0x141a98cdfcee))) (N 44748619 (N 44747839 (nl 44747838 0x11c594f7d66 0x21a594f7d66) (nl 44748618 0x11a594f7d66 0x24e14cfbd66)) (N 44748621 (nl 44748620 0x22e154fbd66 0x3134358fbd78) (nl 44748623 0x21e158fbd66 0x141c94cdfcee))))))) (N 45455902 (N 45446563 (N 45444971 (N 45423856 (N 45420639 (N 44748651 (L 0x21c554f7d66) (nl 44748679 0x11c554f7d66 0x21a554f7d66)) (N 45422232 (nl 45421393 0x11a5e13ef6c 0x11a6e13ef6c) (nl 45423829 0x192a3e13ef78 0x11f04d3ef6c))) (N 45429890 (N 45423912 (L 0x12f0473ef6c) (nl 45429107 0x3826473ef6c 0x491a6e13ef78)) (N 45444966 (nl 45431514 0x11a5e13ef6c 0x11f04d3ef6c) (nl 45444970 0x311e2e0bef78 0x11f0c8bef6c)))) (N 45445753 (N 45445028 (N 45444999 (L 0x44323c2bef7c) (nl 45445027 0x11c5e0bef6c 0x21a5e0bef6c)) (N 45445724 (nl 45445720 0x11a5e0bef6c 0x311f0c8bef78) (nl 45445725 0x11f0c8bef6c 0x2c323c2bef7c))) (N 45446532 (N 45445781 (L 0x11c6e0bef6c) (nl 45445782 0x21a6e0bef6c 0x11a6e0bef6c)) (N 45446537 (nl 45446536 0x311e4e0bef78 0x11f0c4bef6c) (nl 45446561 0x2c1a5c4bef7c 0x311e1e0bef78))))) (N 45448301 (N 45447460 (N 45446620 (N 45446592 (L 0x12f0c4bef6c) (nl 45446619 0x192c3e0bef78 0x30a6e0bef6c)) (N 45447377 (nl 45446621 0x1a2a3e0bef78 0x192a3e0bef78) (nl 45447404 0x11f08cbef6c 0x12f086bef6c))) (N 45448243 (N 45448217 (L 0x382686bef6c) (nl 45448218 0x21f04cbef6c 0x11f04cbef6c)) (N 45448245 (nl 45448244 0x30f04cbef6c 0x22f046bef6c) (nl 45448272 0x12f046bef6c 0x384646bef6c)))) (N 45454221 (N 45453467 (N 45453289 (L 0x382646bef6c) (nl 45453380 0x311f0c8bef78 0x11f0c8bef6c)) (N 45454217 (nl 45453496 0x491c6e0bef78 0x491a6e0bef78) (nl 45454219 0x311e2e0bef78 0x12f0c4bef6c))) (N 45454278 (N 45454222 (L 0x11f0c4bef6c) (nl 45454250 0x44323c2bef7c 0x11c5e0bef6c)) (N 45455062 (nl 45454279 0x21a5e0bef6c 0x11a5e0bef6c) (nl 45455899 0x11f08cbef6c 0x30f04cbef6c)))))) (N 46154657 (N 46153034 (N 46152280 (N 46152250 (N 45455903 (L 0x21f04cbef6c) (nl 46152247 0x11f04cbef6c 0x321e2e0bdf78)) (N 46152252 (nl 46152251 0x21f0c8bdf6c 0x11f08cbdf6c) (nl 46152279 0x44343c2bdf7c 0x21c5e0bdf6c))) (N 46153004 (N 46152308 (L 0x11c5e0bdf6c) (nl 46153001 0x21a5e0bdf6c 0x321f0c8bdf78)) (N 46153006 (nl 46153005 0x21f0c8bdf6c 0x11f08abdf6c) (nl 46153033 0x2c343c2bdf7c 0x21c6e0bdf6c)))) (N 46153843 (N 46153816 (N 46153062 (L 0x11c6e0bdf6c) (nl 46153813 0x21a6e0bdf6c 0x321e4e0bdf78)) (N 46153818 (nl 46153817 0x21f0c4bdf6c 0x491f08cbdf78) (nl 46153842 0x2c1c5c4bdf7c 0x321e1e0bdf78))) (N 46153872 (N 46153844 (L 0x22f0c4bdf6c) (nl 46153871 0x12f086bdf6c 0x30c6e0bdf6c)) (N 46153900 (nl 46153873 0x1a2c3e0bdf78 0x192c3e0bdf78) (nl 46153901 0x321a5e0bdf78 0x1a2a3e0bdf78))))) (N 46160747 (N 46155498 (N 46154684 (N 46154658 (L 0x21f08cbdf6c) (nl 46154683 0x11f08cbdf6c 0x30f08cbdf6c)) (N 46154712 (nl 46154685 0x22f086bdf6c 0x12f086bdf6c) (nl 46154741 0x384686bdf6c 0x382686bdf6c))) (N 46155553 (N 46155524 (L 0x21f04cbdf6c) (nl 46155525 0x321f04cbdf78 0x22f046bdf6c)) (N 46160660 (nl 46160570 0x384646bdf6c 0x321f0c8bdf78) (nl 46160661 0x21f0c8bdf6c 0x191f08abdf78)))) (N 46161530 (N 46161499 (N 46160748 (L 0x4a1c6e0bdf78) (nl 46161498 0x491c6e0bdf78 0x321e2e0bdf78)) (N 46161501 (nl 46161500 0x22f0c4bdf6c 0x192f086bdf78) (nl 46161503 0x21f0c4bdf6c 0x44343c2bdf7c))) (N 46162342 (N 46161559 (nl 46161531 0x21c5e0bdf6c 0x11c5e0bdf6c) (nl 46162339 0x21a5e0bdf6c 0x30f08cbdf6c)) (N 46163180 (nl 46162343 0x21f08cbdf6c 0x11f08cbdf6c) (nl 46163183 0x321e24abdf78 0x21f04cbdf6c)))))))))

set_option maxRecDepth 200000 in
private def wTree4 : WTree := N 66668532 (N 65199248 (N 64497617 (N 64472711 (N 63793063 (N 63773000 (N 63766791 (N 63762584 (N 63761736 (N 63760061 (L 0x3314947f1ef8) (nl 63760268 0x14a38df3e78 0x11a98df3e78)) (N 63762548 (nl 63761747 0x11aa8bf3e78 0x11aa8bf3e78) (nl 63762559 0x31526a3bbe78 0x191aca5f3766))) (N 63765952 (N 63762642 (nl 63762586 0x311aaa3bbe78 0x12aa87f3e78) (nl 63764266 0x14a687f3e78 0x14c34df3e78)) (N 63766271 (nl 63766242 0x191aaa9f3766 0x1543c9f1f78) (nl 63766789 0x191aaa9f3766 0x491a699ebe78)))) (N 63767054 (N 63766996 (N 63766847 (L 0x12a395f3e78) (nl 63766992 0x14a687f3e78 0x311a9a5bbe78)) (N 63767025 (nl 63766997 0x191a9a5f3766 0x442c3c4bfe3d) (nl 63767053 0x1545c5f1f78 0x2525c5f1f78))) (N 63770356 (N 63768677 (nl 63767837 0x11a595f3e78 0x11a98df3e78) (nl 63768678 0xf11a98df3e78 0x11c94df3e78)) (N 63772970 (nl 63772883 0x311aaa3bbe78 0x318a395bbe78) (nl 63772999 0x1543c3f1f78 0x191aaa3f3766))))) (N 63788626 (N 63786096 (N 63774681 (N 63773840 (L 0x2c323a3f372f) (nl 63774652 0x191aaa9f3766 0x191ca69f3766)) (N 63784653 (nl 63784421 0x15234bf2f78 0x311ac8debe78) (nl 63784655 0x311a98debe78 0x192a9a5eb766))) (N 63786190 (N 63786132 (nl 63786107 0x11ac8bebe78 0x11ac8bebe78) (nl 63786134 0x311aa8bebe78 0x192aaa3eb766)) (N 63786944 (nl 63786936 0x194a6a3eb766 0x12ac87ebe78) (nl 63786946 0x494b28dbbe78 0x12ac87ebe78)))) (N 63790573 (N 63790395 (N 63790337 (nl 63790312 0x194d447eb766 0x11a599ebe78) (nl 63790339 0x491aca5bbe78 0x12a399ebe78)) (N 63790544 (nl 63790540 0x194a6a9eb5e6 0x491a9a5bbe78) (nl 63790545 0x191a9a9eb766 0x5c2c3c4bfe3d))) (N 63791383 (N 63790602 (nl 63790601 0x1545c9e9f78 0x2525c9e9f78) (nl 63791381 0x11a599ebe78 0x911a98dbbe78)) (N 63791441 (nl 63791412 0x192a9a5eb766 0x1645c5e9f78) (nl 63792224 0x192a9a5eb766 0x192b195eb766)))))) (N 63841841 (N 63814933 (N 63797273 (N 63793904 (N 63793064 (L 0x194d14deb766) (nl 63793065 0x1092b195eb766 0x192d155eb766)) (N 63797270 (nl 63797268 0x491aaa3bbe78 0x3314947e9ef8) (nl 63797272 0x312a395ebe78 0x492a395bbe78))) (N 63797331 (N 63797329 (nl 63797301 0x5c36186bfe3d 0x11c5e1adf78) (nl 63797330 0x21a5e1adf78 0x191aca3eb766)) (N 63799011 (nl 63798171 0x5c323c33fe3d 0x11a599ebe78) (nl 63799012 0x21a559ebe78 0x11ac4beaf78)))) (N 63835722 (N 63821661 (N 63815772 (L 0x11a9c97be78) (nl 63817452 0x12a9c57be78 0x14e14d7be78)) (N 63833431 (nl 63821719 0x191a9e15f76c 0x11acc37be78) (nl 63834910 0x14e18cfbe78 0x14e28afbe78))) (N 63840159 (N 63839321 (nl 63839115 0x14e486fbe78 0x14e28afbe78) (nl 63839322 0xf11a9c97be78 0x11e198fbe78)) (N 63840161 (nl 63840160 0x311e194fbe78 0xf12a9c57be78) (nl 63841000 0x12e194fbe78 0x14e18cfbe78))))) (N 64469811 (N 63846108 (N 63846050 (N 63846046 (L 0x24e14cfbe78) (nl 63846049 0x311e194fbe78 0x1091a9e15f76c)) (N 63846079 (nl 63846051 0x191f092df76c 0x4436186bfe3d) (nl 63846107 0x11ccc2fbe78 0x21acc2fbe78))) (N 64467665 (N 64467462 (nl 64467339 0x311a594fbe78 0x15238bf3e78) (nl 64467636 0x11aa8bf3e78 0x1543c9f1ef8)) (N 64468187 (nl 64468176 0x11a98df3e78 0x11a98df3e78) (nl 64469800 0x11a98df3e78 0x4932c87ebd78)))) (N 64469926 (N 64469869 (N 64469864 (nl 64469862 0x311aca59f778 0x492ac87ebd78) (nl 64469865 0x132987f3e78 0x311aaa39f778)) (N 64469898 (nl 64469870 0x311aaa39f778 0x2c2e287f1eaf) (nl 64469920 0x11c6e1b5ef8 0x152587f3e78))) (N 64471550 (N 64470710 (nl 64469927 0x21a6e1b5ef8 0x14a687f3e78) (nl 64471544 0x11a98df3e78 0x15434bf3e78)) (N 64472392 (nl 64471551 0xf11a98df3e78 0x11c94df3e78) (nl 64472682 0x311aaa99f778 0x1543c9f1ef8))))))) (N 64493446 (N 64482803 (N 64475234 (N 64474219 (N 64474125 (N 64474067 (L 0x491a699ebd78) (nl 64474069 0x794a3a59f778 0x132393f3e78)) (N 64474190 (nl 64474186 0x152587f3e78 0x311a9a59f778) (nl 64474191 0x311a9a59f778 0x2c2c3c5f1eaf))) (N 64474364 (N 64474248 (nl 64474247 0x1546c3f1ef8 0x2526c3f1ef8) (nl 64474277 0x11a693f3e78 0x4932399ebd78)) (N 64474394 (nl 64474393 0x1543c3f1ef8 0x491a699ebd78) (nl 64475031 0x2c2a3c5f2eaf 0x11aa8bf3e78)))) (N 64477728 (N 64476046 (N 64475871 (L 0x11a98df3e78) (nl 64475872 0xf11aa8bf3e78 0x11ca4bf3e78)) (N 64477550 (nl 64476075 0x11c94df3e78 0x15234bf2ef8) (nl 64477641 0x491a599ebd78 0x4932399ebd78))) (N 64479410 (N 64477758 (nl 64477757 0x14c3c5f1ef8 0x491a699ebd78) (nl 64478598 0x2c323c3f2eaf 0x191a98df3e66)) (N 64480251 (nl 64479439 0x191c94df3e66 0x14a34df2ef8) (nl 64480280 0x1543c3f1ef8 0x491a595ebd78))))) (N 64491996 (N 64491847 (N 64491673 (N 64482804 (L 0x491a699ebd78) (nl 64483645 0x2c33187f36af 0x2c33147f36cf)) (N 64491727 (nl 64491699 0x14a687ebe78 0x152587ebe78) (nl 64491822 0x16238debe78 0x11ac8debe78))) (N 64491938 (N 64491905 (nl 64491849 0x194a38debe66 0x12aa87ebe78) (nl 64491934 0x14a687ebe78 0x311aaa9eb778)) (N 64491967 (nl 64491939 0x11a98debe78 0x2c1e18de9eaf) (nl 64491995 0x1545c9e9ef8 0x2525c9e9ef8)))) (N 64492630 (N 64492536 (N 64492054 (nl 64492025 0x11ac8debe78 0x1543c9e9ef8) (nl 64492055 0x11a98debe78 0x2c2a3c5eaeaf)) (N 64492572 (nl 64492547 0x11ac8debe78 0x11ac8debe78) (nl 64492574 0x14a38debe78 0x192aa87ebe66))) (N 64493412 (N 64493359 (nl 64493348 0x14a38debe78 0x11ac8bebe78) (nl 64493410 0x11ac8bebe78 0x15238bebe78)) (N 64493417 (nl 64493413 0x191aa8bebe66 0x314b28deb778) (nl 64493418 0x11aa8bebe78 0x2c1e28be9eaf)))))) (N 64495157 (N 64494258 (N 64494222 (N 64493475 (N 64493468 (L 0x11c6e1adef8) (nl 64493474 0x15238bebe78 0x21a6e1adef8)) (N 64494196 (nl 64494188 0x15238bebe78 0x12ac87ebe78) (nl 64494198 0x14a687ebe78 0x12ac87ebe78))) (N 64494230 (N 64494225 (nl 64494224 0x152587ebe78 0x132c87ebe78) (nl 64494229 0x311aca5eb778 0x311aca5eb778)) (N 64494254 (nl 64494250 0x442e287e97bd 0x192aa87ebe66) (nl 64494256 0x311aaa3eb778 0x12aa87ebe78)))) (N 64494314 (N 64494287 (N 64494259 (L 0x311aaa3eb778) (nl 64494285 0x2c2e287e9eaf 0x12c3e1adef8)) (N 64494312 (nl 64494308 0x11c6e1adef8 0x162687ebe78) (nl 64494313 0x14a687ebe78 0x22a3e1adef8))) (N 64495070 (N 64494316 (nl 64494315 0x162687ebe78 0x21a6e1adef8) (nl 64494317 0x14a687ebe78 0x2c1a6c3eaeaf)) (N 64495099 (nl 64495097 0x11ac8debe78 0x12aa87ebe78) (nl 64495153 0x11a98debe78 0x14a38debe78))))) (N 64495970 (N 64495936 (N 64495904 (N 64495158 (L 0x14a38debe78) (nl 64495878 0x2c8a687eb6af 0x14c647ebe78)) (N 64495911 (nl 64495910 0x154547ebe78 0xf11ac8debe78) (nl 64495932 0x11cc4debe78 0x16434debe78))) (N 64495940 (N 64495938 (nl 64495937 0x14c34debe78 0xf12aa87ebe78) (nl 64495939 0x12ca47ebe78 0xf11a98debe78)) (N 64495965 (nl 64495941 0x11c94debe78 0x2c2e247eaeaf) (nl 64495969 0x14c34debe78 0x14c34debe78)))) (N 64496835 (N 64495999 (N 64495997 (nl 64495994 0x2c8c647eb6af 0x24a34debe78) (nl 64495998 0x24a34debe78 0x152547eaef8)) (N 64496777 (nl 64496752 0x2c8a647eb6cf 0x11a599ebe78) (nl 64496779 0x14a38debe78 0x12a399ebe78))) (N 64497013 (N 64496984 (nl 64496980 0x14a38debe78 0x311aaa9eb778) (nl 64496985 0x11a98debe78 0x2c1e18de9eaf)) (N 64497042 (nl 64497041 0x1545c9e9ef8 0x2525c9e9ef8) (nl 64497615 0x11a599ebe78 0x15238bebe78)))))))) (N 64524012 (N 64501305 (N 64498725 (N 64498550 (N 64497796 (N 64497738 (N 64497673 (L 0x132399ebe78) (nl 64497734 0x15238bebe78 0x311b199eb778)) (N 64497767 (nl 64497739 0x11aa8bebe78 0x441e18de97bd) (nl 64497795 0x1546c9e9ef8 0x2526c9e9ef8))) (N 64497942 (N 64497912 (nl 64497825 0x11a699ebe78 0x3192399eb778) (nl 64497941 0x1543c9e9ef8 0x311b299eb778)) (N 64498513 (nl 64498455 0x442a3c5ea7bd 0x312aaa5eb778) (nl 64498546 0x162687ebe78 0x311aca5eb778)))) (N 64498635 (N 64498577 (N 64498551 (L 0x191a595ebe66) (nl 64498575 0x2c1c5c5e9eaf 0x311a9a5eb778)) (N 64498633 (nl 64498606 0x12aa87ebe78 0x1646c5e9ef8) (nl 64498634 0x14a687ebe78 0x2626c5e9ef8))) (N 64498667 (N 64498664 (nl 64498662 0x192a395ebe66 0x311a9a5eb778) (nl 64498666 0x312aaa5eb778 0x311a9a5eb778)) (N 64498723 (nl 64498695 0x442c3c5e97bd 0x1545c5e9ef8) (nl 64498724 0x2525c5e9ef8 0x11a595ebe78))))) (N 64500259 (N 64499507 (N 64498783 (N 64498753 (L 0x2c1a5c5eaeaf) (nl 64498782 0x1543c3e9ef8 0x311a9a5eb778)) (N 64499418 (nl 64499391 0x2c2a3c5eaeaf 0x11ac8debe78) (nl 64499474 0x12aa87ebe78 0x14a687ebe78))) (N 64500231 (N 64499623 (nl 64499565 0x11a98debe78 0x11ac8debe78) (nl 64499624 0x11a98debe78 0x2c8a38deb6af)) (N 64500257 (nl 64500232 0xf11ac8debe78 0x11cc4debe78) (nl 64500258 0x194c34debe66 0xf12aa87ebe78)))) (N 64500405 (N 64500347 (N 64500315 (nl 64500286 0x12ca47ebe78 0x14c647ebe78) (nl 64500344 0x24a647ebe78 0x311ca69eb778)) (N 64500349 (nl 64500348 0xf11a98debe78 0x11c94debe78) (nl 64500377 0x2c1e14deaeaf 0x11cc4debe78))) (N 64500465 (N 64500435 (nl 64500406 0x21ac4debe78 0x152547eaef8) (nl 64500436 0x11c94debe78 0x2c8c34deb6af)) (N 64501189 (nl 64501098 0x2c8a34deb6cf 0x311b199eb778) (nl 64501276 0x3192399eb778 0x1543c9e9ef8)))))) (N 64506323 (N 64503713 (N 64502087 (N 64502028 (N 64501306 (L 0x311b299eb778) (nl 64502026 0x2c323c3eaeaf 0x311aaa3eb778)) (N 64502031 (nl 64502030 0x3132aa3eb778 0x311aaa3eb778) (nl 64502059 0x2c36187e9eaf 0x11c5e1adef8))) (N 64502929 (N 64502089 (nl 64502088 0x21a5e1adef8 0x11a595ebe78) (nl 64502871 0x2c1a5c5eaeaf 0x11a98debe78)) (N 64503711 (nl 64503708 0x11a599ebe78 0x311ca69eb778) (nl 64503712 0xf11a98debe78 0x11c94debe78)))) (N 64504610 (N 64503770 (N 64503741 (L 0x2c36147eaeaf) (nl 64503769 0x11c559ebe78 0x21a559ebe78)) (N 64504554 (nl 64504553 0x11ac4deaef8 0x318a395eb778) (nl 64504582 0x4436187e97bd 0x11c5e1adef8))) (N 64504670 (N 64504640 (nl 64504611 0x21a5e1adef8 0x318a695eb778) (nl 64504669 0x1543c3e9ef8 0x311b195eb778)) (N 64505511 (nl 64505510 0x2c323c3eaeaf 0x314b28deb778) (nl 64506322 0x2c9238beb6af 0x314d24deb778))))) (N 64520325 (N 64517806 (N 64507193 (N 64506352 (L 0x2c9434beb6af) (nl 64507192 0x2c9234beb6cf 0x311a9a5eb778)) (N 64516443 (nl 64516327 0x2c33187eb6af 0x11a9c97be78) (nl 64516444 0x11aac97be78 0x14323c33fe3e))) (N 64518701 (N 64518645 (nl 64518618 0x11aac97be78 0x11acc57be78) (nl 64518647 0x12aac57be78 0x11a9c57be78)) (N 64518706 (nl 64518705 0x14a6c57be78 0x14a6c57be78) (nl 64519546 0x741a5555fe6e 0x14a38d7be78)))) (N 64522330 (N 64520386 (N 64520330 (nl 64520329 0x14e24d7be78 0x14e24d7be78) (nl 64520358 0x2c1aa4b5fe6e 0x14c34d7be78)) (N 64521373 (nl 64520387 0x24a34d7be78 0x14a34d7be78) (nl 64522127 0x11a9c97be78 0x11aac97be78))) (N 64523055 (N 64522966 (nl 64522939 0x11aac97be78 0x11acc57be78) (nl 64523022 0x12aac57be78 0x14a6c57be78)) (N 64523171 (nl 64523113 0x11a9c57be78 0x11acc57be78) (nl 64523172 0x11a9c57be78 0x2c2a3555fe6e))))))) (N 64546393 (N 64543007 (N 64531581 (N 64526477 (N 64524824 (N 64524646 (L 0x11a98d7be78) (nl 64524737 0x14e24d7be78 0x15614d7be78)) (N 64525694 (nl 64524853 0x11c94d7be78 0x11a94d7be78) (nl 64526419 0x11aac97be78 0x11a9c57be78))) (N 64529059 (N 64528942 (nl 64528101 0x11acc57be78 0x11e1597be78) (nl 64529058 0x492aac57bd78 0x11aac37be78)) (N 64530711 (nl 64529899 0x14323535fe6e 0x491a5957bd78) (nl 64530740 0x491c5557bd78 0x491a5557bd78)))) (N 64540833 (N 64540716 (N 64540625 (L 0x491a6997bd78) (nl 64540715 0x14e28cfbe78 0xf11a9c97be78)) (N 64540804 (nl 64540803 0x15618cfbe78 0x11cac8fbe78) (nl 64540832 0x14343c2bfe3e 0x11a98cfbe78))) (N 64542195 (N 64542188 (nl 64541350 0x14323c2bfe5e 0x14e28cfbe78) (nl 64542194 0x15628afbe78 0xf11aac97be78)) (N 64543000 (nl 64542974 0x15628afbe78 0x14e486fbe78) (nl 64543006 0x156486fbe78 0xf11acc57be78))))) (N 64543873 (N 64543037 (N 64543033 (N 64543028 (L 0x156486fbe78) (nl 64543032 0x166286fbe78 0x14e286fbe78)) (N 64543035 (nl 64543034 0xf12aac57be78 0x166286fbe78) (nl 64543036 0xf11a9c57be78 0x14e286fbe78))) (N 64543090 (N 64543065 (nl 64543061 0x2c2aa86dfe6e 0x14c6c4fbe78) (nl 64543066 0x14c6c4fbe78 0x1641a5555fe6e)) (N 64543094 (nl 64543093 0x24a6c4fbe78 0x24a6c4fbe78) (nl 64543095 0x14a686fbe78 0x741a594dfe6e)))) (N 64544718 (N 64543934 (N 64543878 (nl 64543877 0x14e28cfbe78 0x14e28cfbe78) (nl 64543906 0x2c1aa8adfe6e 0x14c38cfbe78)) (N 64544714 (nl 64543935 0x24a38cfbe78 0x14a38cfbe78) (nl 64544717 0x24e24cfbe78 0x24e24cfbe78))) (N 64544775 (N 64544746 (nl 64544719 0x11c94cfbe78 0x2c1ca4adfe6e) (nl 64544747 0x24c34cfbe78 0x14c34cfbe78)) (N 64545761 (nl 64545555 0x24a34cfbe78 0x14e28cfbe78) (nl 64545762 0xf11a9c97be78 0x11e198fbe78)))))) (N 64549213 (N 64547444 (N 64547328 (N 64546690 (N 64546515 (L 0x15628afbe78) (nl 64546516 0xf11aac97be78 0x11e298fbe78)) (N 64547233 (nl 64546719 0x11cac8fbe78 0x491a594fbd78) (nl 64547327 0x166286fbe78 0xf11acc57be78))) (N 64547382 (N 64547354 (nl 64547353 0x11e494fbe78 0x14e286fbe78) (nl 64547355 0xf12aac57be78 0x12e294fbe78)) (N 64547440 (nl 64547411 0x14c6c4fbe78 0x24a6c4fbe78) (nl 64547443 0x311e194df778 0xf11a9c57be78)))) (N 64548194 (N 64547502 (N 64547473 (nl 64547445 0x11e194fbe78 0x1432986dfe6e) (nl 64547501 0x11ccc4fbe78 0x21acc4fbe78)) (N 64547532 (nl 64547531 0x11a594fbe78 0x11c9c4fbe78) (nl 64547561 0x11c2a3555fe6e 0x2c2a394dfe6e))) (N 64549035 (N 64548372 (nl 64548285 0x14e28cfbe78 0x15618cfbe78) (nl 64548401 0x11c98cfbe78 0x11a98cfbe78)) (N 64549126 (nl 64549125 0x24e24cfbe78 0x25614cfbe78) (nl 64549212 0x11c94cfbe78 0x21c94cfbe78))))) (N 64553418 (N 64550837 (N 64550804 (N 64550054 (L 0x11c94cfbe78) (nl 64550083 0x11cac8fbe78 0x491a692fbd78)) (N 64550808 (nl 64550807 0x311e292df778 0xf11a9c57be78) (nl 64550809 0x11e194fbe78 0x2c32986dfe6e))) (N 64552489 (N 64550866 (nl 64550865 0x11ccc4fbe78 0x21acc4fbe78) (nl 64551649 0x11a594fbe78 0x11e198fbe78)) (N 64553330 (nl 64552490 0x21e158fbe78 0x11c94cfbe78) (nl 64553331 0x1392aac57bd78 0x492e294fbd78)))) (N 65198979 (N 64554288 (N 64553448 (nl 64553419 0x11cac2fbe78 0x104323535fe6e) (nl 64554259 0x1432392dfe6e 0x491c594fbd78)) (N 64555100 (nl 64555099 0x491a594fbd78 0x4a1c554fbd78) (nl 64555941 0x491c554fbd78 0x491c698fbd78))) (N 65199217 (N 65199101 (nl 65199099 0x162587ebd78 0x311ac8debd78) (nl 65199215 0x12ac87ebd78 0x311a98debd78)) (N 65199220 (nl 65199219 0x311a98debd78 0x11a98debd78) (nl 65199246 0x5c8c34db97fc 0x1645c5e9df8))))))))) (N 65249477 (N 65208466 (N 65204031 (N 65201502 (N 65200670 (N 65199826 (N 65199277 (N 65199275 (L 0x1545c9e9df8) (nl 65199276 0x12ac87ebd78 0x2525c9e9df8)) (N 65199816 (nl 65199278 0x11ac8debd78 0x5c8a38db97fc) (nl 65199824 0x791a699ebd78 0x311ac8bebd78))) (N 65200662 (N 65200636 (nl 65200628 0x192ac87ebd66 0x3132c87ebd78) (nl 65200638 0x311ac8debd78 0x311ac8debd78)) (N 65200665 (nl 65200664 0x191ac8bebd66 0x191ac8bebd66) (nl 65200669 0x311ac8debd78 0x11ac8bebd78)))) (N 65200727 (N 65200696 (N 65200690 (L 0x5c2d247b97fc) (nl 65200694 0x16238bebd78 0x311aa8bebd78)) (N 65200699 (nl 65200698 0x311aa8bebd78 0x11aa8bebd78) (nl 65200725 0x5c8c647b97fc 0x12c3e1addf8))) (N 65200754 (N 65200752 (nl 65200748 0x11c5e1addf8 0x16238bebd78) (nl 65200753 0x311ac8debd78 0x22a3e1addf8)) (N 65200756 (nl 65200755 0x16238bebd78 0x21a5e1addf8) (nl 65200757 0x15238bebd78 0x5c8a687b97fc))))) (N 65203184 (N 65201593 (N 65201510 (N 65201506 (L 0x162587ebd78) (nl 65201508 0x491b28bbb778 0x12ac87ebd78)) (N 65201537 (nl 65201511 0x491b28bbb778 0x5c2d247b97fc) (nl 65201566 0x12aa87ebd78 0x12c3e1addf8))) (N 65202351 (N 65201595 (nl 65201594 0x14a687ebd78 0x22a3e1addf8) (nl 65202349 0x162687ebd78 0x12ac87ebd78)) (N 65202434 (nl 65202378 0x11ac8debd78 0x12aa87ebd78) (nl 65202436 0x14a38debd78 0x16238debd78)))) (N 65203218 (N 65203191 (N 65203189 (nl 65203188 0x164547ebd78 0x311cc4debd78) (nl 65203190 0xf12ac87ebd78 0x12cc47ebd78)) (N 65203193 (nl 65203192 0xf11ac8debd78 0x11cc4debd78) (nl 65203217 0x5c2d247b97fc 0x14c34debd78))) (N 65203275 (N 65203246 (nl 65203219 0xf12aa87ebd78 0x12ca47ebd78) (nl 65203248 0x14c34debd78 0x16434debd78)) (N 65203277 (nl 65203276 0x24a34debd78 0x26234debd78) (nl 65204029 0x162647eadf8 0x311a699ebd78)))))) (N 65205829 (N 65205073 (N 65204895 (N 65204292 (N 65204261 (L 0x311a699ebd78) (nl 65204263 0x791aa8bebd78 0x3132399ebd78)) (N 65204867 (nl 65204321 0x1645c5e9df8 0x311a699ebd78) (nl 65204869 0x492aaa59f778 0x492aaa59f778))) (N 65204991 (N 65204986 (nl 65204953 0x16238bebd78 0x16238bebd78) (nl 65204990 0x311a599ebd78 0x11ac8bebd78)) (N 65205017 (nl 65205015 0xa435147b97fc 0x311a98debd78) (nl 65205046 0x192a399ebd66 0x1646c3e9df8)))) (N 65205135 (N 65205102 (N 65205074 (L 0x311a599ebd78) (nl 65205075 0x2626c3e9df8 0x192a399ebd66)) (N 65205106 (nl 65205104 0x791a98debd78 0x3132399ebd78) (nl 65205107 0x492a3a5bb778 0x5c2c365b97fc))) (N 65205193 (N 65205164 (nl 65205163 0x1545c9e9df8 0x2525c9e9df8) (nl 65205165 0x11a599ebd78 0x5c2a3a5b97fc)) (N 65205223 (nl 65205222 0x1543c9e9df8 0x491a5a5bb778) (nl 65205827 0x5c2a3a5b97fc 0x311a595ebd78))))) (N 65207509 (N 65206005 (N 65205974 (N 65205945 (L 0x12ac87ebd78) (nl 65205948 0x312a395ebd78 0x5c8c34db97fc)) (N 65206003 (nl 65205976 0x1645c5e9df8 0x1545c5e9df8) (nl 65206004 0x311a595ebd78 0x2525c5e9df8))) (N 65206788 (N 65206670 (nl 65206006 0x11a595ebd78 0x5c8a38db97fc) (nl 65206786 0x12ac87ebd78 0x3132399ebd78)) (N 65206846 (nl 65206844 0x11a98debd78 0x12ac87ebd78) (nl 65206847 0x11ac8debd78 0x5c8a38db97fc)))) (N 65207630 (N 65207626 (N 65207511 (nl 65207510 0x311c559ebd78 0xf12ac87ebd78) (nl 65207625 0x12cc47ebd78 0x791c94debd78)) (N 65207628 (nl 65207627 0x12132399ebd78 0x3134359ebd78) (nl 65207629 0xf11a98debd78 0x11c94debd78))) (N 65207685 (N 65207658 (nl 65207656 0x5c8c34db97fc 0x12cc47ebd78) (nl 65207659 0x11cc4debd78 0x5c8c34db97fc)) (N 65207688 (nl 65207686 0x162547eadf8 0x21ac4debd78) (nl 65208350 0x5c8a34dba7fc 0x311a599ebd78))))))) (N 65229379 (N 65212792 (N 65210991 (N 65208529 (N 65208471 (N 65208468 (L 0xa91a98debd74) (nl 65208470 0x3132399ebd78 0x49323a3bb778)) (N 65208527 (nl 65208499 0x5c34363b97fc 0x11c5e1addf8) (nl 65208528 0x21a5e1addf8 0x11a599ebd78))) (N 65210150 (N 65209338 (nl 65209309 0x5c323a3b97fc 0x3132393ebd78) (nl 65209367 0x1645c5e9df8 0x311a693ebd78)) (N 65210989 (nl 65210208 0x3132399ebd78 0x192ac87ebd66) (nl 65210990 0xa91c94debd74 0x12132399ebd78)))) (N 65211890 (N 65211832 (N 65211020 (L 0x3134359ebd78) (nl 65211049 0x192cc47ebd66 0x1962547eade6)) (N 65211861 (nl 65211835 0x312a395ebd78 0xec94547b97f9) (nl 65211863 0x1645c3e9df8 0x11c5e1addf8))) (N 65211951 (N 65211892 (nl 65211891 0x311a595ebd78 0x21a5e1addf8) (nl 65211893 0x311a595ebd78 0x5c33187b97fc)) (N 65212734 (nl 65212733 0x5c92587b97fc 0x11a599ebd78) (nl 65212791 0x5c33187b97fc 0x311a98debd78))))) (N 65225897 (N 65223666 (N 65213603 (N 65213573 (L 0x5c92587b97fc) (nl 65213575 0x21a559ebd78 0x5c33147ba7fc)) (N 65223606 (nl 65213604 0x311c94debd78 0x5c94547b97fc) (nl 65223608 0x12a9c97bd78 0x11a9c97bd78))) (N 65225087 (N 65225058 (nl 65223667 0x11acc97bd78 0x141a5c53fcbe) (nl 65225085 0x11acc97bd78 0x12aac97bd78)) (N 65225145 (nl 65225141 0x11aac97bd78 0x14a6c97bd78) (nl 65225146 0x1526c97bd78 0xa41a5555f77c)))) (N 65227582 (N 65225984 (N 65225926 (nl 65225899 0x12acc57bd78 0x11acc57bd78) (nl 65225982 0x12aac57bd78 0x14a6c57bd78)) (N 65227577 (nl 65226825 0x1626c57bd78 0x16238d7bd78) (nl 65227581 0x14e44d7bd78 0x15644d7bd78))) (N 65227664 (N 65227608 (nl 65227606 0x5c1aa4b5f77c 0x14e24d7bd78) (nl 65227637 0x16624d7bd78 0x16434d7bd78)) (N 65227666 (nl 65227665 0x34234d7bd78 0x26234d7bd78) (nl 65228652 0x16234d7bd78 0x12a9c97bd78)))))) (N 65236282 (N 65232014 (N 65230218 (N 65229495 (N 65229406 (L 0x11acc97bd78) (nl 65229462 0x12aac97bd78 0x14a6c97bd78)) (N 65229611 (nl 65229553 0x11a9c97bd78 0x11acc97bd78) (nl 65229612 0x11aac97bd78 0x5c1a5555f77c))) (N 65230394 (N 65230336 (nl 65230334 0x12acc57bd78 0x12a9c57bd78) (nl 65230392 0x11a9c57bd78 0x12acc57bd78)) (N 65231235 (nl 65230395 0x11acc57bd78 0x2c1a5555fcee) (nl 65231898 0x11ac8d7bd78 0x14e44d7bd78)))) (N 65232917 (N 65232047 (N 65232018 (nl 65232016 0x14e14d7bd78 0x16614d7bd78) (nl 65232019 0x15614d7bd78 0x2c1a94d5fcee)) (N 65232076 (nl 65232075 0x11cc4d7bd78 0x21ac4d7bd78) (nl 65232859 0x11ac4d7bd78 0x11a9c97bd78))) (N 65235380 (N 65233756 (nl 65233698 0x11acc97bd78 0x12a9c57bd78) (nl 65235378 0x12acc57bd78 0x14e14d7bd78)) (N 65236223 (nl 65236221 0x12e1597bd78 0x312aac57bd78) (nl 65236281 0x311a9c57bd78 0x11acc37bd78))))) (N 65248026 (N 65237992 (N 65237122 (N 65236339 (L 0x44323c33fd3d) (nl 65236340 0x11aac37bd78 0x14323c33fcbe)) (N 65237962 (nl 65237180 0x11a5997bd78 0x311a98d7bd78) (nl 65237963 0x21a5597bd78 0x11a5597bd78))) (N 65247995 (N 65247993 (nl 65247877 0x311c94d7bd78 0x14e48cfbd78) (nl 65247994 0x14e18cfbd78 0xf12a9c97bd78)) (N 65247997 (nl 65247996 0x16618cfbd78 0xf11a9c97bd78) (nl 65247998 0x15618cfbd78 0x2c1a98cdfcee)))) (N 65249446 (N 65248056 (N 65248054 (nl 65248027 0x11ccc8fbd78 0x141c5c4bfcbe) (nl 65248055 0x21acc8fbd78 0x11ac8cfbd78)) (N 65249414 (nl 65248602 0x141a5c4bfcde 0x14e48cfbd78) (nl 65249440 0x14e48afbd78 0x15648afbd78))) (N 65249473 (N 65249468 (nl 65249447 0xf11acc97bd78 0x15648afbd78) (nl 65249472 0x16628afbd78 0x14e28afbd78)) (N 65249475 (nl 65249474 0xf12aac97bd78 0x16628afbd78) (nl 65249476 0xf11aac97bd78 0x15628afbd78)))))))) (N 65260641 (N 65253913 (N 65251213 (N 65250313 (N 65249535 (N 65249506 (N 65249501 (L 0x2c1aa8adfcee) (nl 65249505 0x14c6c8fbd78 0x1546c8fbd78)) (N 65249533 (nl 65249530 0x1941a5555f77c 0x24a6c8fbd78) (nl 65249534 0x2526c8fbd78 0x15238afbd78))) (N 65250286 (N 65250284 (nl 65250280 0xa41a594df77c 0x166486fbd78) (nl 65250285 0x14e486fbd78 0xf12acc57bd78)) (N 65250288 (nl 65250287 0x166486fbd78 0xf11acc57bd78) (nl 65250289 0x156486fbd78 0x5c1aa8adf77c)))) (N 65250373 (N 65250342 (N 65250314 (L 0x14e286fbd78) (nl 65250315 0xf12aac57bd78 0x166286fbd78)) (N 65250371 (nl 65250344 0x14c6c4fbd78 0x1646c4fbd78) (nl 65250372 0x24a6c4fbd78 0x2626c4fbd78))) (N 65251154 (N 65251129 (nl 65251125 0x162686fbd78 0x14e48cfbd78) (nl 65251130 0x15648cfbd78 0x5c1aa8adf77c)) (N 65251185 (nl 65251156 0x14e28cfbd78 0x16628cfbd78) (nl 65251212 0x16438cfbd78 0x34238cfbd78))))) (N 65253039 (N 65251996 (N 65251969 (N 65251214 (L 0x26238cfbd78) (nl 65251966 0x16238cfbd78 0x24e44cfbd78)) (N 65251971 (nl 65251970 0x25644cfbd78 0x11cc4cfbd78) (nl 65251995 0x5c1ca4adf77c 0x24e24cfbd78))) (N 65252026 (N 65252024 (nl 65251997 0x26624cfbd78 0x12ca46fbd78) (nl 65252025 0x34434cfbd78 0x26434cfbd78)) (N 65252054 (nl 65252053 0x16434cfbd78 0x24a34cfbd78) (nl 65252807 0x26234cfbd78 0x14e48cfbd78)))) (N 65253794 (N 65253673 (N 65253041 (nl 65253040 0x14e18cfbd78 0xf12a9c97bd78) (nl 65253645 0x12e198fbd78 0x15648afbd78)) (N 65253768 (nl 65253767 0x16628afbd78 0xf11acc97bd78) (nl 65253793 0x11e498fbd78 0x14e28afbd78))) (N 65253880 (N 65253822 (nl 65253795 0xf12aac97bd78 0x12e298fbd78) (nl 65253851 0x14c6c8fbd78 0x24a6c8fbd78)) (N 65253884 (nl 65253883 0x311e298fbd78 0xf11a9c97bd78) (nl 65253885 0x11e198fbd78 0x5c2a394df77c)))))) (N 65256403 (N 65254752 (N 65254606 (N 65253971 (N 65253941 (L 0x11ccc8fbd78) (nl 65253942 0x21acc8fbd78 0x11a598fbd78)) (N 65254001 (nl 65253972 0x11cac8fbd78 0x14c1a5555f77c) (nl 65254605 0x5c1a594df77c 0x14e486fbd78))) (N 65254723 (N 65254721 (nl 65254607 0xf12acc57bd78 0x12e494fbd78) (nl 65254722 0x311e194fbd78 0xf12a9c57bd78)) (N 65254725 (nl 65254724 0x12e194fbd78 0xf11a9c57bd78) (nl 65254726 0x11e194fbd78 0x442a394dfd6d)))) (N 65255562 (N 65254781 (N 65254754 (L 0x12ccc4fbd78) (nl 65254755 0x11ccc4fbd78 0x11c1a5555fcee)) (N 65254784 (nl 65254782 0x311a594fbd78 0x21acc4fbd78) (nl 65255446 0x2c1a594dfcee 0x14e48cfbd78))) (N 65255595 (N 65255566 (nl 65255564 0x14e18cfbd78 0x16618cfbd78) (nl 65255567 0x15618cfbd78 0x2c1a98cdfcee)) (N 65255624 (nl 65255623 0x11cc8cfbd78 0x21ac8cfbd78) (nl 65256287 0x11ac8cfbd78 0x24e44cfbd78))))) (N 65258085 (N 65256464 (N 65256406 (N 65256404 (L 0x24e14cfbd78) (nl 65256405 0x26614cfbd78 0x3134358fbd78)) (N 65256435 (nl 65256408 0x25614cfbd78 0x2c1c94cdfcee) (nl 65256436 0x21cc4cfbd78 0x11cc4cfbd78))) (N 65257249 (N 65257247 (nl 65257244 0x21ac4cfbd78 0x311e298fbd78) (nl 65257248 0xf11a9c97bd78 0x11e198fbd78)) (N 65257305 (nl 65257277 0x5c32392df77c 0x11ccc8fbd78) (nl 65257306 0x21acc8fbd78 0x11a598fbd78)))) (N 65259768 (N 65258145 (N 65258087 (nl 65258086 0x311e292fbd78 0xf12a9c57bd78) (nl 65258116 0x12e194fbd78 0x12ccc4fbd78)) (N 65258928 (nl 65258926 0x311a692fbd78 0x14e18cfbd78) (nl 65259767 0x12e198fbd78 0x24e14cfbd78))) (N 65260610 (N 65260608 (nl 65259769 0x22e158fbd78 0x3134358fbd78) (nl 65260609 0x311e194fbd78 0x1212aac57bd78)) (N 65260612 (nl 65260611 0x312e294fbd78 0x1211a9c57bd78) (nl 65260613 0x311e194fbd78 0x4436186bfd3d))))))) (N 65962004 (N 65956757 (N 65934862 (N 65261510 (N 65260671 (N 65260642 (L 0x11ccc2fbd78) (nl 65260669 0x44343c2bfd3d 0x21acc2fbd78)) (N 65260700 (nl 65260699 0x44323c2bfd5d 0x11cac2fbd78) (nl 65261482 0x14343c2bfcbe 0x11c598fbd78))) (N 65262380 (N 65261540 (nl 65261511 0x21a598fbd78 0x11a598fbd78) (nl 65262351 0x311c98cfbd78 0x21a558fbd78)) (N 65932426 (nl 65930947 0x321c94cfbd78 0x11a5c53ef78) (nl 65933265 0x11a6e13ef78 0x12a3e13ef78)))) (N 65943620 (N 65936892 (N 65934889 (L 0x11e14d3ef78) (nl 65934945 0x12e2473ef78 0x38234d3ef78)) (N 65939299 (nl 65937675 0x491a6e13ef78 0x11a5c53ef78) (nl 65943562 0x11f04d3ef78 0x11a5e13ef78))) (N 65955307 (N 65955278 (nl 65955274 0x491a5c53ef78 0x311e2e0bef78) (nl 65955279 0x11f0c8bef78 0x442a3c4bef7c)) (N 65955336 (nl 65955335 0x11c5c4bef78 0x21a5c4bef78) (nl 65956753 0x11a5c4bef78 0x311f0c8bef78))))) (N 65958437 (N 65957570 (N 65956814 (N 65956758 (L 0x11e2e0bef78) (nl 65956786 0x14323c2bef7c 0x11c6e0bef78)) (N 65957565 (nl 65956815 0x21a6e0bef78 0x11a6e0bef78) (nl 65957569 0x311e4e0bef78 0x11e4e0bef78))) (N 65957652 (N 65957596 (nl 65957594 0x141a5c4bef7c 0x311e2e0bef78) (nl 65957625 0x12e2e0bef78 0x12c3e0bef78)) (N 65957654 (nl 65957653 0x30a6e0bef78 0x22a3e0bef78) (nl 65958410 0x12a3e0bef78 0x11e18cbef78)))) (N 65959334 (N 65959276 (N 65959250 (nl 65958493 0x12e286bef78 0x38238cbef78) (nl 65959251 0x21e14cbef78 0x11e14cbef78)) (N 65959278 (nl 65959277 0x38624cbef78 0x22e246bef78) (nl 65959305 0x12e246bef78 0x38434cbef78))) (N 65961252 (N 65961074 (nl 65960320 0x38234cbef78 0x311e2e0bef78) (nl 65961165 0x311f0c8bef78 0x11f0c8bef78)) (N 65961886 (nl 65961281 0x491c6e0bef78 0x491a6e0bef78) (nl 65962002 0x311e4e0bef78 0x311e2e0bef78)))))) (N 66664039 (N 65967893 (N 65963684 (N 65962035 (N 65962006 (L 0x12f0c4bef78) (nl 65962007 0x11f0c4bef78 0x442a3c4bef7c)) (N 65962064 (nl 65962063 0x11c5c4bef78 0x21a5c4bef78) (nl 65962847 0x11a5c4bef78 0x11f08cbef78))) (N 65965366 (N 65963688 (nl 65963687 0x30f04cbef78 0x21f04cbef78) (nl 65964529 0x11f04cbef78 0x11f0c8bef78)) (N 65967048 (nl 65965368 0x311e2e0bef78 0x12f0c4bef78) (nl 65967889 0x30f04cbef78 0x311e1c4bef78)))) (N 66662559 (N 65967951 (N 65967922 (nl 65967894 0x11f0c2bef78 0x442a3c4bef7c) (nl 65967950 0x11c5e0bef78 0x21a5e0bef78)) (N 66662555 (nl 65967980 0x11a5e0bef78 0x491c5c4bef78) (nl 66662558 0x321e2e0bdf78 0x21f0c8bdf78))) (N 66662616 (N 66662587 (nl 66662560 0x11f08cbdf78 0x442c3c4bdf7c) (nl 66662588 0x21c5c4bdf78 0x11c5c4bdf78)) (N 66664037 (nl 66664034 0x21a5c4bdf78 0x321f0c8bdf78) (nl 66664038 0x21e2e0bdf78 0x11e28abdf78))))) (N 66664934 (N 66664851 (N 66664095 (N 66664066 (L 0x14343c2bdf7c) (nl 66664067 0x21c6e0bdf78 0x11c6e0bdf78)) (N 66664849 (nl 66664846 0x21a6e0bdf78 0x321e4e0bdf78) (nl 66664850 0x21e4e0bdf78 0x491f08cbdf78))) (N 66664904 (N 66664876 (nl 66664875 0x141c5c4bdf7c 0x321e2e0bdf78) (nl 66664877 0x22e2e0bdf78 0x12e286bdf78)) (N 66664906 (nl 66664905 0x30c6e0bdf78 0x22c3e0bdf78) (nl 66664933 0x12c3e0bdf78 0x321a6e0bdf78)))) (N 66666531 (N 66665717 (N 66665691 (nl 66665690 0x22a3e0bdf78 0x21e18cbdf78) (nl 66665716 0x11e18cbdf78 0x38628cbdf78)) (N 66665745 (nl 66665718 0x22e286bdf78 0x12e286bdf78) (nl 66665774 0x38438cbdf78 0x38238cbdf78))) (N 66667601 (N 66666558 (nl 66666557 0x21e14cbdf78 0x321f04cbdf78) (nl 66666586 0x22e246bdf78 0x38434cbdf78)) (N 66668445 (nl 66668355 0x321e2e0bdf78 0x321f0c8bdf78) (nl 66668446 0x21f0c8bdf78 0x11f08abdf78)))))))))) (N 85723940 (N 85710247 (N 85011409 (N 85005344 (N 84981011 (N 66670968 (N 66669288 (N 66669283 (N 66668533 (L 0x4a1c6e0bdf78) (nl 66669167 0x491c6e0bdf78 0x321e4e0bdf78)) (N 66669285 (nl 66669284 0x321e2e0bdf78 0x22f0c4bdf78) (nl 66669286 0x12f086bdf78 0x21f0c4bdf78))) (N 66670124 (N 66669316 (nl 66669315 0x442c3c4bdf7c 0x21c5c4bdf78) (nl 66669344 0x11c5c4bdf78 0x21a5c4bdf78)) (N 66670128 (nl 66670127 0x30f08cbdf78 0x21f08cbdf78) (nl 66670965 0x11f08cbdf78 0x321e14cbdf78)))) (N 66674329 (N 66672647 (N 66671809 (L 0x21f04cbdf78) (nl 66671810 0x21f0c8bdf78 0x191f08abdf6c)) (N 66672649 (nl 66672648 0x321e2e0bdf78 0x22f0c4bdf78) (nl 66673488 0x192f086bdf6c 0x30f08cbdf78))) (N 66675202 (N 66675173 (nl 66675170 0x321e24abdf78 0x321e1c4bdf78) (nl 66675175 0x21f0c2bdf78 0x442c3c4bdf7c)) (N 66675231 (nl 66675203 0x21c5e0bdf78 0x11c5e0bdf78) (nl 66675260 0x21a5e0bdf78 0x4a1c5c4bdf78))))) (N 85003057 (N 84993952 (N 84988696 (N 84985332 (L 0x492ac87ebd78) (nl 84985339 0x912ac87ebd78 0x311a9a59f76c)) (N 84988877 (nl 84988703 0x1b14947f1ef8 0x491a599ebd78) (nl 84988906 0x14c3c5f1ef8 0x491a699ebd78))) (N 85002996 (N 85002993 (nl 85002819 0x491a699ebd78 0x191ac8debe78) (nl 85002995 0x191a98debe78 0x191a98debe78)) (N 85003001 (nl 85003000 0x194a38debe78 0x11aa8bebe78) (nl 85003029 0x441d14deb6af 0x1546c9e9ef8)))) (N 85003726 (N 85003718 (N 85003656 (nl 85003058 0x2526c9e9ef8 0x11ac8debe78) (nl 85003667 0x11ac8debe78 0x11ac8debe78)) (N 85003721 (nl 85003720 0x191aa8bebe78 0x191aa8bebe78) (nl 85003725 0x14a38debe78 0x11a98debe78))) (N 85003783 (N 85003776 (nl 85003754 0x441d24beb6af 0x11c6e1adef8) (nl 85003782 0x191ac8debe78 0x21a6e1adef8)) (N 85005336 (nl 85004559 0x14a38debe78 0x15238bebe78) (nl 85005342 0x132c87ebe78 0x494b48dbbd78)))))) (N 85008075 (N 85007024 (N 85005402 (N 85005350 (N 85005345 (L 0x132c87ebe78) (nl 85005349 0x14a687ebe78 0x311aca3eb766)) (N 85005399 (nl 85005371 0x8c1c565eb6af 0x152587ebe78) (nl 85005400 0x192aa87ebe78 0x492ac87bbd78))) (N 85005460 (N 85005458 (nl 85005431 0x132987ebe78 0x1343e1adef8) (nl 85005459 0x152587ebe78 0x2323e1adef8)) (N 85006243 (nl 85006190 0x162687ebe78 0x11ac8debe78) (nl 85006299 0x132987ebe78 0x15238bebe78)))) (N 85007140 (N 85007082 (N 85007030 (L 0x191cc4debe78) (nl 85007031 0xf11ac8debe78 0x11cc4debe78)) (N 85007084 (nl 85007083 0x15434bebe78 0xf132987ebe78) (nl 85007111 0x134947ebe78 0x15434bebe78))) (N 85007981 (N 85007923 (nl 85007872 0x25234bebe78 0x11a699ebe78) (nl 85007925 0x492aaa9bbd78 0x132399ebe78)) (N 85008046 (nl 85008042 0x191a699ebe78 0x194a38debe78) (nl 85008047 0x311a9a9eb766 0xbc9434beb6af))))) (N 85009728 (N 85008880 (N 85008133 (N 85008103 (L 0x1546c9e9ef8) (nl 85008104 0x2526c9e9ef8 0x11a699ebe78)) (N 85008249 (nl 85008220 0x11a98debe78 0x1543c9e9ef8) (nl 85008250 0x311a9a9eb766 0x8c9238beb6af))) (N 85009721 (N 85009692 (nl 85008887 0x314b18deb766 0x11aa8bebe78) (nl 85009699 0x191a595ebe78 0x191a595ebe78)) (N 85009724 (nl 85009723 0x912ac87bbd78 0x192a395ebe78) (nl 85009726 0x311a9a5e7766 0x12aa87ebe78)))) (N 85009787 (N 85009781 (N 85009752 (nl 85009729 0x311a9a5e7766 0x8c35147eb6af) (nl 85009757 0x1646c5e9ef8 0x1546c3e9ef8)) (N 85009785 (nl 85009782 0x191a595ebe78 0x14a687ebe78) (nl 85009786 0x2526c3e9ef8 0x11a693ebe78))) (N 85011403 (N 85010569 (nl 85010564 0x441a5a5eb6af 0x1932399ebe78) (nl 85010627 0x11aa8bebe78 0x11ac8debe78)) (N 85011405 (nl 85011404 0x314d14deb766 0x10932399ebe78) (nl 85011406 0x1934359ebe78 0x194c34debe78))))))) (N 85037685 (N 85014137 (N 85013146 (N 85012251 (N 85011439 (N 85011410 (L 0xf11aa8bebe78) (nl 85011411 0x11ca4bebe78 0x441d14deb6af)) (N 85011468 (nl 85011467 0x11cc4debe78 0x21ac4debe78) (nl 85012244 0x14a647eaef8 0x492aca3bbd78))) (N 85013090 (N 85012454 (nl 85012425 0x311b199eb766 0x1543c9e9ef8) (nl 85013088 0x311b199eb766 0x491a599bbd78)) (N 85013093 (nl 85013092 0x192a395ebe78 0x491a599bbd78) (nl 85013121 0xbc35147eb6af 0x11c6e1adef8)))) (N 85013236 (N 85013151 (N 85013149 (L 0x194a687ebe78) (nl 85013150 0x21a6e1adef8 0x191a595ebe78)) (N 85013180 (nl 85013179 0xbc92587eb6af 0x4932399bbd78) (nl 85013208 0x4434363eb6af 0x11c5e1adef8))) (N 85013296 (N 85013266 (nl 85013237 0x21a5e1adef8 0x11a595ebe78) (nl 85013295 0x14c3c5e9ef8 0x491a699bbd78)) (N 85014020 (nl 85013991 0x44323a3eb6af 0x11a699ebe78) (nl 85014136 0x11a98debe78 0x191a98debe78))))) (N 85028114 (N 85014978 (N 85014860 (N 85014831 (L 0x449238beb6af) (nl 85014832 0x21a659ebe78 0x11ac4deaef8)) (N 85014948 (nl 85014861 0xf11a98debe78 0x11c94debe78) (nl 85014949 0x191c94debe78 0x449434beb6af))) (N 85017471 (N 85015819 (nl 85015789 0x449234beb6cf 0x1543c3e9ef8) (nl 85016659 0x4433187eb6af 0x314b18deb766)) (N 85018342 (nl 85018341 0x314d14deb766 0x491a699bbd78) (nl 85027389 0x4433187eb6af 0x11aac97be78)))) (N 85034117 (N 85031471 (N 85029791 (nl 85029738 0x11aac97be78 0x11acc57be78) (nl 85029847 0x1329c57be78 0x1525c57be78)) (N 85032638 (nl 85032435 0x15614d7be78 0x11aac97be78) (nl 85034112 0x11aac97be78 0x132ac37be78))) (N 85037481 (N 85035792 (nl 85034175 0x11aac37be78 0x11acc57be78) (nl 85035799 0x15624b7be78 0x14e24d7be78)) (N 85037568 (nl 85037539 0x191a9c57be78 0x11acc57be78) (nl 85037684 0x11a9c57be78 0x11a9c57be78)))))) (N 85058505 (N 85054178 (N 85051777 (N 85039366 (N 85038525 (L 0x142a3555fe6d) (nl 85039337 0x191a98d7be78 0x191c94d7be78)) (N 85042730 (nl 85040207 0x191a94d7be78 0x11aac37be78) (nl 85051771 0x491a6997bd78 0x15628afbe78))) (N 85052503 (N 85052496 (nl 85051778 0xf11aac97be78 0x14e28cfbe78) (nl 85052502 0x15618cfbe78 0xf11aac97be78)) (N 85054126 (nl 85054120 0x14e28cfbe78 0x156486fbe78) (nl 85054127 0xf11acc57be78 0x156486fbe78)))) (N 85056823 (N 85054236 (N 85054180 (nl 85054179 0x156186fbe78 0xf1329c57be78) (nl 85054207 0x166286fbe78 0x1545c4fbe78)) (N 85055860 (nl 85055019 0x2525c4fbe78 0x15618cfbe78) (nl 85056701 0x25614cfbe78 0x15618cfbe78))) (N 85058499 (N 85056998 (nl 85056824 0xf11aac97be78 0x11e298fbe78) (nl 85057027 0x11cac8fbe78 0x491a698fbd78)) (N 85058501 (nl 85058500 0x191e194fbe78 0xf132ac37be78) (nl 85058502 0x136292fbe78 0x14e286fbe78))))) (N 85061899 (N 85059347 (N 85058535 (N 85058506 (L 0xf11aac37be78) (nl 85058507 0x11e292fbe78 0x142aa86dfe6d)) (N 85058564 (nl 85058563 0x11ccc4fbe78 0x21acc4fbe78) (nl 85059340 0x11a692fbe78 0x15628afbe78))) (N 85061866 (N 85060187 (nl 85060181 0x14e28cfbe78 0x25624afbe78) (nl 85060188 0x24e24cfbe78 0x11ca4afbe78)) (N 85061870 (nl 85061869 0x194e286fbe78 0x1091a9c57be78) (nl 85061871 0x191e194fbe78 0x2c36186bfe3d)))) (N 85062885 (N 85061957 (N 85061928 (nl 85061927 0x11ccc4fbe78 0x21acc4fbe78) (nl 85061956 0x191a594fbe78 0xf11a9c57be78)) (N 85062045 (nl 85062044 0x11e194fbe78 0x11c9c4fbe78) (nl 85062074 0x1042a3555fe6d 0x142a394dfe6d))) (N 85064567 (N 85063725 (nl 85062914 0x191c98cfbe78 0x191a98cfbe78) (nl 85063726 0x1a1c94cfbe78 0x191c94cfbe78)) (N 85710099 (nl 85067090 0x11cac2fbe78 0x491c698fbd78) (nl 85710245 0x162687ebd78 0x191ac8debd78)))))))) (N 85716139 (N 85712683 (N 85711035 (N 85710340 (N 85710282 (N 85710253 (N 85710248 (L 0x132c87ebd78) (nl 85710252 0x311ac8de7d66 0x11ac8debd78)) (N 85710279 (nl 85710277 0x5c1d14db97f9 0x194a38debd78) (nl 85710281 0x12aa87ebd78 0x11aa8bebd78))) (N 85710336 (N 85710310 (nl 85710308 0x5c1c565b97f9 0x1646c5e9df8) (nl 85710335 0x1546c9e9df8 0x14a687ebd78)) (N 85710338 (nl 85710337 0x2626c5e9df8 0x12ac87ebd78) (nl 85710339 0x2526c9e9df8 0x11ac8debd78)))) (N 85710977 (N 85710946 (N 85710936 (L 0x5c1b18db97f9) (nl 85710944 0x1962687ebd78 0x194a687ebd78)) (N 85710972 (nl 85710970 0x192ac87ebd78 0x191ac8debd78) (nl 85710973 0x191ac8debd78 0x311ac8bebd66))) (N 85711004 (N 85710998 (nl 85710978 0x11ac8debd78 0x5c1d24bb97f9) (nl 85711002 0x16238debd78 0x14a38debd78)) (N 85711007 (nl 85711006 0x192aa87ebd78 0x11a98debd78) (nl 85711033 0x5c1c663b97f9 0x12c3e1addf8))))) (N 85711839 (N 85711065 (N 85711061 (N 85711056 (L 0x11c5e1addf8) (nl 85711060 0x16238debd78 0x14a38debd78)) (N 85711063 (nl 85711062 0x22a3e1addf8 0x16238debd78) (nl 85711064 0x21a5e1addf8 0x14a38debd78))) (N 85711785 (N 85711782 (nl 85711776 0x5c1b28bb97f9 0x611a699ebd78) (nl 85711784 0x191ac8bebd78 0x191ac8bebd78)) (N 85711790 (nl 85711789 0x311ac8bebd66 0x11ac8bebd78) (nl 85711811 0xa41c565b97f9 0x191ac8bebd78)))) (N 85712626 (N 85711898 (N 85711842 (nl 85711840 0x16238bebd78 0x15238bebd78) (nl 85711871 0x191aa8bebd78 0x1646c3e9df8)) (N 85711900 (nl 85711899 0x15238bebd78 0x2626c3e9df8) (nl 85712622 0x16238bebd78 0x162687ebd78))) (N 85712651 (N 85712630 (nl 85712628 0x14a687ebd78 0x12ac87ebd78) (nl 85712631 0x611a595ebd78 0xa41d14db97f9)) (N 85712654 (nl 85712652 0x162587ebd78 0x152587ebd78) (nl 85712680 0x132c87ebd78 0x192aa87ebd78)))))) (N 85714420 (N 85714309 (N 85713471 (N 85712739 (N 85712712 (L 0x132987ebd78) (nl 85712738 0x1646c5e9df8 0x162687ebd78)) (N 85712741 (nl 85712740 0x152587ebd78 0x2626c5e9df8) (nl 85713469 0x162687ebd78 0x12ac87ebd78))) (N 85713580 (N 85713524 (nl 85713495 0x11ac8debd78 0x132c87ebd78) (nl 85713579 0x132987ebd78 0x16238debd78)) (N 85714304 (nl 85713582 0x15238bebd78 0x16238debd78) (nl 85714308 0x164647ebd78 0x14c647ebd78)))) (N 85714336 (N 85714312 (N 85714310 (L 0xf12ac87ebd78) (nl 85714311 0x12cc47ebd78 0xf11ac8debd78)) (N 85714334 (nl 85714313 0x11cc4debd78 0xa41d14db97f9) (nl 85714335 0x154547ebd78 0xf132c87ebd78))) (N 85714365 (N 85714363 (nl 85714362 0x134c47ebd78 0x16434debd78) (nl 85714364 0x15434bebd78 0xf132987ebd78)) (N 85714392 (nl 85714391 0x134947ebd78 0x16434debd78) (nl 85714394 0x15434bebd78 0x16434debd78))))) (N 85715354 (N 85715177 (N 85714423 (N 85714421 (L 0x26234debd78) (nl 85714422 0x25234bebd78 0x26234debd78)) (N 85715151 (nl 85715149 0x162647eadf8 0x614a38debd78) (nl 85715175 0x616238debd78 0x191ac8debd78))) (N 85715298 (N 85715261 (nl 85715203 0x191ac8debd78 0x16238debd78) (nl 85715294 0x16238debd78 0x311a599ebd66)) (N 85715323 (nl 85715299 0x11ac8debd78 0xd49434bb97f9) (nl 85715325 0x194a38debd78 0x192a399ebd78)))) (N 85715443 (N 85715410 (N 85715382 (nl 85715381 0x1646c5e9df8 0x194a38debd78) (nl 85715383 0x2626c5e9df8 0x192a399ebd78)) (N 85715414 (nl 85715412 0xd91a6a3bb774 0x312a399ebd66) (nl 85715415 0x11a98debd78 0xa49434bb97f9))) (N 85715501 (N 85715472 (nl 85715471 0x1545c9e9df8 0x2525c9e9df8) (nl 85715473 0x11a599ebd78 0xa49238bb97f9)) (N 85715531 (nl 85715530 0x1543c9e9df8 0x611a98debd78) (nl 85716132 0xa49238bb97f9 0x191a599ebd78))))))) (N 85719496 (N 85717068 (N 85716973 (N 85716192 (N 85716164 (N 85716161 (L 0x11ac8bebd78) (nl 85716163 0x611aa8bebd78 0x1932399ebd78)) (N 85716168 (nl 85716166 0x311a98de7d66 0x192a399ebd78) (nl 85716169 0x11aa8bebd78 0x5c1c565b97f9))) (N 85716225 (N 85716221 (nl 85716197 0x1646c3e9df8 0x1546c9e9df8) (nl 85716222 0x191a699ebd78 0x311a599ebd66)) (N 85716227 (nl 85716226 0x2526c9e9df8 0x11a699ebd78) (nl 85716972 0x5c1a5a5b97f9 0x494b18d9f778)))) (N 85717010 (N 85716978 (N 85716975 (L 0x191a595ebd78) (nl 85716976 0x132c87ebd78 0x311a595e7d66)) (N 85716981 (nl 85716980 0x12ac87ebd78 0x191a595ebd78) (nl 85717007 0x5c1d14db97f9 0x12aa87ebd78))) (N 85717064 (N 85717038 (nl 85717036 0xa494547b97f9 0x1646c5e9df8) (nl 85717063 0x1546c3e9df8 0x14a687ebd78)) (N 85717066 (nl 85717065 0x2626c5e9df8 0x192a395ebd78) (nl 85717067 0x2526c3e9df8 0x11a693ebd78))))) (N 85718663 (N 85717908 (N 85717848 (N 85717816 (L 0x5c1b18db97f9) (nl 85717821 0x132c87ebd78 0x11ac8debd78)) (N 85717904 (nl 85717850 0x12aa87ebd78 0x11aa8bebd78) (nl 85717906 0x14a687ebd78 0x12ac87ebd78))) (N 85718657 (N 85718655 (nl 85717909 0x11ac8debd78 0x5c1b18db97f9) (nl 85718656 0x191c559ebd78 0xf132c87ebd78)) (N 85718661 (nl 85718658 0x134c47ebd78 0x311c559ebd66) (nl 85718662 0xf11ac8debd78 0x11cc4debd78)))) (N 85718718 (N 85718690 (N 85718688 (nl 85718687 0x5c1d14db97f9 0x194c34debd78) (nl 85718689 0xf12aa87ebd78 0x12ca47ebd78)) (N 85718692 (nl 85718691 0xf11aa8bebd78 0x11ca4bebd78) (nl 85718716 0x5c1c565b97f9 0x14c647ebd78))) (N 85718746 (N 85718721 (nl 85718720 0x12cc47ebd78 0x11cc4debd78) (nl 85718745 0x5c1d14db97f9 0x24a647ebd78)) (N 85718748 (nl 85718747 0x22ac47ebd78 0x162647eadf8) (nl 85718750 0x21ac4debd78 0x5c1b14dba7f9)))))) (N 85720519 (N 85719677 (N 85719586 (N 85719530 (N 85719503 (L 0x191a599ebd78) (nl 85719528 0x191a599ebd78 0xc11a5a5bb778)) (N 85719533 (nl 85719532 0x192a399ebd78 0xc11a5a5bb778) (nl 85719561 0xd494547b97f9 0x1546c9e9df8))) (N 85719619 (N 85719590 (nl 85719589 0x311a599ebd66 0x2526c9e9df8) (nl 85719591 0x11a699ebd78 0xd492587b97f9)) (N 85719648 (nl 85719620 0x49323a3bb778 0x5c34363b97f9) (nl 85719676 0x11c5e1addf8 0x21a5e1addf8)))) (N 85720429 (N 85720371 (N 85719735 (nl 85719706 0x11a599ebd78 0x1543c9e9df8) (nl 85719736 0x491a6a3bb778 0x5c323a3b97f9)) (N 85720427 (nl 85720400 0x192a395ebd78 0x1646c5e9df8) (nl 85720428 0x194a687ebd78 0x2626c5e9df8))) (N 85720489 (N 85720461 (nl 85720458 0x192a395ebd78 0x499238bbb778) (nl 85720487 0x5c9434bb97f9 0x1645c5e9df8)) (N 85720517 (nl 85720516 0x11c5e1addf8 0x491b28bbb778) (nl 85720518 0x21a5e1addf8 0x11a595ebd78))))) (N 85722140 (N 85721360 (N 85721270 (N 85720577 (L 0x5c9238bb97f9) (nl 85721268 0x5c9238bb97f9 0x194a38debd78)) (N 85721301 (nl 85721299 0x196238debd78 0x312a399ebd66) (nl 85721359 0x11a98debd78 0x11a599ebd78))) (N 85722110 (N 85721418 (nl 85721417 0x5c9238bb97f9 0x191a98debd78) (nl 85722109 0x5c9238bb97f9 0x1a4a34debd78)) (N 85722138 (nl 85722111 0x1a6234debd78 0x1962647eadf8) (nl 85722139 0xd91c565bb774 0x1212a399ebd66)))) (N 85722229 (N 85722171 (N 85722142 (nl 85722141 0x312c359ebd66 0xf11a98debd78) (nl 85722143 0x11c94debd78 0x5c9434bb97f9)) (N 85722199 (nl 85722172 0x11c559ebd78 0x5c9434bb97f9) (nl 85722201 0x21a559ebd78 0x5c9234bba7f9))) (N 85723040 (N 85722984 (nl 85722230 0x191c94debd78 0x5c9434bb97f9) (nl 85723012 0x306a3c3ebd66 0x11c5e1addf8)) (N 85723100 (nl 85723042 0x21a5e1addf8 0x5c33187b97f9) (nl 85723882 0x5c92587b97f9 0x11a599ebd78))))))))) (N 85766682 (N 85759783 (N 85743078 (N 85738702 (N 85735453 (N 85734670 (N 85724752 (N 85723941 (L 0x491a5a5bb778) (nl 85724722 0x5c92587b97f9 0x21a559ebd78)) (N 85734641 (nl 85724753 0x491c565bb778 0x5c94547b97f9) (nl 85734668 0x11acc97bd78 0x12aac97bd78))) (N 85735366 (N 85734728 (nl 85734724 0x11aac97bd78 0x14a6c97bd78) (nl 85734729 0x11acc97bd78 0x141a6c33fd3d)) (N 85735395 (nl 85735393 0x11acc97bd78 0x12aac97bd78) (nl 85735449 0x11aac97bd78 0x14a6c97bd78)))) (N 85737043 (N 85736231 (N 85735454 (L 0x1526c97bd78) (nl 85736178 0x142a3c53fd3d 0x11acc97bd78)) (N 85737017 (nl 85736287 0x132ac97bd78 0x1526c97bd78) (nl 85737019 0x12acc57bd78 0x11acc57bd78))) (N 85737130 (N 85737127 (nl 85737072 0x132cc57bd78 0x1329c57bd78) (nl 85737128 0x1626c57bd78 0x1525c57bd78)) (N 85738697 (nl 85737971 0x1626c57bd78 0x16238d7bd78) (nl 85738701 0x14e44d7bd78 0x15644d7bd78))))) (N 85739920 (N 85738811 (N 85738752 (N 85738723 (L 0x142e2473fd3d) (nl 85738751 0x15644d7bd78 0x16624d7bd78)) (N 85738783 (nl 85738754 0x15614d7bd78 0x16624d7bd78) (nl 85738810 0x16434d7bd78 0x34234d7bd78))) (N 85739770 (N 85739687 (nl 85738812 0x26234d7bd78 0x16234d7bd78) (nl 85739714 0x11acc97bd78 0x12aac97bd78)) (N 85739861 (nl 85739803 0x14a6c97bd78 0x11a9c97bd78) (nl 85739919 0x11acc97bd78 0x11aac97bd78)))) (N 85741452 (N 85741364 (N 85740557 (nl 85740552 0x142a3c53fd3d 0x132ac97bd78) (nl 85740615 0x11aac97bd78 0x11acc97bd78)) (N 85741396 (nl 85741369 0x132cc57bd78 0x11acc57bd78) (nl 85741398 0x12aac57bd78 0x11aac37bd78))) (N 85742297 (N 85741456 (nl 85741454 0x14a6c57bd78 0x12acc57bd78) (nl 85741457 0x11acc57bd78 0x2c1a5555fd6d)) (N 85743051 (nl 85743044 0x11ac8d7bd78 0x15644d7bd78) (nl 85743076 0x15644d7bd78 0x14e24d7bd78)))))) (N 85746618 (N 85744847 (N 85743921 (N 85743109 (N 85743080 (L 0x16624d7bd78) (nl 85743081 0x14e24d7bd78 0x141aa4b5fd6d)) (N 85743137 (nl 85743134 0x11cc4d7bd78 0x30ac4d7bd78) (nl 85743138 0x21ac4d7bd78 0x11ac4d7bd78))) (N 85744125 (N 85744008 (nl 85743979 0x11aac97bd78 0x11acc97bd78) (nl 85744124 0x11a9c97bd78 0x11aac97bd78)) (N 85744816 (nl 85744760 0x2c323c33fd3d 0x12aac57bd78) (nl 85744818 0x14a6c57bd78 0x12acc57bd78)))) (N 85745806 (N 85744908 (N 85744849 (L 0x12a9c57bd78) (nl 85744907 0x11a9c57bd78 0x11acc57bd78)) (N 85744966 (nl 85744965 0x141a5555fd6d 0x11a9c57bd78) (nl 85745748 0x142a3555fd6d 0x11a5997bd78))) (N 85746532 (N 85746527 (nl 85746498 0x191a98d7bd78 0x30a6597bd78) (nl 85746531 0x14e14d7bd78 0x11e1597bd78)) (N 85746588 (nl 85746560 0x141a94d5fd6d 0x11c5597bd78) (nl 85746589 0x21a5597bd78 0x11a5597bd78))))) (N 85759060 (N 85759023 (N 85747488 (N 85747372 (L 0x191c94d7bd78) (nl 85747430 0x492a3c57b778 0x11acc37bd78)) (N 85748329 (nl 85747489 0x11aac37bd78 0x14323535fd6d) (nl 85749141 0xdd1a98d7b676 0xdd1c94d7b676))) (N 85759056 (N 85759030 (nl 85759029 0x15648cfbd78 0xf11acc97bd78) (nl 85759055 0x15648cfbd78 0x14e28cfbd78)) (N 85759058 (nl 85759057 0xf12aac97bd78 0x16628cfbd78) (nl 85759059 0xf11aac97bd78 0x14e28cfbd78)))) (N 85759722 (N 85759113 (N 85759088 (nl 85759084 0x141aa8adfd6d 0x14c6c8fbd78) (nl 85759089 0x11ccc8fbd78 0x141c6c2bfd3d)) (N 85759117 (nl 85759116 0x24a6c8fbd78 0x21acc8fbd78) (nl 85759118 0x11ac8cfbd78 0x141a6c2bfd5d))) (N 85759776 (N 85759754 (nl 85759748 0x14e48cfbd78 0x15648cfbd78) (nl 85759755 0xf11acc97bd78 0x15648cfbd78)) (N 85759781 (nl 85759780 0x16628cfbd78 0x14e28cfbd78) (nl 85759782 0xf12aac97bd78 0x16628cfbd78))))))) (N 85763172 (N 85761460 (N 85760620 (N 85759841 (N 85759809 (N 85759784 (L 0xf11aac97bd78) (nl 85759785 0x14e28cfbd78 0x2c1aa8adfd6d)) (N 85759814 (nl 85759813 0x14c6c8fbd78 0x1546c8fbd78) (nl 85759838 0x142c3c4bfd3d 0x24a6c8fbd78))) (N 85760566 (N 85759843 (nl 85759842 0x2526c8fbd78 0x14a38cfbd78) (nl 85760560 0x142a3c4bfd5d 0x15648afbd78)) (N 85760618 (nl 85760567 0xf11acc97bd78 0x15648afbd78) (nl 85760619 0x15628afbd78 0xf132ac97bd78)))) (N 85761407 (N 85761400 (N 85760647 (L 0x16628afbd78) (nl 85760676 0x1546c8fbd78 0x2526c8fbd78)) (N 85761405 (nl 85761404 0x166486fbd78 0x14e486fbd78) (nl 85761406 0xf12acc57bd78 0x166486fbd78))) (N 85761431 (N 85761409 (nl 85761408 0xf11acc57bd78 0x156486fbd78) (nl 85761430 0x741a594dfd6d 0x156486fbd78)) (N 85761458 (nl 85761432 0xf132cc57bd78 0x166486fbd78) (nl 85761459 0x166286fbd78 0x156186fbd78))))) (N 85762302 (N 85761518 (N 85761488 (N 85761461 (L 0xf1329c57bd78) (nl 85761487 0x166286fbd78 0x1646c4fbd78)) (N 85761516 (nl 85761490 0x1545c4fbd78 0x1646c4fbd78) (nl 85761517 0x2626c4fbd78 0x2525c4fbd78))) (N 85762250 (N 85762245 (nl 85761519 0x2626c4fbd78 0x162686fbd78) (nl 85762249 0x14e48cfbd78 0x15648cfbd78)) (N 85762299 (nl 85762271 0x142e286bfd3d 0x15648cfbd78) (nl 85762300 0x16628cfbd78 0x15618cfbd78)))) (N 85763091 (N 85762360 (N 85762358 (nl 85762331 0x16628cfbd78 0x16438cfbd78) (nl 85762359 0x34238cfbd78 0x26238cfbd78)) (N 85763089 (nl 85763086 0x16238cfbd78 0x24e44cfbd78) (nl 85763090 0x25644cfbd78 0x11cc4cfbd78))) (N 85763142 (N 85763140 (nl 85763112 0x142e246bfd5d 0x25644cfbd78) (nl 85763141 0x26624cfbd78 0x25614cfbd78)) (N 85763170 (nl 85763143 0x26624cfbd78 0x134946fbd78) (nl 85763171 0x34434cfbd78 0x26434cfbd78)))))) (N 85765003 (N 85764192 (N 85764076 (N 85763927 (N 85763199 (L 0x16434cfbd78) (nl 85763200 0x25234afbd78 0x26234cfbd78)) (N 85763981 (nl 85763953 0x14e48cfbd78 0x15648cfbd78) (nl 85764075 0x16628cfbd78 0xf11acc97bd78))) (N 85764130 (N 85764102 (nl 85764101 0x11e498fbd78 0x14e28cfbd78) (nl 85764103 0xf12aac97bd78 0x12e298fbd78)) (N 85764188 (nl 85764159 0x14c6c8fbd78 0x24a6c8fbd78) (nl 85764191 0x14e18cfbd78 0xf11a9c97bd78)))) (N 85764939 (N 85764250 (N 85764221 (nl 85764193 0x11e198fbd78 0x141a98cdfd6d) (nl 85764249 0x11ccc8fbd78 0x21acc8fbd78)) (N 85764280 (nl 85764279 0x11a598fbd78 0x11cac8fbd78) (nl 85764309 0x142c3c4bfd3d 0x142a3c4bfd5d))) (N 85764945 (N 85764941 (nl 85764940 0x15628afbd78 0xf132ac97bd78) (nl 85764942 0x136298fbd78 0x14e28afbd78)) (N 85764947 (nl 85764946 0xf11aac97bd78 0x11e298fbd78) (nl 85764975 0x141aa8adfd6d 0x11ccc8fbd78))))) (N 85765812 (N 85765758 (N 85765752 (N 85765004 (L 0x21acc8fbd78) (nl 85765751 0x11a698fbd78 0x156486fbd78)) (N 85765754 (nl 85765753 0xf132cc57bd78 0x136494fbd78) (nl 85765757 0x14e486fbd78 0xf11acc57bd78))) (N 85765785 (N 85765783 (nl 85765759 0x11e494fbd78 0x2c1a594dfd6d) (nl 85765784 0x14e286fbd78 0xf12aac57bd78)) (N 85765787 (nl 85765786 0x12e294fbd78 0xf11aac37bd78) (nl 85765788 0x11e292fbd78 0x142aa86dfd6d)))) (N 85765846 (N 85765841 (N 85765816 (nl 85765814 0x14c6c4fbd78 0x12ccc4fbd78) (nl 85765817 0x11ccc4fbd78 0x11c1a5555fd6d)) (N 85765843 (nl 85765842 0x24a6c4fbd78 0x22acc4fbd78) (nl 85765844 0x192a394fbd78 0x21acc4fbd78))) (N 85766626 (N 85766599 (nl 85766592 0x2c1a594dfd6d 0x15648cfbd78) (nl 85766624 0x15648cfbd78 0x14e28cfbd78)) (N 85766629 (nl 85766628 0x16628cfbd78 0x14e28cfbd78) (nl 85766657 0x141aa8adfd6d 0x11cc8cfbd78)))))))) (N 86471560 (N 85770949 (N 85769149 (N 85767526 (N 85767466 (N 85767433 (N 85766685 (L 0x30ac8cfbd78) (nl 85766686 0x21ac8cfbd78 0x11ac8cfbd78)) (N 85767440 (nl 85767439 0x25644cfbd78 0x25644cfbd78) (nl 85767465 0x11cc4cfbd78 0x24e24cfbd78))) (N 85767494 (N 85767468 (nl 85767467 0x26624cfbd78 0x12ca46fbd78) (nl 85767470 0x24e24cfbd78 0x141ca4adfd6d)) (N 85767498 (nl 85767497 0x30cc4cfbd78 0x21cc4cfbd78) (nl 85767523 0x11cc4cfbd78 0x24a646fbd78)))) (N 85768368 (N 85768310 (N 85768306 (L 0x21ac4cfbd78) (nl 85768309 0x194e28afbd78 0xf11aac97bd78)) (N 85768339 (nl 85768311 0x11e298fbd78 0x2c1e28abfd3d) (nl 85768367 0x11ccc8fbd78 0x21acc8fbd78))) (N 85768485 (N 85768397 (nl 85768396 0x11a698fbd78 0xf11a9c97bd78) (nl 85768484 0x11e198fbd78 0x11cac8fbd78)) (N 85769147 (nl 85768514 0x2c343c2bfd3d 0x2c323c2bfd5d) (nl 85769148 0x194e286fbd78 0xf12aac57bd78))))) (N 85769297 (N 85769235 (N 85769205 (N 85769176 (L 0x12e294fbd78) (nl 85769178 0x14c6c4fbd78 0x12ccc4fbd78)) (N 85769207 (nl 85769206 0x24a6c4fbd78 0x22acc4fbd78) (nl 85769234 0x192a394fbd78 0x491e28afb778))) (N 85769239 (N 85769237 (nl 85769236 0xf12a9c57bd78 0x12e194fbd78) (nl 85769238 0xf11a9c57bd78 0x11e194fbd78)) (N 85769268 (nl 85769267 0x2c32986dfd6d 0x11ccc4fbd78) (nl 85769295 0x1041a5555fd6d 0x21acc4fbd78)))) (N 85770136 (N 85770075 (N 85769326 (nl 85769325 0x141a594dfd6d 0x11c9c4fbd78) (nl 85770046 0x1042a3555fd6d 0x30a698fbd78)) (N 85770080 (nl 85770079 0x14e18cfbd78 0x11e198fbd78) (nl 85770108 0x141a98cdfd6d 0x11c598fbd78))) (N 85770916 (N 85770166 (nl 85770137 0x21a598fbd78 0x11a598fbd78) (nl 85770887 0x191c98cfbd78 0x1a4a34cfbd78)) (N 85770921 (nl 85770919 0x24e14cfbd78 0x21e158fbd78) (nl 85770948 0x141c94cdfd6d 0x21c558fbd78)))))) (N 86466398 (N 86446035 (N 85771848 (N 85771760 (N 85770977 (L 0x11c558fbd78) (nl 85771006 0x21a558fbd78 0x1a1c94cfbd78)) (N 85771790 (nl 85771762 0x1392a3c57b778 0x4436186fbcaf) (nl 85771818 0x11ccc2fbd78 0x21acc2fbd78))) (N 86442009 (N 85772689 (nl 85771849 0x11cac2fbd78 0x104323535fd6d) (nl 85773529 0xdd1c98cfb676 0xde1c94cfb676)) (N 86444411 (nl 86442734 0x11a6c33ef78 0x11a6e13ef78) (nl 86445982 0x1323e13ef78 0x11e24b3ef78)))) (N 86452246 (N 86448737 (N 86446091 (L 0x1361473ef78) (nl 86447200 0x38234d3ef78 0x491a6e13ef78)) (N 86451405 (nl 86450361 0x11a6c33ef78 0x11f04d3ef78) (nl 86452188 0x491a6e13ef78 0x11a5e13ef78))) (N 86466340 (N 86454769 (nl 86453812 0x491a6c33ef78 0x11f04d3ef78) (nl 86466336 0x491a5c53ef78 0x311e1e0bef6c)) (N 86466369 (nl 86466341 0x11f0c8bef78 0x2c2a3c4bef7c) (nl 86466397 0x11c6c2bef78 0x21a6c2bef78))))) (N 86468771 (N 86467899 (N 86467066 (N 86467061 (L 0x11a6c2bef78) (nl 86467065 0x311e2e0bef6c 0x11e2e0bef78)) (N 86467122 (nl 86467094 0x142a3c4bef7c 0x11c6e0bef78) (nl 86467123 0x21a6e0bef78 0x11a6e0bef78))) (N 86468711 (N 86468689 (nl 86468685 0x191e2e0bef78 0x311e4e0bef6c) (nl 86468690 0x11e4e0bef78 0x141a6c2bef7c)) (N 86468740 (nl 86468739 0x191e4e0bef78 0x192e2e0bef78) (nl 86468742 0x191e2e0bef78 0x1362e0bef78)))) (N 86470371 (N 86469530 (N 86468799 (nl 86468798 0x1343e0bef78 0x3126e0bef78) (nl 86468800 0x2323e0bef78 0x1323e0bef78)) (N 86469639 (nl 86469583 0x11e28abef78 0x136186bef78) (nl 86470370 0x38238cbef78 0x21e24abef78))) (N 86470451 (N 86470423 (nl 86470422 0x11e24abef78 0x38624cbef78) (nl 86470424 0x236146bef78 0x136146bef78)) (N 86471382 (nl 86470480 0x38434cbef78 0x38234cbef78) (nl 86471473 0x311e1e0bef6c 0x11f0c8bef78))))))) (N 87176051 (N 86476606 (N 86474746 (N 86473066 (N 86472227 (N 86471589 (L 0x491c6e0bef78) (nl 86472220 0x491a6e0bef78 0x191e2e0bef78)) (N 86473039 (nl 86473032 0x11f0c8bef78 0x191e4e0bef78) (nl 86473064 0x11f0c4bef78 0x311e1e0bef6c))) (N 86473122 (N 86473069 (nl 86473068 0x12f0c4bef78 0x11f0c4bef78) (nl 86473097 0x2c2a3c4bef7c 0x11c6c2bef78)) (N 86473126 (nl 86473125 0x3826c4bef78 0x21a6c2bef78) (nl 86473909 0x11a6c2bef78 0x11f08cbef78)))) (N 86476430 (N 86475591 (N 86474749 (L 0x30f04cbef78) (nl 86474750 0x21f04cbef78 0x11f04cbef78)) (N 86475794 (nl 86475765 0x11f0c8bef78 0x491c6e0bef78) (nl 86476428 0x491a6e0bef78 0x311e1e0bef6c))) (N 86476520 (N 86476515 (nl 86476486 0x12f0c4bef78 0x30a6e0bef78) (nl 86476519 0x311e2e0bef6c 0x11f0c4bef78)) (N 86476576 (nl 86476548 0x2c36146fa7fc 0x11c5e0bef78) (nl 86476577 0x21a5e0bef78 0x11a5e0bef78))))) (N 87174346 (N 87173620 (N 86478201 (N 86477360 (L 0x491c6c2bef78) (nl 86478200 0x11f08cbef78 0x21f04cbef78)) (N 86479129 (nl 86479042 0x11f04cbef78 0x11f0c2bef78) (nl 87173617 0x491c5c4bef78 0x321e1e0bdf6c))) (N 87173650 (N 87173622 (nl 87173621 0x21f0c8bdf78 0x11f08cbdf78) (nl 87173649 0x2c2c3c4bdf7c 0x21c6c2bdf78)) (N 87174342 (nl 87173678 0x11c6c2bdf78 0x21a6c2bdf78) (nl 87174345 0x321e2e0bdf6c 0x21e2e0bdf78)))) (N 87175970 (N 87174403 (N 87174374 (nl 87174347 0x11e18cbdf78 0x142c3c4bdf7c) (nl 87174375 0x21c6e0bdf78 0x11c6e0bdf78)) (N 87175966 (nl 87175180 0x21a6e0bdf78 0x1a1e2e0bdf78) (nl 87175969 0x321e4e0bdf6c 0x21e4e0bdf78))) (N 87176021 (N 87175992 (nl 87175971 0x491f08cbdf78 0x141c6c2bdf7c) (nl 87176020 0x1a1e4e0bdf78 0x1a2e2e0bdf78)) (N 87176023 (nl 87176022 0x1a1e2e0bdf78 0x2362e0bdf78) (nl 87176050 0x136186bdf78 0x3146e0bdf78)))))) (N 87180374 (N 87178663 (N 87176863 (N 87176080 (N 87176052 (L 0x2343e0bdf78) (nl 87176079 0x1343e0bdf78 0x1a1a6e0bdf78)) (N 87176811 (nl 87176810 0x2323e0bdf78 0x21e28abdf78) (nl 87176862 0x11e28abdf78 0x38628cbdf78))) (N 87177651 (N 87176891 (nl 87176864 0x236186bdf78 0x136186bdf78) (nl 87176920 0x38438cbdf78 0x38238cbdf78)) (N 87177704 (nl 87177703 0x21e24abdf78 0x1a1f04cbdf78) (nl 87177732 0x236146bdf78 0x38434cbdf78)))) (N 87180313 (N 87178841 (N 87178754 (nl 87178753 0x321e1e0bdf6c 0x21f0c8bdf78) (nl 87178840 0x11f08cbdf78 0x4a1c6e0bdf78)) (N 87179507 (nl 87179501 0x491c6e0bdf78 0x1a1e2e0bdf78) (nl 87179508 0x21f0c8bdf78 0x11f08abdf78))) (N 87180346 (N 87180320 (nl 87180319 0x1a1e4e0bdf78 0x21f0c4bdf78) (nl 87180345 0x491f08cbdf78 0x321e1e0bdf6c)) (N 87180348 (nl 87180347 0x22f0c4bdf78 0x12f086bdf78) (nl 87180350 0x21f0c4bdf78 0x2c2c3c4bdf7c))))) (N 87183710 (N 87181190 (N 87180403 (N 87180377 (L 0x3846c4bdf78) (nl 87180378 0x21c6c2bdf78 0x11c6c2bdf78)) (N 87181186 (nl 87180406 0x321a5e0bdf6c 0x21a6c2bdf78) (nl 87181189 0x30f08cbdf78 0x21f08cbdf78))) (N 87182872 (N 87182030 (nl 87182027 0x11f08cbdf78 0x321f04cbdf6c) (nl 87182871 0x21f04cbdf78 0x21f0c8bdf78)) (N 87183046 (nl 87183045 0x191e28abdf78 0x4a1c6e0bdf78) (nl 87183709 0x491c6e0bdf78 0x321e1e0bdf6c)))) (N 87183829 (N 87183796 (N 87183738 (nl 87183711 0x22f0c4bdf78 0x192e286bdf78) (nl 87183767 0x30c6e0bdf78 0x321a5e0bdf6c)) (N 87183801 (nl 87183799 0x321e2e0bdf6c 0x21f0c4bdf78) (nl 87183828 0x2c36186f97fc 0x21c5e0bdf78))) (N 87184641 (N 87183886 (nl 87183857 0x11c5e0bdf78 0x21a5e0bdf78) (nl 87184640 0x4a1c6c2bdf78 0x21f08cbdf78)) (N 87186322 (nl 87185481 0x11f08cbdf78 0x21f04cbdf78) (nl 87186409 0x21f0c2bdf78 0x4a1c5c4bdf78))))))))))

set_option maxRecDepth 200000 in
private def wTree5 : WTree := N 106957129 (N 106257676 (N 106230644 (N 106226323 (N 106222962 (N 106222126 (N 106221484 (N 106221401 (N 106221397 (L 0xa91a699ebd78) (nl 106221399 0x311ac8debd78 0x12ac87ebd78)) (N 106221428 (L 0x11ac8debd78) (nl 106221457 0x12aa87ebd78 0x1646c5e9df8))) (N 106222118 (N 106221485 (L 0x14a687ebd78) (nl 106221486 0x2626c5e9df8 0x12ac87ebd78)) (N 106222122 (L 0x192ac87ebd78) (nl 106222124 0x311ac8bebd78 0x192ac87ebd78)))) (N 106222930 (N 106222209 (N 106222153 (L 0x11ac8debd78) (nl 106222182 0x192aa87ebd78 0x12c3e1addf8)) (N 106222210 (L 0x14a38debd78) (nl 106222211 0x22a3e1addf8 0x16238debd78))) (N 106222938 (N 106222934 (L 0x312ac87ebd78) (nl 106222936 0x311ac8debd78 0x311ac8debd78)) (N 106222959 (L 0x11ac8bebd78) (nl 106222960 0x312ac87ebd78 0x191ac8bebd78))))) (N 106224618 (N 106223048 (N 106223020 (N 106222988 (L 0x191ac8bebd78) (nl 106222991 0x16238bebd78 0x191aa8bebd78)) (N 106223046 (L 0x1646c3e9df8) (nl 106223047 0x16238bebd78 0x15238bebd78))) (N 106223800 (N 106223049 (L 0x2626c3e9df8) (nl 106223777 0x16238bebd78 0x12ac87ebd78)) (N 106223803 (L 0x162587ebd78) (nl 106223887 0x132c87ebd78 0x162687ebd78)))) (N 106225482 (N 106225457 (N 106224644 (L 0x12ac87ebd78) (nl 106224728 0x132c87ebd78 0x16238debd78)) (N 106225458 (L 0x14c647ebd78) (nl 106225459 0xf12ac87ebd78 0x12cc47ebd78))) (N 106225485 (N 106225483 (L 0x164547ebd78) (nl 106225484 0x154547ebd78 0xf132c87ebd78)) (N 106225540 (nl 106225511 0x134c47ebd78 0x16434debd78) (nl 106225569 0x16434debd78 0x26234debd78)))))) (N 106227374 (N 106227283 (N 106226592 (N 106226561 (N 106226443 (L 0x6162587ebd78) (nl 106226445 0x311a599ebd78 0x311a599ebd78)) (N 106226564 (L 0x3132399ebd78) (nl 106226590 0x729c9eb9f8 0x1645c5e9df8))) (N 106226621 (N 106226619 (L 0x1545c9e9df8) (nl 106226620 0x311a699ebd78 0x2525c9e9df8)) (N 106227280 (L 0x11a599ebd78) (nl 106227281 0x792ac87ebd78 0x191a599ebd78)))) (N 106227318 (N 106227288 (N 106227284 (L 0x191a599ebd78) (nl 106227286 0x311a599ebd78 0x311a599ebd78)) (N 106227289 (L 0x11ac8bebd78) (nl 106227315 0x72cc3eb9f8 0x192a399ebd78))) (N 106227371 (N 106227344 (L 0x72ac9eb9f8) (nl 106227346 0x1646c3e9df8 0x1546c9e9df8)) (N 106227372 (L 0x311a599ebd78) (nl 106227373 0x2626c3e9df8 0x192a399ebd78))))) (N 106229055 (N 106228213 (N 106228127 (N 106227375 (L 0x2526c9e9df8) (nl 106228121 0x11a699ebd78 0x494b18d9f76c)) (N 106228130 (L 0x12ac87ebd78) (nl 106228185 0x72cc5eb9f8 0x1646c5e9df8))) (N 106228970 (N 106228214 (L 0x2626c5e9df8) (nl 106228968 0x192a395ebd78 0x12ac87ebd78)) (N 106228997 (L 0x11ac8debd78) (nl 106229053 0x12aa87ebd78 0x14a687ebd78)))) (N 106229811 (N 106229808 (N 106229803 (L 0x12ac87ebd78) (nl 106229807 0x494d14d9f76c 0x311c559ebd78)) (N 106229809 (L 0xf12ac87ebd78) (nl 106229810 0x12cc47ebd78 0xf11ac8debd78))) (N 106229865 (N 106229837 (L 0x11cc4debd78) (nl 106229838 0xf12aa87ebd78 0x12ca47ebd78)) (N 106229894 (nl 106229867 0x14c647ebd78 0x12cc47ebd78) (nl 106229895 0x24a647ebd78 0x22ac47ebd78))))))) (N 106248192 (N 106233318 (N 106230795 (N 106230708 (N 106230652 (N 106230648 (L 0x1b2494be9df8) (nl 106230650 0x311a599ebd78 0x311a599ebd78)) (N 106230653 (L 0x191a599ebd78) (nl 106230679 0x185a5c9ebd78 0x192a399ebd78))) (N 106230737 (N 106230735 (L 0x14c6c9e9df8) (nl 106230736 0x311a599ebd78 0x24a6c9e9df8)) (N 106230766 (L 0x192a399ebd78) (nl 106230769 0x3132399ebd78 0x30723c9ebd78)))) (N 106231665 (N 106230825 (N 106230797 (L 0x14c5c9e9df8) (nl 106230824 0x11c5e1addf8 0x311a699ebd78)) (N 106230826 (L 0x21a5e1addf8) (nl 106231636 0x11a599ebd78 0x1645c5e9df8))) (N 106232508 (N 106232448 (L 0x311a693ebd78) (nl 106232506 0x3132399ebd78 0x192ac87ebd78)) (N 106233288 (L 0x11a599ebd78) (nl 106233289 0x12132399ebd78 0x3134359ebd78))))) (N 106246513 (N 106235871 (N 106234159 (N 106233320 (L 0x192cc47ebd78) (nl 106233348 0x11c559ebd78 0x21a559ebd78)) (N 106235029 (L 0x1645c3e9df8) (nl 106235031 0x311a699ebd78 0x11a599ebd78))) (N 106245817 (N 106245788 (L 0x21a559ebd78) (nl 106245790 0x12acc57bd78 0x11acc97bd78)) (N 106245873 (L 0x12aac97bd78) (nl 106245875 0x14a6c97bd78 0x12acc57bd78)))) (N 106247327 (N 106246598 (N 106246515 (L 0x12a9c97bd78) (nl 106246542 0x11acc97bd78 0x12aac97bd78)) (N 106246600 (L 0x14a6c97bd78) (nl 106247325 0x14a6c97bd78 0x12aac97bd78))) (N 106247435 (N 106247351 (L 0x11acc97bd78) (nl 106247380 0x1329c97bd78 0x132ac97bd78)) (N 106247438 (nl 106247436 0x1626c37bd78 0x1526c97bd78) (nl 106248166 0x1526c97bd78 0x12acc57bd78)))))) (N 106252603 (N 106251008 (N 106249874 (N 106249848 (N 106248276 (L 0x132cc57bd78) (nl 106249846 0x1626c57bd78 0x14e44d7bd78)) (N 106249871 (L 0x14e44d7bd78) (nl 106249872 0x16614d7bd78 0x15644d7bd78))) (N 106250834 (N 106249900 (L 0x15644d7bd78) (nl 106249958 0x16624d7bd78 0x34234d7bd78)) (N 106250950 (L 0x12acc57bd78) (nl 106250952 0x12a9c97bd78 0x11a9c97bd78)))) (N 106251760 (N 106251677 (N 106251010 (L 0x12a9c97bd78) (nl 106251672 0x11acc97bd78 0x132cc37bd78)) (N 106251704 (L 0x11acc97bd78) (nl 106251706 0x12aac97bd78 0x11aac97bd78))) (N 106252516 (N 106251762 (L 0x14a6c97bd78) (nl 106251764 0x12aac97bd78 0x11acc97bd78)) (N 106252545 (nl 106252518 0x12acc57bd78 0x11acc57bd78) (nl 106252601 0x12aac57bd78 0x14a6c57bd78))))) (N 106255041 (N 106254225 (N 106254196 (N 106253444 (L 0x12acc57bd78) (nl 106254192 0x12ac877bd78 0x1664477bd78)) (N 106254198 (L 0x14e44d7bd78) (nl 106254200 0x14e44d7bd78 0x15644d7bd78))) (N 106254283 (N 106254227 (L 0x14e24d7bd78) (nl 106254256 0x16624d7bd78 0x12cc477bd78)) (N 106254284 (L 0x30ac4d7bd78) (nl 106254285 0x22ac477bd78 0x12ac477bd78)))) (N 106255215 (N 106255126 (N 106255068 (L 0x11acc97bd78) (nl 106255124 0x12aac97bd78 0x14a6c97bd78)) (N 106255155 (L 0x12aac97bd78) (nl 106255157 0x12a9c97bd78 0x11a9c97bd78))) (N 106256054 (N 106255273 (L 0x11acc97bd78) (nl 106255996 0x11aac97bd78 0x12a9c57bd78)) (N 106256895 (nl 106256056 0x12acc57bd78 0x11acc57bd78) (nl 106256897 0x192ac877bd78 0x11a5997bd78)))))))) (N 106275397 (N 106271766 (N 106270263 (N 106270171 (N 106257737 (N 106257707 (N 106257678 (L 0x14e14d7bd78) (nl 106257680 0x12e1597bd78 0x11e1597bd78)) (N 106257709 (L 0x192cc477bd78) (nl 106257736 0x11c5597bd78 0x192ac477bd78))) (N 106258579 (N 106258519 (L 0x21a5597bd78) (nl 106258577 0x312aac57bd78 0x12acc37bd78)) (N 106259420 (L 0x11acc37bd78) (nl 106260260 0x11a5997bd78 0x21a5597bd78)))) (N 106270204 (N 106270177 (N 106270175 (L 0x166486fbd78) (nl 106270176 0x14e48cfbd78 0xf12acc57bd78)) (N 106270178 (L 0x14e48cfbd78) (nl 106270179 0xf11acc97bd78 0x15648cfbd78))) (N 106270233 (N 106270205 (L 0x14e28cfbd78) (nl 106270206 0xf12aac97bd78 0x16628cfbd78)) (N 106270235 (L 0x14c6c8fbd78) (nl 106270262 0x12ccc4fbd78 0x24a6c8fbd78))))) (N 106270960 (N 106270903 (N 106270900 (N 106270264 (L 0x22acc4fbd78) (nl 106270896 0x12ac86fbd78 0x16618cfbd78)) (N 106270901 (L 0x14e48cfbd78) (nl 106270902 0xf12a9c97bd78 0x14e48cfbd78))) (N 106270930 (N 106270904 (L 0xf11acc97bd78) (nl 106270929 0x15648cfbd78 0x14e28cfbd78)) (N 106270931 (L 0xf12aac97bd78) (nl 106270958 0x16628cfbd78 0x14c6c8fbd78)))) (N 106271713 (N 106270989 (N 106270987 (L 0x14c6c8fbd78) (nl 106270988 0x24a6c8fbd78 0x24a6c8fbd78)) (N 106271708 (L 0x16238cfbd78) (nl 106271712 0x16628afbd78 0x14e48afbd78))) (N 106271716 (N 106271714 (L 0xf12aac97bd78) (nl 106271715 0x14e48afbd78 0xf11acc97bd78)) (N 106271739 (nl 106271738 0x15648afbd78 0x15648afbd78) (nl 106271740 0xf1329c97bd78 0x15648afbd78)))))) (N 106273420 (N 106272554 (N 106271798 (N 106271769 (N 106271767 (L 0x16628afbd78) (nl 106271768 0x15628afbd78 0xf132ac97bd78)) (N 106271795 (L 0x16628afbd78) (nl 106271796 0x1646c2fbd78 0x1546c8fbd78))) (N 106271826 (N 106271824 (L 0x1546c8fbd78) (nl 106271825 0x2626c2fbd78 0x2526c8fbd78)) (N 106271827 (L 0x2526c8fbd78) (nl 106272553 0x16238afbd78 0x14e486fbd78)))) (N 106272607 (N 106272579 (N 106272555 (L 0xf12acc57bd78) (nl 106272578 0x166486fbd78 0x166486fbd78)) (N 106272580 (L 0x156486fbd78) (nl 106272581 0xf132cc57bd78 0x166486fbd78))) (N 106273394 (N 106272636 (L 0x166286fbd78) (nl 106272665 0x1646c4fbd78 0x2626c4fbd78)) (N 106273396 (L 0x14e48cfbd78) (nl 106273419 0x14e48cfbd78 0x16618cfbd78))))) (N 106274318 (N 106274237 (N 106273506 (N 106273422 (L 0x15648cfbd78) (nl 106273448 0x15648cfbd78 0x16628cfbd78)) (N 106274235 (L 0x34238cfbd78) (nl 106274236 0x24e44cfbd78 0x24e44cfbd78))) (N 106274262 (N 106274260 (L 0x12cc46fbd78) (nl 106274261 0x26614cfbd78 0x25644cfbd78)) (N 106274263 (L 0x25644cfbd78) (nl 106274289 0x134c46fbd78 0x26624cfbd78)))) (N 106275337 (N 106275221 (N 106274347 (L 0x34434cfbd78) (nl 106275101 0x26234cfbd78 0x16618cfbd78)) (N 106275222 (L 0x14e48cfbd78) (nl 106275223 0xf12acc57bd78 0x12e494fbd78))) (N 106275340 (N 106275338 (L 0x14e18cfbd78) (nl 106275339 0xf12a9c97bd78 0x12e198fbd78)) (N 106275368 (nl 106275341 0xf11a9c97bd78 0x11e198fbd78) (nl 106275370 0x12c9c8fbd78 0x11ccc8fbd78))))))) (N 106278643 (N 106276906 (N 106276095 (N 106276065 (N 106276060 (N 106275398 (L 0x311a698fbd78) (nl 106276059 0x21acc8fbd78 0x15648afbd78)) (N 106276061 (L 0xf132cc37bd78) (nl 106276062 0x136492fbd78 0x14e48afbd78))) (N 106276092 (N 106276066 (L 0xf11acc97bd78) (nl 106276091 0x11e498fbd78 0x14e28afbd78)) (N 106276093 (L 0xf12aac97bd78) (nl 106276094 0x12e298fbd78 0xf11aac97bd78)))) (N 106276151 (N 106276124 (N 106276120 (L 0x11e298fbd78) (nl 106276122 0x14c6c8fbd78 0x12cac8fbd78)) (N 106276149 (L 0x11ccc8fbd78) (nl 106276150 0x24a6c8fbd78 0x22aac8fbd78))) (N 106276903 (N 106276152 (L 0x192a398fbd78) (nl 106276899 0x21acc8fbd78 0x166486fbd78)) (N 106276904 (L 0x14e486fbd78) (nl 106276905 0xf12acc57bd78 0x12e494fbd78))))) (N 106277773 (N 106276990 (N 106276934 (N 106276907 (L 0xf11acc57bd78) (nl 106276933 0x11e494fbd78 0xf12aac57bd78)) (N 106276961 (L 0x12e294fbd78) (nl 106276963 0x14c6c4fbd78 0x12ccc4fbd78))) (N 106277744 (N 106276991 (L 0x24a6c4fbd78) (nl 106277740 0x22acc4fbd78 0x166486fbd78)) (N 106277746 (L 0x14e48cfbd78) (nl 106277748 0x14e48cfbd78 0x15648cfbd78)))) (N 106278581 (N 106277831 (N 106277775 (L 0x14e28cfbd78) (nl 106277804 0x16628cfbd78 0x12cc86fbd78)) (N 106277832 (L 0x30ac8cfbd78) (nl 106277833 0x22ac86fbd78 0x12ac86fbd78))) (N 106278587 (N 106278585 (L 0x266446fbd78) (nl 106278586 0x24e44cfbd78 0x24e44cfbd78)) (N 106278614 (nl 106278588 0x12cc46fbd78 0x25644cfbd78) (nl 106278615 0x24e24cfbd78 0x26624cfbd78)))))) (N 106280414 (N 106279513 (N 106279430 (N 106278673 (N 106278644 (L 0x30cc4cfbd78) (nl 106278645 0x22cc46fbd78 0x12cc46fbd78)) (N 106279426 (L 0x22ac46fbd78) (nl 106279429 0x194e48afbd78 0xf11acc97bd78))) (N 106279457 (N 106279455 (L 0x11e498fbd78) (nl 106279456 0x194e28afbd78 0xf12aac97bd78)) (N 106279484 (L 0x12e298fbd78) (nl 106279486 0x14c6c8fbd78 0x12cac8fbd78)))) (N 106279545 (N 106279542 (N 106279514 (L 0x24a6c8fbd78) (nl 106279515 0x22aac8fbd78 0x192a398fbd78)) (N 106279543 (L 0x311e298fbd78) (nl 106279544 0xf12a9c97bd78 0x12e198fbd78))) (N 106279603 (N 106279546 (L 0xf11a9c97bd78) (nl 106279575 0x11e198fbd78 0x11ccc8fbd78)) (N 106280384 (nl 106279633 0x21acc8fbd78 0x11cac8fbd78) (nl 106280385 0xf12a9c57bd78 0x12e194fbd78))))) (N 106282068 (N 106281255 (N 106281224 (N 106280416 (L 0x12ccc4fbd78) (nl 106280444 0x11ccc4fbd78 0x21acc4fbd78)) (N 106281226 (L 0x14e18cfbd78) (nl 106281228 0x12e198fbd78 0x11e198fbd78))) (N 106281285 (N 106281257 (L 0x192cc86fbd78) (nl 106281284 0x11c598fbd78 0x192ac86fbd78)) (N 106282065 (L 0x21a598fbd78) (nl 106282066 0x24e14cfbd78 0x22e158fbd78)))) (N 106282939 (N 106282097 (N 106282095 (L 0x21e158fbd78) (nl 106282096 0x1a2cc46fbd78 0x192cc46fbd78)) (N 106282907 (L 0x21c558fbd78) (nl 106282937 0x1212aac57bd78 0x12ccc2fbd78))) (N 106283808 (N 106282967 (L 0x11ccc2fbd78) (nl 106283780 0x21acc2fbd78 0x11c598fbd78)) (N 106953881 (nl 106953156 0x21a598fbd78 0x192a3e13ef78) (nl 106954719 0x12a3e13ef78 0x1323e13ef78))))))))) (N 107688880 (N 106985870 (N 106979862 (N 106977545 (N 106963337 (N 106961481 (N 106958291 (N 106957155 (L 0x12e2473ef78) (nl 106957239 0x1361473ef78 0x38234d3ef78)) (N 106959045 (L 0x11a5c53ef78) (nl 106959884 0x11a6c33ef78 0x192a3e13ef78))) (N 106962496 (N 106961508 (L 0x11f04d3ef78) (nl 106961564 0x12f0473ef78 0x3826473ef78)) (N 106962554 (L 0x11a5e13ef78) (nl 106963335 0x491a6e13ef6c 0x311a6e13ef78)))) (N 106977461 (N 106965860 (N 106964959 (L 0x11a5e13ef78) (nl 106964961 0x192f0473ef78 0x11f04d3ef78)) (N 106977456 (L 0x11a5e13ef78) (nl 106977460 0x311e4e0bef78 0x11f0c8bef78))) (N 106977516 (N 106977485 (L 0x2c1a5c4beefa) (nl 106977487 0x311e1e0bef78 0x12f0c4bef78)) (N 106977543 (L 0x192c3e0bef78) (nl 106977544 0x3826c4bef78 0x1a2a3e0bef78))))) (N 106978998 (N 106978241 (N 106978186 (N 106978181 (L 0x192a3e0bef78) (nl 106978185 0x311e4e0bef78 0x11e4e0bef78)) (N 106978210 (L 0x141a5c4beefa) (nl 106978212 0x311e2e0bef78 0x12e2e0bef78))) (N 106978270 (N 106978268 (L 0x12c3e0bef78) (nl 106978269 0x30a6e0bef78 0x22a3e0bef78)) (N 106978993 (L 0x12a3e0bef78) (nl 106978997 0x311f0c8bef78 0x11e4e0bef78)))) (N 106979106 (N 106979048 (N 106979019 (L 0x141a6c2beefa) (nl 106979047 0x191e4e0bef78 0x192e2e0bef78)) (N 106979050 (L 0x191e2e0bef78) (nl 106979079 0x1362e0bef78 0x1343e0bef78))) (N 106979834 (N 106979107 (L 0x3126e0bef78) (nl 106979108 0x2323e0bef78 0x1323e0bef78)) (N 106979859 (nl 106979836 0x311e4e0bef78 0x12e2e0bef78) (nl 106979860 0x312e2e0bef78 0x191e4e0bef78)))))) (N 106983347 (N 106981570 (N 106981516 (N 106980677 (N 106979888 (L 0x1361e0bef78) (nl 106979946 0x192e2e0bef78 0x3223e0bef78)) (N 106980703 (L 0x12e286bef78) (nl 106980787 0x136186bef78 0x38238cbef78))) (N 106981542 (N 106981517 (L 0x38624cbef78) (nl 106981518 0x22e246bef78 0x12e246bef78)) (N 106981543 (L 0x38614cbef78) (nl 106981544 0x236146bef78 0x136146bef78)))) (N 106982622 (N 106982502 (N 106981599 (L 0x38624cbef78) (nl 106981628 0x38434cbef78 0x38234cbef78)) (N 106982618 (L 0x311e4e0bef78) (nl 106982620 0x311e2e0bef78 0x12f0c4bef78))) (N 106982679 (N 106982623 (L 0x11f0c8bef78) (nl 106982651 0x141e14cfa7f9 0x11c5c4bef78)) (N 106982680 (L 0x21a5c4bef78) (nl 106983340 0x11a5c4bef78 0x191e4e0bef78))))) (N 106984188 (N 106983430 (N 106983376 (N 106983372 (L 0x11f0c8bef78) (nl 106983374 0x311f0c8bef78 0x12f0c2bef78)) (N 106983377 (L 0x11f0c8bef78) (nl 106983405 0x141e24afa7f9 0x11c6c2bef78))) (N 106984180 (N 106983433 (L 0x3826c2bef78) (nl 106983434 0x21a6c2bef78 0x11a6c2bef78)) (N 106984184 (L 0x192e1e0bef78) (nl 106984186 0x311e4e0bef78 0x12f0c4bef78)))) (N 106984272 (N 106984215 (N 106984189 (L 0x11f0c4bef78) (nl 106984213 0x2c1a5c4beefa 0x311e1e0bef78)) (N 106984244 (L 0x12f0c4bef78) (nl 106984271 0x192c3e0bef78 0x3826c4bef78))) (N 106985056 (N 106984273 (L 0x1a2a3e0bef78) (nl 106985029 0x192a3e0bef78 0x11f08cbef78)) (N 106985866 (nl 106985112 0x12f086bef78 0x382686bef78) (nl 106985869 0x30f04cbef78 0x21f04cbef78))))))) (N 107685462 (N 106987725 (N 106986828 (N 106986711 (N 106985897 (N 106985895 (L 0x11f04cbef78) (nl 106985896 0x30f04cbef78 0x22f046bef78)) (N 106985924 (L 0x12f046bef78) (nl 106985953 0x384646bef78 0x382646bef78))) (N 106986794 (N 106986736 (L 0x11f0c8bef78) (nl 106986738 0x311f0c8bef78 0x192e2c2bef78)) (N 106986823 (L 0x30a6e0bef78) (nl 106986827 0x311e2c8bef78 0x11f0c8bef78)))) (N 106987666 (N 106986885 (N 106986856 (L 0x441e24afa7f9) (nl 106986884 0x11c5e0bef78 0x21a5e0bef78)) (N 106986914 (L 0x11a5e0bef78) (nl 106987664 0x491c6e0bef6c 0x311e2e0bef78))) (N 106987695 (N 106987668 (L 0x12f0c4bef78) (nl 106987669 0x11f0c4bef78 0x2c36146fa7f9)) (N 106987697 (L 0x311c6e0bef78) (nl 106987724 0x11c5e0bef78 0x311a6e0bef78))))) (N 106990248 (N 106989349 (N 106989346 (N 106988507 (L 0x21a5e0bef78) (nl 106988509 0x192f086bef78 0x11f08cbef78)) (N 106989347 (L 0x30f04cbef78) (nl 106989348 0x1a2f046bef78 0x192f046bef78))) (N 106990191 (N 106990187 (L 0x21f04cbef78) (nl 106990189 0x311e1c4bef78 0x12f0c2bef78)) (N 106990192 (L 0x11f0c2bef78) (nl 106990220 0x4436146fa7f9 0x11c5e0bef78)))) (N 107684767 (N 107684741 (N 107684737 (L 0x21a5e0bef78) (nl 107684740 0x321e4e0bdf78 0x21f0c8bdf78)) (N 107684742 (L 0x11f08cbdf78) (nl 107684766 0x2c1c5c4bdefa 0x321e1e0bdf78))) (N 107684796 (N 107684768 (L 0x22f0c4bdf78) (nl 107684795 0x12f086bdf78 0x3846c4bdf78)) (N 107684824 (nl 107684797 0x1a2c3e0bdf78 0x192c3e0bdf78) (nl 107684825 0x321a5e0bdf78 0x1a2a3e0bdf78)))))) (N 107686388 (N 107686274 (N 107685493 (N 107685467 (N 107685465 (L 0x321e4e0bdf78) (nl 107685466 0x21e4e0bdf78 0x11e18cbdf78)) (N 107685491 (L 0x141c5c4bdefa) (nl 107685492 0x321e2e0bdf78 0x22e2e0bdf78))) (N 107685522 (N 107685520 (L 0x192f086bdf78) (nl 107685521 0x30c6e0bdf78 0x22c3e0bdf78)) (N 107685549 (L 0x12c3e0bdf78) (nl 107685550 0x321a6e0bdf78 0x22a3e0bdf78)))) (N 107686329 (N 107686279 (N 107686277 (L 0x321f0c8bdf78) (nl 107686278 0x21e4e0bdf78 0x11e28abdf78)) (N 107686300 (L 0x141c6c2bdefa) (nl 107686328 0x1a1e4e0bdf78 0x1a2e2e0bdf78))) (N 107686358 (N 107686330 (L 0x1a1e2e0bdf78) (nl 107686331 0x2362e0bdf78 0x191f08abdf78)) (N 107686360 (nl 107686359 0x3146e0bdf78 0x2343e0bdf78) (nl 107686387 0x1343e0bdf78 0x1a1a6e0bdf78))))) (N 107687957 (N 107687142 (N 107687117 (N 107687115 (L 0x2323e0bdf78) (nl 107687116 0x321e4e0bdf78 0x22e2e0bdf78)) (N 107687140 (L 0x12e286bdf78) (nl 107687141 0x322e2e0bdf78 0x1a1e4e0bdf78))) (N 107687198 (N 107687143 (L 0x2361e0bdf78) (nl 107687169 0x136186bdf78 0x1a2e2e0bdf78)) (N 107687227 (L 0x3243e0bdf78) (nl 107687956 0x622a3e0bdf78 0x38628cbdf78)))) (N 107688039 (N 107687983 (N 107687958 (L 0x22e286bdf78) (nl 107687982 0x12e286bdf78 0x38618cbdf78)) (N 107687984 (L 0x236186bdf78) (nl 107688010 0x136186bdf78 0x38628cbdf78))) (N 107688798 (N 107688068 (L 0x38438cbdf78) (nl 107688797 0x38238cbdf78 0x321f04cbdf78)) (N 107688824 (nl 107688823 0x22e246bdf78 0x1a1f04cbdf78) (nl 107688851 0x236146bdf78 0x1a2f046bdf78)))))))) (N 127500495 (N 107694017 (N 107691465 (N 107690628 (N 107689904 (N 107689900 (N 107689783 (L 0x38434cbdf78) (nl 107689899 0x321e4e0bdf78 0x321e2e0bdf78)) (N 107689901 (L 0x22f0c4bdf78) (nl 107689902 0x612f086bdf78 0x21f0c8bdf78))) (N 107689960 (N 107689931 (L 0x141e18cf97f9) (nl 107689932 0x21c5c4bdf78 0x11c5c4bdf78)) (N 107690621 (L 0x21a5c4bdf78) (nl 107690627 0x1a1e4e0bdf78 0x21f0c8bdf78)))) (N 107690682 (N 107690655 (N 107690653 (L 0x11f08abdf78) (nl 107690654 0x321f0c8bdf78 0x22f0c2bdf78)) (N 107690656 (L 0x311f08cbdf78) (nl 107690658 0x21f0c8bdf78 0x141e28af97f9))) (N 107690711 (N 107690685 (L 0x3846c2bdf78) (nl 107690686 0x21c6c2bdf78 0x11c6c2bdf78)) (N 107690714 (L 0x321a5c4bdf78) (nl 107691461 0x21a6c2bdf78 0x1a2e1e0bdf78))))) (N 107692309 (N 107691495 (N 107691468 (N 107691466 (L 0x321e4e0bdf78) (nl 107691467 0x22f0c4bdf78 0x12f086bdf78)) (N 107691470 (L 0x21f0c4bdf78) (nl 107691494 0x2c1c5c4bdefa 0x321e1e0bdf78))) (N 107691525 (N 107691523 (L 0x22f0c4bdf78) (nl 107691524 0x3846c4bdf78 0x1a2c3e0bdf78)) (N 107691553 (L 0x192c3e0bdf78) (nl 107692306 0x1a2a3e0bdf78 0x30f08cbdf78)))) (N 107692393 (N 107692336 (N 107692310 (L 0x21f08cbdf78) (nl 107692335 0x11f08cbdf78 0x30f08cbdf78)) (N 107692337 (L 0x22f086bdf78) (nl 107692364 0x12f086bdf78 0x384686bdf78))) (N 107693177 (N 107693147 (L 0x382686bdf78) (nl 107693150 0x321e14cbdf78 0x21f04cbdf78)) (N 107693991 (nl 107693205 0x22f046bdf78 0x384646bdf78) (nl 107693992 0x21f0c8bdf78 0xa91e18cbdf78)))))) (N 107697500 (N 107694945 (N 107694107 (N 107694046 (N 107694018 (L 0x321f0c8bdf78) (nl 107694019 0x1a2e2c2bdf78 0x311f08abdf78)) (N 107694075 (L 0x30c6e0bdf78) (nl 107694104 0x4a1a5e0bdf6c 0x321e2c8bdf78))) (N 107694137 (N 107694109 (L 0x21f0c8bdf78) (nl 107694136 0x441e28af97f9 0x21c5e0bdf78)) (N 107694165 (L 0x11c5e0bdf78) (nl 107694194 0x21a5e0bdf78 0x4a1c6e0bdf6c)))) (N 107695786 (N 107694975 (N 107694946 (L 0x321e2e0bdf78) (nl 107694948 0x22f0c4bdf78 0x21f0c4bdf78)) (N 107694976 (L 0x321c6e0bdf78) (nl 107694977 0x311c6e0bdf78 0x21c5e0bdf78))) (N 107695789 (N 107695787 (L 0x30f08cbdf78) (nl 107695788 0x1a2f086bdf78 0x192f086bdf78)) (N 107697469 (nl 107696628 0x21f08cbdf78 0x1a2f046bdf78) (nl 107697471 0x22f0c2bdf78 0x21f0c2bdf78))))) (N 127491095 (N 127489417 (N 127488692 (N 127488609 (L 0x21c5e0bdf78) (nl 127488636 0x11e4c4bef5c 0x12e2c4bef5c)) (N 127489334 (L 0x30a6c4bef5c) (nl 127489361 0x11e1c8bef5c 0x12e2c4bef5c))) (N 127490255 (N 127490146 (L 0x30a6c4bef5c) (nl 127490199 0x11e2c8bef5c 0x1362c2bef5c)) (N 127490985 (L 0x3126c2bef5c) (nl 127491011 0x12e2c4bef5c 0x1361c4bef5c)))) (N 127495337 (N 127492719 (N 127492665 (L 0x3223c4bef5c) (nl 127492691 0x30e24cbef5c 0x31614cbef5c)) (N 127493771 (L 0x326246bef5c) (nl 127494525 0x11e1c8bef5c 0x11e2c8bef5c))) (N 127497044 (N 127495364 (L 0x11e4c4bef5c) (nl 127495420 0x12e2c4bef5c 0x30a6c4bef5c)) (N 127498815 (nl 127497976 0x30e24cbef5c 0x11e1c8bef5c) (nl 127498817 0x12e1c4bef5c 0x11e1c4bef5c))))))) (N 128202645 (N 128198265 (N 128196641 (N 128195917 (N 128195890 (N 127501340 (L 0x30e14cbef5c) (nl 128195889 0x311e1c4bef5c 0x21e4c4bdf5c)) (N 128195915 (L 0x191e18cbdf5c) (nl 128195916 0x321e1c8bdf5c 0x22e2c4bdf5c))) (N 128196614 (N 128195944 (L 0x12e286bdf5c) (nl 128195973 0x30c6c4bdf5c 0x321a5c4bdf5c)) (N 128196615 (L 0x21e1c8bdf5c) (nl 128196640 0x11e18cbdf5c 0x321e2c8bdf5c)))) (N 128197478 (N 128196698 (N 128196642 (L 0x22e2c4bdf5c) (nl 128196669 0x192e286bdf5c 0x30c6c4bdf5c)) (N 128197426 (L 0x321a6c2bdf5c) (nl 128197427 0x21e2c8bdf5c 0x11e28abdf5c))) (N 128197507 (N 128197479 (L 0x1a1e2c8bdf5c) (nl 128197480 0x2362c2bdf5c 0x191e28abdf5c)) (N 128197536 (L 0x3146c2bdf5c) (nl 128198264 0x1a1a6c2bdf5c 0x321e4c4bdf5c))))) (N 128199972 (N 128198347 (N 128198291 (N 128198266 (L 0x22e2c4bdf5c) (nl 128198290 0x12e286bdf5c 0x1a1e4c4bdf5c)) (N 128198292 (L 0x2361c4bdf5c) (nl 128198318 0x136186bdf5c 0x1a2e2c4bdf5c))) (N 128199131 (N 128198376 (L 0x3243c4bdf5c) (nl 128199105 0x622a3c4bdf5c 0x30e28cbdf5c)) (N 128199159 (L 0x31618cbdf5c) (nl 128199946 0x326286bdf5c 0x7a1e14cbdf5c)))) (N 128201805 (N 128201051 (N 128200000 (L 0x4a2e246bdf5c) (nl 128201048 0x1a2e246bdf5c 0x321e2c8bdf5c)) (N 128201052 (L 0x21e1c8bdf5c) (nl 128201802 0x11e18cbdf5c 0x321e1c8bdf5c))) (N 128202617 (N 128201806 (L 0x21e2c8bdf5c) (nl 128202614 0x11e28abdf5c 0x321e4c4bdf5c)) (N 128202643 (nl 128202618 0x21e4c4bdf5c 0x491e18cbdf5c) (nl 128202644 0x321e1c4bdf5c 0x22e2c4bdf5c)))))) (N 148708627 (N 128206935 (N 128205256 (N 128203484 (N 128202672 (L 0x12e286bdf5c) (nl 128202701 0x30c6c4bdf5c 0x321a5c4bdf5c)) (N 128204325 (L 0x30e28cbdf5c) (nl 128205166 0x321e14cbdf5c 0x321e1c8bdf5c))) (N 128206095 (N 128205257 (L 0x21e1c8bdf5c) (nl 128206094 0x311e28abdf5c 0x321e2c2bdf5c)) (N 128206096 (L 0x22e1c4bdf5c) (nl 128206097 0x491e28abdf5c 0x21e1c4bdf5c)))) (N 148707065 (N 128208620 (N 128207776 (L 0x30e18cbdf5c) (nl 128208617 0x321e24abdf5c 0x321e1c4bdf5c)) (N 148707038 (L 0x321e1c4bdf5c) (nl 148707064 0x1a1c5c4bdf3c 0x4a1c5c4bdf3c))) (N 148707789 (N 148707093 (L 0x1a2c3c4bdf3c) (nl 148707763 0x321c5c4bdf3c 0x21c5c4bdf3c)) (N 148707818 (nl 148707790 0x4a1c6c2bdf3c 0x22c3c4bdf3c) (nl 148708575 0x321c6c2bdf3c 0x21c6c2bdf3c))))) (N 148712197 (N 148709440 (N 148709413 (N 148708628 (L 0x922c3c4bdf3c) (nl 148708656 0x2343c2bdf3c 0x1a1c6c2bdf3c)) (N 148709414 (L 0x7a1c5c4bdf3c) (nl 148709439 0x622c3c4bdf3c 0x621c5c4bdf3c))) (N 148710254 (N 148709467 (L 0x621c5c4bdf3c) (nl 148709496 0x622c3c4bdf3c 0x622c3c4bdf3c)) (N 148710280 (L 0x7a1e18cbdf3c) (nl 148710308 0x4a2e286bdf3c 0x1a2e286bdf3c)))) (N 148713793 (N 148712954 (N 148712200 (L 0xda1c6c2bdf3c) (nl 148712951 0x92343c2bdf3c 0x4a1c5c4bdf3c)) (N 148713763 (L 0x4a1c5c4bdf3c) (nl 148713766 0x321c5c4bdf3c 0x1a1c5c4bdf3c))) (N 148716315 (N 148713821 (L 0x1a2c3c4bdf3c) (nl 148714633 0x321c5c4bdf3c 0x321e18cbdf3c)) (N 148717244 (nl 148716405 0xc21c5c4bdf3c 0x4a343c2bdf3c) (nl 148718084 0x32343c2bdf3c 0x321e28abdf3c)))))))))

set_option maxRecDepth 200000 in
private def wTreeA : WTree := N 106271717 (N 106235032 (N 106231668 (N 106229812 (nl 106227376 0x88185c9eb5bb 0x881a48beb5bb) (N 106230827 (L 0x842e407eb5bb) (nl 106230885 0x88185c9eb5bb 0x88283c9eb5bb))) (N 106233292 (nl 106232509 0x1182a487eb5bb 0x84a2585eb5eb) (N 106233321 (L 0x1a42c349eb5bb) (nl 106234191 0x88a414deb5eb 0x1a82a487eb5bb)))) (N 106255274 (N 106251765 (nl 106251011 0x84a2583eb5eb 0x80a25c5735eb) (N 106254201 (L 0x80a26c3735eb) (nl 106255216 0x80a6447735eb 0x80925c9735eb))) (N 106258580 (N 106256057 (L 0x80a23c9735eb) (nl 106257681 0x80a25c5735eb 0x80a614d735eb)) (N 106270180 (L 0x80a25c3735eb) (nl 106270905 0x801e4c23fd3b 0x802e1c43fd3b))))) (N 106278590 (N 106276096 (N 106275371 (nl 106275342 0x802e2c23fd3b 0x802e1c43fd3b) (N 106275400 (L 0x88a41c4bfd6b) (nl 106276067 0x801a5c8f35db 0x801e4c23fd3b))) (N 106276154 (nl 106276125 0x802e2c23fd3b 0x88a42c2bfd6b) (N 106276908 (L 0x804a6c29fd5b) (nl 106277749 0x801e4c23fd3b 0x8496482bfd6b)))) (N 106279634 (N 106279547 (nl 106279431 0x802e446f35db 0x110361c23fd3b) (N 106279576 (L 0x801e1c83fd3b) (nl 106279605 0x88941c8bfd6b 0x801a5c8f35db))) (N 106281229 (N 106280388 (L 0x88941c8bfd6b) (nl 106280417 0x802e1c43fd3b 0x88a41c4bfd6b)) (N 106282911 (L 0x84a6184bfd6b) (nl 106282940 0x80361c23fd3b 0x88a41c2bfd6b)))))

private def checkMA (k0 k1 k2 k3 k4 k5 w : ℕ) : Bool :=
  let r6 := w / 128 ^ 6
  let vs1 := r6 % 6
  let vs2 := (r6 / 6) % 6
  let u1 := stateU (match vs1 with | 0 => k0 | 1 => k1 | 2 => k2 | 3 => k3 | 4 => k4 | _ => k5)
  let u2 := stateU (match vs2 with | 0 => k0 | 1 => k1 | 2 => k2 | 3 => k3 | 4 => k4 | _ => k5)
  ((bitAt u1 5 && bitAt u2 5) || (bitAt u1 6 && bitAt u2 6)) &&
  checkSched6T2 k0 k1 k2 k3 k4 k5 w (fun _ _ => 0)

private def chkOne (t : WTree) (k0 k1 k2 k3 k4 k5 : ℕ) : Bool :=
  if !isValid6N1 k0 k1 k2 k3 k4 k5 then true
  else
    let key := idx6 k0 k1 k2 k3 k4 k5
    if isM2 key then true
    else if isMA key then checkMA k0 k1 k2 k3 k4 k5 (wTreeA.get key)
    else
      let u0 := stateU k0; let u1 := stateU k1; let u2 := stateU k2
      let u3 := stateU k3; let u4 := stateU k4; let u5 := stateU k5
      checkSched6 k0 k1 k2 k3 k4 k5 (t.get key) (detZeroBon u0 u1 u2 u3 u4 u5)

private lemma stateDeg_mono (a b : ℕ) (hab : a ≤ b) (hb : b < 29) : stateDeg a ≤ stateDeg b := by
  have h : ∀ x y : Fin 29, x.1 ≤ y.1 → stateDeg x.1 ≤ stateDeg y.1 := by decide
  exact h ⟨a, by omega⟩ ⟨b, hb⟩ hab

private lemma stateDeg_le2 (a : ℕ) (ha : a < 29) : stateDeg a ≤ 2 := by
  have h : ∀ x : Fin 29, stateDeg x.1 ≤ 2 := by decide
  exact h ⟨a, ha⟩

private lemma stateDeg_eq0_iff (a : ℕ) (ha : a < 29) : stateDeg a = 0 ↔ a = 0 := by
  have h : ∀ x : Fin 29, stateDeg x.1 = 0 ↔ x.1 = 0 := by decide
  exact h ⟨a, ha⟩

private lemma stateDeg_eq1_iff (a : ℕ) (ha : a < 29) : stateDeg a = 1 ↔ 1 ≤ a ∧ a < 8 := by
  have h : ∀ x : Fin 29, stateDeg x.1 = 1 ↔ 1 ≤ x.1 ∧ x.1 < 8 := by decide
  exact h ⟨a, ha⟩

private lemma stateDeg_eq2_iff (a : ℕ) (ha : a < 29) : stateDeg a = 2 ↔ 8 ≤ a := by
  have h : ∀ x : Fin 29, stateDeg x.1 = 2 ↔ 8 ≤ x.1 := by decide
  exact h ⟨a, ha⟩

private def chkSeq0 (t : WTree) (k1lo k1hi : ℕ) : Bool :=
  allRange k1lo k1hi fun k1 =>
  allRange 8 29 fun k2 =>
  allRange k2 29 fun k3 =>
  allRange k3 29 fun k4 =>
  allRange k4 29 fun k5 =>
    chkOne t 0 k1 k2 k3 k4 k5

private def chkSeq1 (t : WTree) (k0lo k0hi : ℕ) : Bool :=
  allRange k0lo k0hi fun k0 =>
  allRange k0 8 fun k1 =>
  allRange k1 8 fun k2 =>
  allRange 8 29 fun k3 =>
  allRange k3 29 fun k4 =>
  allRange k4 29 fun k5 =>
    chkOne t k0 k1 k2 k3 k4 k5

set_option maxHeartbeats 8000000 in
private lemma chk_c0 : chkSeq0 wTree0 1 4 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
private lemma chk_c1 : chkSeq0 wTree1 4 8 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
private lemma chk_c2 : chkSeq1 wTree2 1 2 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
private lemma chk_c3 : chkSeq1 wTree3 2 3 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
private lemma chk_c4 : chkSeq1 wTree4 3 5 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
private lemma chk_c5 : chkSeq1 wTree5 5 8 = true := by decide +kernel

private def m2_0_k0 : ℕ := 106221402 / 29 ^ 5
private def m2_0_k1 : ℕ := (106221402 / 29 ^ 4) % 29
private def m2_0_k2 : ℕ := (106221402 / 29 ^ 3) % 29
private def m2_0_k3 : ℕ := (106221402 / 29 ^ 2) % 29
private def m2_0_k4 : ℕ := (106221402 / 29) % 29
private def m2_0_k5 : ℕ := 106221402 % 29
private def m2_0_wit (p : ℕ) : ℕ :=
  match p with
  | 0 => 0x185a5c9ebd78
  | 1 => 0x185a5c9ebd78
  | 2 => 0x185a5c9ebd78
  | 3 => 0x3acc5ebd78
  | 4 => 0x605a5c9ebd78
  | 5 => 0x483b1e1bb76c
  | 6 => 0x3acc5ebd78
  | 7 => 0x483b1e1bb76c
  | 8 => 0x3acc5ebd78
  | 9 => 0x3acc5ebd78
  | _ => 0
private lemma chk_m2_0 : ∀ c1 c2 : Fin 5, c1 < c2 →
    checkSched6 m2_0_k0 m2_0_k1 m2_0_k2 m2_0_k3 m2_0_k4 m2_0_k5
      (m2_0_wit (pair10 c1.1 c2.1))
      (bonM2 (stateU m2_0_k0) (stateU m2_0_k1) (stateU m2_0_k2) (stateU m2_0_k3) (stateU m2_0_k4) (stateU m2_0_k5) c1.1 c2.1) = true := by
  decide +kernel
private lemma m2_0_props :
    cntBit6 (stateU m2_0_k0) (stateU m2_0_k1) (stateU m2_0_k2) (stateU m2_0_k3) (stateU m2_0_k4) (stateU m2_0_k5) 5 = 1 ∧
    bitAt (stateU m2_0_k5) 5 = true := by decide

private def m2_1_k0 : ℕ := 106222127 / 29 ^ 5
private def m2_1_k1 : ℕ := (106222127 / 29 ^ 4) % 29
private def m2_1_k2 : ℕ := (106222127 / 29 ^ 3) % 29
private def m2_1_k3 : ℕ := (106222127 / 29 ^ 2) % 29
private def m2_1_k4 : ℕ := (106222127 / 29) % 29
private def m2_1_k5 : ℕ := 106222127 % 29
private def m2_1_wit (p : ℕ) : ℕ :=
  match p with
  | 0 => 0x5a5c9ebd78
  | 1 => 0x5a5c9ebd78
  | 2 => 0x5a5c9ebd78
  | 3 => 0x725c5ebd78
  | 4 => 0x605a5c9ebd78
  | 5 => 0x483b2e1bb76c
  | 6 => 0x3a9c9ebd78
  | 7 => 0x483b2e1bb76c
  | 8 => 0x3a9c9ebd78
  | 9 => 0x3a9c9ebd78
  | _ => 0
private lemma chk_m2_1 : ∀ c1 c2 : Fin 5, c1 < c2 →
    checkSched6 m2_1_k0 m2_1_k1 m2_1_k2 m2_1_k3 m2_1_k4 m2_1_k5
      (m2_1_wit (pair10 c1.1 c2.1))
      (bonM2 (stateU m2_1_k0) (stateU m2_1_k1) (stateU m2_1_k2) (stateU m2_1_k3) (stateU m2_1_k4) (stateU m2_1_k5) c1.1 c2.1) = true := by
  decide +kernel
private lemma m2_1_props :
    cntBit6 (stateU m2_1_k0) (stateU m2_1_k1) (stateU m2_1_k2) (stateU m2_1_k3) (stateU m2_1_k4) (stateU m2_1_k5) 5 = 1 ∧
    bitAt (stateU m2_1_k5) 5 = true := by decide

private def m2_2_k0 : ℕ := 106222939 / 29 ^ 5
private def m2_2_k1 : ℕ := (106222939 / 29 ^ 4) % 29
private def m2_2_k2 : ℕ := (106222939 / 29 ^ 3) % 29
private def m2_2_k3 : ℕ := (106222939 / 29 ^ 2) % 29
private def m2_2_k4 : ℕ := (106222939 / 29) % 29
private def m2_2_k5 : ℕ := 106222939 % 29
private def m2_2_wit (p : ℕ) : ℕ :=
  match p with
  | 0 => 0x5a6c9ebd78
  | 1 => 0x5a6c9ebd78
  | 2 => 0x5a6c9ebd78
  | 3 => 0x726c3ebd78
  | 4 => 0x605a6c9ebd78
  | 5 => 0x483b4e1af76c
  | 6 => 0x3aac9ebd78
  | 7 => 0x483b4e1af76c
  | 8 => 0x3aac9ebd78
  | 9 => 0x3aac9ebd78
  | _ => 0
private lemma chk_m2_2 : ∀ c1 c2 : Fin 5, c1 < c2 →
    checkSched6 m2_2_k0 m2_2_k1 m2_2_k2 m2_2_k3 m2_2_k4 m2_2_k5
      (m2_2_wit (pair10 c1.1 c2.1))
      (bonM2 (stateU m2_2_k0) (stateU m2_2_k1) (stateU m2_2_k2) (stateU m2_2_k3) (stateU m2_2_k4) (stateU m2_2_k5) c1.1 c2.1) = true := by
  decide +kernel
private lemma m2_2_props :
    cntBit6 (stateU m2_2_k0) (stateU m2_2_k1) (stateU m2_2_k2) (stateU m2_2_k3) (stateU m2_2_k4) (stateU m2_2_k5) 5 = 1 ∧
    bitAt (stateU m2_2_k5) 5 = true := by decide

private lemma idx6_inj (a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 : ℕ)
    (_ha0 : a0 < 29) (ha1 : a1 < 29) (ha2 : a2 < 29) (ha3 : a3 < 29) (ha4 : a4 < 29) (ha5 : a5 < 29)
    (_hb0 : b0 < 29) (hb1 : b1 < 29) (hb2 : b2 < 29) (hb3 : b3 < 29) (hb4 : b4 < 29) (hb5 : b5 < 29)
    (heq : idx6 a0 a1 a2 a3 a4 a5 = idx6 b0 b1 b2 b3 b4 b5) :
    a0 = b0 ∧ a1 = b1 ∧ a2 = b2 ∧ a3 = b3 ∧ a4 = b4 ∧ a5 = b5 := by
  unfold idx6 at heq; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

private lemma chk_seq0_imp (t : WTree) (lo hi : ℕ) (h : chkSeq0 t lo hi = true)
    (k1 k2 k3 k4 k5 : ℕ) (hlo : lo ≤ k1) (hhi : k1 < hi)
    (h2ge8 : 8 ≤ k2) (h23 : k2 ≤ k3) (h34 : k3 ≤ k4) (h45 : k4 ≤ k5) (h5 : k5 < 29) :
    chkOne t 0 k1 k2 k3 k4 k5 = true := by
  have h1 := allRange_spec lo hi _ h k1 hlo hhi
  have h2 := allRange_spec 8 29 _ h1 k2 h2ge8 (by omega)
  have h3 := allRange_spec k2 29 _ h2 k3 h23 (by omega)
  have h4 := allRange_spec k3 29 _ h3 k4 h34 (by omega)
  exact allRange_spec k4 29 _ h4 k5 h45 h5

private lemma chk_seq1_imp (t : WTree) (lo hi : ℕ) (h : chkSeq1 t lo hi = true)
    (k0 k1 k2 k3 k4 k5 : ℕ) (hlo : lo ≤ k0) (hhi : k0 < hi)
    (h01 : k0 ≤ k1) (h12 : k1 ≤ k2) (hk2lt8 : k2 < 8)
    (h3ge8 : 8 ≤ k3) (h34 : k3 ≤ k4) (h45 : k4 ≤ k5) (h5 : k5 < 29) :
    chkOne t k0 k1 k2 k3 k4 k5 = true := by
  have h0 := allRange_spec lo hi _ h k0 hlo hhi
  have h1 := allRange_spec k0 8 _ h0 k1 h01 (by omega)
  have h2 := allRange_spec k1 8 _ h1 k2 h12 hk2lt8
  have h3 := allRange_spec 8 29 _ h2 k3 h3ge8 (by omega)
  have h4 := allRange_spec k3 29 _ h3 k4 h34 (by omega)
  exact allRange_spec k4 29 _ h4 k5 h45 h5

private lemma chk_all (k0 k1 k2 k3 k4 k5 : ℕ)
    (h01 : k0 ≤ k1) (h12 : k1 ≤ k2) (h23 : k2 ≤ k3) (h34 : k3 ≤ k4) (h45 : k4 ≤ k5) (h5 : k5 < 29)
    (hval : isValid6N1 k0 k1 k2 k3 k4 k5 = true)
    (hnotM2 : isM2 (idx6 k0 k1 k2 k3 k4 k5) = false) :
    (∃ w : ℕ, checkMA k0 k1 k2 k3 k4 k5 w = true) ∨
    (∃ w : ℕ, checkSched6 k0 k1 k2 k3 k4 k5 w
      (detZeroBon (stateU k0) (stateU k1) (stateU k2) (stateU k3) (stateU k4) (stateU k5)) = true) := by
  have hsum : stateDeg k0 + stateDeg k1 + stateDeg k2 + stateDeg k3 + stateDeg k4 + stateDeg k5 = 9 := by
    unfold isValid6N1 at hval
    by_cases he : Nat.beq (stateDeg k0 + stateDeg k1 + stateDeg k2 + stateDeg k3 + stateDeg k4 + stateDeg k5) 9 = true
    · exact (nat_beq_eq_true _ _).mp he
    · simp [he] at hval
  have hm01 := stateDeg_mono k0 k1 h01 (by omega); have hm12 := stateDeg_mono k1 k2 h12 (by omega)
  have hm23 := stateDeg_mono k2 k3 h23 (by omega); have hm34 := stateDeg_mono k3 k4 h34 (by omega)
  have hm45 := stateDeg_mono k4 k5 h45 h5
  have hl5 := stateDeg_le2 k5 h5
  have hpick : ∃ t : WTree, chkOne t k0 k1 k2 k3 k4 k5 = true := by
    by_cases hd0 : stateDeg k0 = 0
    · have hk0 : k0 = 0 := (stateDeg_eq0_iff k0 (by omega)).mp hd0
      have hd1 : stateDeg k1 = 1 := by omega
      have hd2 : stateDeg k2 = 2 := by omega
      obtain ⟨hk1_ge1, hk1_lt8⟩ := (stateDeg_eq1_iff k1 (by omega)).mp hd1
      have hk2_ge8 : 8 ≤ k2 := (stateDeg_eq2_iff k2 (by omega)).mp hd2
      subst hk0
      by_cases h1 : k1 < 4
      · exact ⟨wTree0, chk_seq0_imp wTree0 1 4 chk_c0 k1 k2 k3 k4 k5 hk1_ge1 h1 hk2_ge8 h23 h34 h45 h5⟩
      · exact ⟨wTree1, chk_seq0_imp wTree1 4 8 chk_c1 k1 k2 k3 k4 k5 (by omega) hk1_lt8 hk2_ge8 h23 h34 h45 h5⟩
    · have hd0_1 : stateDeg k0 = 1 := by omega
      have hd2_1 : stateDeg k2 = 1 := by omega
      have hd3_2 : stateDeg k3 = 2 := by omega
      obtain ⟨hk0_ge1, hk0_lt8⟩ := (stateDeg_eq1_iff k0 (by omega)).mp hd0_1
      obtain ⟨_, hk2_lt8⟩ := (stateDeg_eq1_iff k2 (by omega)).mp hd2_1
      have hk3_ge8 : 8 ≤ k3 := (stateDeg_eq2_iff k3 (by omega)).mp hd3_2
      by_cases h0 : k0 < 2
      · exact ⟨wTree2, chk_seq1_imp wTree2 1 2 chk_c2 k0 k1 k2 k3 k4 k5 hk0_ge1 h0 h01 h12 hk2_lt8 hk3_ge8 h34 h45 h5⟩
      · by_cases h1 : k0 < 3
        · exact ⟨wTree3, chk_seq1_imp wTree3 2 3 chk_c3 k0 k1 k2 k3 k4 k5 (by omega) h1 h01 h12 hk2_lt8 hk3_ge8 h34 h45 h5⟩
        · by_cases h2 : k0 < 5
          · exact ⟨wTree4, chk_seq1_imp wTree4 3 5 chk_c4 k0 k1 k2 k3 k4 k5 (by omega) h2 h01 h12 hk2_lt8 hk3_ge8 h34 h45 h5⟩
          · exact ⟨wTree5, chk_seq1_imp wTree5 5 8 chk_c5 k0 k1 k2 k3 k4 k5 (by omega) hk0_lt8 h01 h12 hk2_lt8 hk3_ge8 h34 h45 h5⟩
  obtain ⟨t, ht⟩ := hpick
  unfold chkOne at ht; simp only [hval, hnotM2] at ht
  by_cases hma : isMA (idx6 k0 k1 k2 k3 k4 k5) = true
  · rw [hma] at ht; exact Or.inl ⟨_, ht⟩
  · simp only [hma, Bool.false_eq_true, ↓reduceIte] at ht; exact Or.inr ⟨_, ht⟩

private lemma det_zero_hit (L L3 : Finset (Finset (Fin 13))) (hL3 : L3 = L.filter fun b => 3 ≤ b.card)
    (h3 : ∀ b ∈ L3, b.card = 3)
    (c3 : ↑L3 → Fin 7) (S : Fin 7 → Finset (Fin 13))
    (hS : ∀ c v, v ∈ S c ↔ ∃ A : ↑L3, c3 A = c ∧ v ∈ A.1)
    (σ : Fin 7 → Fin 7)
    (P Q : Finset (Fin 13)) (hPQ_disj : Disjoint P Q) (hPQ_union : P ∪ Q = univ) (hQ7 : Q.card = 7)
    (v : Fin 13) (_hvP : v ∈ P)
    (c0 : Fin 7) (hv0 : v ∈ S (σ c0)) (hw0 : (S (σ c0) ∩ P).card = 1)
    (cz : Fin 7) (hScz6 : (S (σ cz)).card = 6) (hwz : (S (σ cz) ∩ P).card = 0) :
    1 ≤ (univ.filter fun u => u ∈ S (σ cz) ∧ ∃ B ∈ L.filter (fun b => 3 ≤ b.card), v ∈ B ∧ u ∈ B).card := by
  obtain ⟨A, hAc0, hvA⟩ := (hS (σ c0) v).mp hv0
  have hAP_sub : A.1 ∩ P ⊆ S (σ c0) ∩ P :=
    inter_subset_inter_right fun x hx => (hS (σ c0) x).mpr ⟨A, hAc0, hx⟩
  have hAP1 : (A.1 ∩ P).card ≤ 1 := (card_le_card hAP_sub).trans (le_of_eq hw0)
  have hAQ_ge2 : 2 ≤ (A.1 ∩ Q).card := by
    have hsplit : (A.1 ∩ P).card + (A.1 ∩ Q).card = 3 := by
      rw [← card_union_of_disjoint (hPQ_disj.mono inter_subset_right inter_subset_right),
          ← inter_union_distrib_left, hPQ_union, inter_univ, h3 A.1 A.2]
    omega
  have hScz_subQ : S (σ cz) ⊆ Q := by
    intro x hx
    have hxP : x ∉ P := fun h => by have := card_pos.mpr ⟨x, mem_inter.mpr ⟨hx, h⟩⟩; omega
    exact (mem_union.mp (hPQ_union.symm ▸ mem_univ x)).resolve_left hxP
  have hinter_pos : 0 < ((A.1 ∩ Q) ∩ S (σ cz)).card := by
    have hu := card_union_add_card_inter (A.1 ∩ Q) (S (σ cz))
    have hsub : (A.1 ∩ Q) ∪ S (σ cz) ⊆ Q := union_subset inter_subset_right hScz_subQ
    have hle := (card_le_card hsub).trans (le_of_eq hQ7)
    omega
  obtain ⟨q, hq⟩ := card_pos.mp hinter_pos
  obtain ⟨hqAQ, hqScz⟩ := mem_inter.mp hq
  exact hit_ge_one_of_common_triple L (S (σ cz)) v q A.1 (hL3 ▸ A.2) hvA (mem_inter.mp hqAQ).1 hqScz

private lemma extract_state_v
    (L3 : Finset (Finset (Fin 13))) (c3 : ↑L3 → Fin 7) (S : Fin 7 → Finset (Fin 13))
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hS : ∀ c v, v ∈ S c ↔ ∃ A : ↑L3, c3 A = c ∧ v ∈ A.1)
    (σ : Fin 7 → Fin 7) (hσ_inj : Function.Injective σ)
    (v : Fin 13) (hdv : (L3.filter fun b => v ∈ b).card ≤ 2) :
    ∃ k < 29, stateDeg k = (L3.filter fun b => v ∈ b).card ∧
      ∀ c : Fin 7, bitAt (stateU k) c.1 = decide (v ∈ S (σ c)) := by
  have hσ_surj : Function.Surjective σ := Finite.injective_iff_surjective.mp hσ_inj
  let σinv : Fin 7 → Fin 7 := fun y => (hσ_surj y).choose
  have hσinv : ∀ y, σ (σinv y) = y := fun y => (hσ_surj y).choose_spec
  let p : Fin 7 → Prop := fun c => v ∈ S (σ c)
  let u := (if p 0 then 1 else 0) + (if p 1 then 2 else 0) + (if p 2 then 4 else 0) +
           (if p 3 then 8 else 0) + (if p 4 then 16 else 0) + (if p 5 then 32 else 0) +
           (if p 6 then 64 else 0)
  have hbit : ∀ c : Fin 7, bitAt u c.1 = decide (p c) := bitAt_mkMask7 p
  have hpop : pop7 u = (L3.filter fun b => v ∈ b).card := by
    rw [mkMask7_pop p]
    refine card_bij (fun c hc => ((hS (σ c) v).mp (mem_filter.mp hc).2).choose.1) ?_ ?_ ?_
    · intro c hc
      have hvc : v ∈ S (σ c) := (mem_filter.mp hc).2
      have hsp := ((hS (σ c) v).mp hvc).choose_spec
      exact mem_filter.mpr ⟨((hS (σ c) v).mp hvc).choose.2, hsp.2⟩
    · intro c1 hc1 c2 hc2 heq
      have hv1 : v ∈ S (σ c1) := (mem_filter.mp hc1).2
      have hv2 : v ∈ S (σ c2) := (mem_filter.mp hc2).2
      have hsp1 := ((hS (σ c1) v).mp hv1).choose_spec
      have hsp2 := ((hS (σ c2) v).mp hv2).choose_spec
      have hsub : ((hS (σ c1) v).mp hv1).choose = ((hS (σ c2) v).mp hv2).choose := Subtype.ext heq
      exact hσ_inj (hsp1.1.symm.trans ((congrArg c3 hsub).trans hsp2.1))
    · intro b hb
      obtain ⟨hbL3, hvb⟩ := mem_filter.mp hb
      let c := σinv (c3 ⟨b, hbL3⟩)
      have hvc : v ∈ S (σ c) := by rw [hσinv]; exact (hS _ v).mpr ⟨⟨b, hbL3⟩, rfl, hvb⟩
      refine ⟨c, mem_filter.mpr ⟨mem_univ _, hvc⟩, ?_⟩
      have hsp := ((hS (σ c) v).mp hvc).choose_spec
      by_contra hne
      have hneq : ((hS (σ c) v).mp hvc).choose ≠ ⟨b, hbL3⟩ := fun h => hne (congrArg Subtype.val h)
      exact hc3 _ _ hneq ⟨v, mem_inter.mpr ⟨hsp.2, hvb⟩⟩ (hsp.1.trans (hσinv _))
  obtain ⟨k, hk29, hkd, hku⟩ := state_of_du _ u hdv (mkMask7_lt p) hpop
  exact ⟨k, hk29, hkd, fun c => hku ▸ hbit c⟩

set_option maxHeartbeats 2400000 in
theorem h2_solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1.H2 := by
  intro L L3 d3 P hsize hlin hcov hb3 hMcore h12 hmax4 hd4 hP6 hn3_one hcol
  obtain ⟨c3, S, hc3, hS, hScard⟩ := hcol
  let Q : Finset (Fin 13) := univ.filter fun v : Fin 13 => 3 ≤ d3 v
  have hPQ_disj : Disjoint P Q := disjoint_left.mpr fun v hvP hvQ => by
    have h1 := (mem_filter.mp hvP).2; have h2 := (mem_filter.mp hvQ).2; omega
  have hPQ_union : P ∪ Q = univ := by
    ext v; simp only [mem_union, P, Q, mem_filter, mem_univ, true_and, iff_true]; omega
  have hQ7 : Q.card = 7 := by
    have h13 : P.card + Q.card = 13 := by
      rw [← card_union_of_disjoint hPQ_disj, hPQ_union, card_univ, Fintype.card_fin]
    omega
  have hsum_d3 : ∑ v : Fin 13, d3 v = 36 := by
    have h1 : ∑ v : Fin 13, d3 v = ∑ b ∈ L3, b.card := by
      calc ∑ v : Fin 13, (L3.filter fun b => v ∈ b).card
          = ∑ v : Fin 13, ∑ b ∈ L3, if v ∈ b then 1 else 0 := sum_congr rfl fun v _ => by rw [sum_boole, Nat.cast_id]
        _ = ∑ b ∈ L3, ∑ v : Fin 13, if v ∈ b then 1 else 0 := sum_comm
        _ = ∑ b ∈ L3, b.card := sum_congr rfl fun b _ => by rw [sum_boole, Nat.cast_id]; simp
    have h3 : ∀ b ∈ L3, b.card = 3 := fun b hb => by
      have hge := (mem_filter.mp hb).2; have hle := hb3 b (mem_filter.mp hb).1; omega
    rw [h1, sum_congr rfl h3, sum_const, smul_eq_mul, h12]
  have hsumP_eq9 : ∑ v ∈ P, d3 v = 9 := by
    have hsplit : ∑ v ∈ P, d3 v + ∑ v ∈ Q, d3 v = 36 := by
      rw [← sum_union hPQ_disj, hPQ_union]; exact hsum_d3
    let Q3 := univ.filter fun v : Fin 13 => d3 v = 3
    let Q4 := univ.filter fun v : Fin 13 => d3 v = 4
    have hQ34_disj : Disjoint Q3 Q4 := disjoint_left.mpr fun v h1 h2 => by
      have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    have hQ34_union : Q3 ∪ Q4 = Q := by
      ext v; simp only [mem_union, Q3, Q4, Q, mem_filter, mem_univ, true_and]; have := hd4 v; omega
    have hQ4c : Q4.card = 6 := by
      have := card_union_of_disjoint hQ34_disj; rw [hQ34_union, hQ7] at this
      change Q3.card = 1 at hn3_one; omega
    have hsumQ : ∑ v ∈ Q, d3 v = 27 := by
      have h3s : ∑ v ∈ Q3, d3 v = Q3.card * 3 := by
        rw [sum_congr rfl fun v hv => (mem_filter.mp hv).2, sum_const, smul_eq_mul]
      have h4s : ∑ v ∈ Q4, d3 v = Q4.card * 4 := by
        rw [sum_congr rfl fun v hv => (mem_filter.mp hv).2, sum_const, smul_eq_mul]
      rw [← hQ34_union, sum_union hQ34_disj, h3s, h4s, hQ4c]
      change Q3.card = 1 at hn3_one; omega
    omega
  obtain ⟨τ5, hτ5_inj, hτ5_mono⟩ := sort_fin_perm 5 (fun c : Fin 5 => (S ⟨c.1, by omega⟩ ∩ P).card)
  obtain ⟨τ2, hτ2_inj, hτ2_mono⟩ := sort_fin_perm 2 (fun c : Fin 2 => (S ⟨5 + c.1, by omega⟩ ∩ P).card)
  let σ : Fin 7 → Fin 7 := fun c =>
    if h : c.1 < 5 then ⟨(τ5 ⟨c.1, h⟩).1, by omega⟩
    else ⟨5 + (τ2 ⟨c.1 - 5, by omega⟩).1, by omega⟩
  have hσ_lt5 : ∀ c : Fin 7, (σ c).1 < 5 ↔ c.1 < 5 := by
    intro c; by_cases h : c.1 < 5
    · simp only [σ, h, ↓reduceDIte, iff_true]; exact (τ5 ⟨c.1, h⟩).2
    · simp only [σ, h, ↓reduceDIte, iff_false]; omega
  have hσ_inj : Function.Injective σ := by
    intro a b hab
    by_cases ha : a.1 < 5 <;> by_cases hb : b.1 < 5
    · simp only [σ, ha, hb, ↓reduceDIte] at hab
      exact Fin.ext (Fin.mk.inj (hτ5_inj (Fin.ext (Fin.mk.inj hab))))
    · have := (hσ_lt5 a).mpr ha; rw [hab, hσ_lt5 b] at this; exact absurd this hb
    · have := (hσ_lt5 b).mpr hb; rw [← hab, hσ_lt5 a] at this; exact absurd this ha
    · simp only [σ, ha, hb, ↓reduceDIte] at hab
      have hval : (τ2 ⟨a.1 - 5, by omega⟩).1 = (τ2 ⟨b.1 - 5, by omega⟩).1 := by
        have := Fin.mk.inj hab; omega
      have := Fin.mk.inj (hτ2_inj (Fin.ext hval)); exact Fin.ext (by omega)
  have hσ_surj : Function.Surjective σ := Finite.injective_iff_surjective.mp hσ_inj
  let σinv : Fin 7 → Fin 7 := fun y => (hσ_surj y).choose
  have hσinv : ∀ y, σ (σinv y) = y := fun y => (hσ_surj y).choose_spec
  have hstate_v : ∀ v : Fin 13, v ∈ P → ∃ k < 29, stateDeg k = d3 v ∧
      ∀ c : Fin 7, bitAt (stateU k) c.1 = decide (v ∈ S (σ c)) :=
    fun v hvP => extract_state_v L3 c3 S hc3 hS σ hσ_inj v (mem_filter.mp hvP).2
  let eP : Fin 6 ≃ P := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hP6])).symm
  let rawV : Fin 6 → Fin 13 := fun i => (eP i).1
  let rawK : Fin 6 → ℕ := fun i => (hstate_v (eP i).1 (eP i).2).choose
  obtain ⟨π, hπ_inj, hπ_mono⟩ := sort_fin_perm 6 rawK
  let slotV : Fin 6 → Fin 13 := fun i => rawV (π i)
  let ks : Fin 6 → ℕ := fun i => rawK (π i)
  have hks_lt : ∀ i : Fin 6, ks i < 29 := fun i => (hstate_v (eP (π i)).1 (eP (π i)).2).choose_spec.1
  have hslot_inj : Function.Injective slotV := fun i j heq => hπ_inj (eP.injective (Subtype.ext heq))
  have hslot_mem : ∀ v : Fin 13, d3 v ≤ 2 ↔ ∃ i : Fin 6, slotV i = v := by
    intro v; constructor
    · intro hdv
      have hvP : v ∈ P := mem_filter.mpr ⟨mem_univ _, hdv⟩
      have hπ_surj : Function.Surjective π := Finite.injective_iff_surjective.mp hπ_inj
      obtain ⟨i, hi⟩ := hπ_surj (eP.symm ⟨v, hvP⟩)
      exact ⟨i, by dsimp only [slotV, rawV]; rw [hi]; exact congrArg Subtype.val (eP.apply_symm_apply ⟨v, hvP⟩)⟩
    · rintro ⟨i, rfl⟩; exact (mem_filter.mp (eP (π i)).2).2
  have hd_eq : ∀ i : Fin 6, d3 (slotV i) = stateDeg (ks i) := fun i =>
    (hstate_v (eP (π i)).1 (eP (π i)).2).choose_spec.2.1.symm
  have hu_bit : ∀ i : Fin 6, ∀ c : Fin 7, bitAt (stateU (ks i)) c.1 = decide (slotV i ∈ S (σ c)) := fun i c =>
    (hstate_v (eP (π i)).1 (eP (π i)).2).choose_spec.2.2 c
  have hsum_deg : stateDeg (ks 0) + stateDeg (ks 1) + stateDeg (ks 2) +
      stateDeg (ks 3) + stateDeg (ks 4) + stateDeg (ks 5) = 9 := by
    have h1 : ∑ i : Fin 6, d3 (slotV i) = ∑ v ∈ P, d3 v := by
      refine sum_bij (fun i _ => slotV i) ?_ ?_ ?_ ?_
      · intro i _; exact (eP (π i)).2
      · intro i _ j _ h; exact hslot_inj h
      · intro v hv; obtain ⟨i, hi⟩ := (hslot_mem v).mp (mem_filter.mp hv).2; exact ⟨i, mem_univ _, hi⟩
      · intro i _; rfl
    rw [hsumP_eq9] at h1
    have h2 : ∑ i : Fin 6, stateDeg (ks i) = 9 := by rw [← h1]; exact sum_congr rfl fun i _ => (hd_eq i).symm
    rw [Fin.sum_univ_six] at h2; exact h2
  have hcnt_w : ∀ c : Fin 7,
      cntBit6 (stateU (ks 0)) (stateU (ks 1)) (stateU (ks 2)) (stateU (ks 3)) (stateU (ks 4)) (stateU (ks 5)) c.1 =
      (S (σ c) ∩ P).card := by
    intro c
    have h : (S (σ c) ∩ P).card = (univ.filter fun i : Fin 6 => bitAt (stateU (ks i)) c.1 = true).card := by
      refine card_bij (fun v hv => ((hslot_mem v).mp (mem_filter.mp (mem_inter.mp hv).2).2).choose) ?_ ?_ ?_
      · intro v hv
        have hsp := ((hslot_mem v).mp (mem_filter.mp (mem_inter.mp hv).2).2).choose_spec
        have hb := hu_bit ((hslot_mem v).mp (mem_filter.mp (mem_inter.mp hv).2).2).choose c; rw [hsp] at hb
        exact mem_filter.mpr ⟨mem_univ _, hb.trans (decide_eq_true (mem_inter.mp hv).1)⟩
      · intro v1 hv1 v2 hv2 heq
        have h1 := ((hslot_mem v1).mp (mem_filter.mp (mem_inter.mp hv1).2).2).choose_spec
        have h2 := ((hslot_mem v2).mp (mem_filter.mp (mem_inter.mp hv2).2).2).choose_spec
        rw [← h1, ← h2, heq]
      · intro i hi
        have hvS : slotV i ∈ S (σ c) := of_decide_eq_true ((hu_bit i c).symm.trans (mem_filter.mp hi).2)
        have hvP : slotV i ∈ P := (eP (π i)).2
        refine ⟨slotV i, mem_inter.mpr ⟨hvS, hvP⟩, ?_⟩
        exact hslot_inj ((hslot_mem (slotV i)).mp (mem_filter.mp hvP).2).choose_spec
    rw [h]
    have hsum : (univ.filter fun i : Fin 6 => bitAt (stateU (ks i)) c.1 = true).card =
        ∑ i : Fin 6, if bitAt (stateU (ks i)) c.1 = true then 1 else 0 := by
      rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
    rw [hsum, Fin.sum_univ_six]; rfl
  have hcnt_both : ∀ c d : Fin 7,
      cntBoth6 (stateU (ks 0)) (stateU (ks 1)) (stateU (ks 2)) (stateU (ks 3)) (stateU (ks 4)) (stateU (ks 5)) c.1 d.1 =
      (S (σ c) ∩ S (σ d) ∩ P).card := by
    intro c d
    have h : (S (σ c) ∩ S (σ d) ∩ P).card =
        (univ.filter fun i : Fin 6 => (bitAt (stateU (ks i)) c.1 && bitAt (stateU (ks i)) d.1) = true).card := by
      refine card_bij (fun v hv => ((hslot_mem v).mp (mem_filter.mp (mem_inter.mp hv).2).2).choose) ?_ ?_ ?_
      · intro v hv
        have hsp := ((hslot_mem v).mp (mem_filter.mp (mem_inter.mp hv).2).2).choose_spec
        have hbc := hu_bit ((hslot_mem v).mp (mem_filter.mp (mem_inter.mp hv).2).2).choose c; rw [hsp] at hbc
        have hbd := hu_bit ((hslot_mem v).mp (mem_filter.mp (mem_inter.mp hv).2).2).choose d; rw [hsp] at hbd
        exact mem_filter.mpr ⟨mem_univ _, (Bool.and_eq_true _ _).mpr
          ⟨hbc.trans (decide_eq_true (mem_inter.mp (mem_inter.mp hv).1).1),
           hbd.trans (decide_eq_true (mem_inter.mp (mem_inter.mp hv).1).2)⟩⟩
      · intro v1 hv1 v2 hv2 heq
        have h1 := ((hslot_mem v1).mp (mem_filter.mp (mem_inter.mp hv1).2).2).choose_spec
        have h2 := ((hslot_mem v2).mp (mem_filter.mp (mem_inter.mp hv2).2).2).choose_spec
        rw [← h1, ← h2, heq]
      · intro i hi
        obtain ⟨hbc, hbd⟩ := (Bool.and_eq_true _ _).mp (mem_filter.mp hi).2
        have hvS1 : slotV i ∈ S (σ c) := of_decide_eq_true ((hu_bit i c).symm.trans hbc)
        have hvS2 : slotV i ∈ S (σ d) := of_decide_eq_true ((hu_bit i d).symm.trans hbd)
        have hvP : slotV i ∈ P := (eP (π i)).2
        refine ⟨slotV i, mem_inter.mpr ⟨mem_inter.mpr ⟨hvS1, hvS2⟩, hvP⟩, ?_⟩
        exact hslot_inj ((hslot_mem (slotV i)).mp (mem_filter.mp hvP).2).choose_spec
    rw [h]
    have hsum : (univ.filter fun i : Fin 6 => (bitAt (stateU (ks i)) c.1 && bitAt (stateU (ks i)) d.1) = true).card =
        ∑ i : Fin 6, if (bitAt (stateU (ks i)) c.1 && bitAt (stateU (ks i)) d.1) = true then 1 else 0 := by
      rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
    rw [hsum, Fin.sum_univ_six]; rfl
  have hL3_sub : L3 ⊆ L := filter_subset _ _
  have h3_L3 : ∀ b ∈ L3, b.card = 3 := fun b hb => by
    have hge := (mem_filter.mp hb).2; have hle := hb3 b (mem_filter.mp hb).1; omega
  have hS_inter_56_full : (S (σ 5) ∩ S (σ 6)).card ≤ 1 := by
    have h6c : (S (σ 6)).card = 3 := by rw [hScard]; simp [(hσ_lt5 6).not.mpr (by decide)]
    have h5c : (S (σ 5)).card = 3 := by rw [hScard]; simp [(hσ_lt5 5).not.mpr (by decide)]
    obtain ⟨A6, hA6c, hA6eq⟩ := single_triple_of_card3 L3 h3_L3 c3 S hc3 hS (σ 6) h6c
    have hne : c3 A6 ≠ σ 5 := by rw [hA6c]; exact fun h => absurd (hσ_inj h) (by decide)
    have h1 := S_inter_single_le L L3 hL3_sub hlin c3 S hS (σ 5) A6 hne
    have hcc : (L3.attach.filter fun A => c3 A = σ 5).card = 1 := by
      have := col_class_card L3 h3_L3 c3 S hc3 hS (σ 5); omega
    rw [hA6eq]; exact h1.trans (by omega)
  have hS_inter_cd : ∀ c : Fin 5, ∀ d : Fin 7, 5 ≤ d.1 → (S (σ ⟨c.1, by omega⟩) ∩ S (σ d) ∩ P).card ≤ 2 := by
    intro c d hd
    have hdc : (S (σ d)).card = 3 := by rw [hScard]; simp [(hσ_lt5 d).not.mpr (by omega)]
    have hcc : (S (σ ⟨c.1, by omega⟩)).card = 6 := by rw [hScard]; simp [(hσ_lt5 ⟨c.1, by omega⟩).mpr c.2]
    obtain ⟨Ad, hAdc, hAdeq⟩ := single_triple_of_card3 L3 h3_L3 c3 S hc3 hS (σ d) hdc
    have hne : c3 Ad ≠ σ ⟨c.1, by omega⟩ := by
      rw [hAdc]; exact fun h => by have := congrArg Fin.val (hσ_inj h); dsimp at this; omega
    have h1 := S_inter_single_le L L3 hL3_sub hlin c3 S hS (σ ⟨c.1, by omega⟩) Ad hne
    have h2 : (L3.attach.filter fun A => c3 A = σ ⟨c.1, by omega⟩).card = 2 := by
      have := col_class_card L3 h3_L3 c3 S hc3 hS (σ ⟨c.1, by omega⟩); omega
    have hsub : S (σ ⟨c.1, by omega⟩) ∩ S (σ d) ∩ P ⊆ S (σ ⟨c.1, by omega⟩) ∩ Ad.1 := by
      rw [← hAdeq]; exact inter_subset_left
    exact (card_le_card hsub).trans (h1.trans (by omega))
  have hqp_col6 : ∀ c : Fin 7, c.1 < 5 →
      qPairs6 (S (σ c) ∩ P).card ≤
      ∑ A ∈ L3.attach.filter (fun A => c3 A = σ c), (A.1 ∩ Q).card * ((A.1 ∩ Q).card - 1) / 2 := by
    intro c hc
    have hSc6 : (S (σ c)).card = 6 := by rw [hScard]; simp [(hσ_lt5 c).mpr hc]
    obtain ⟨A, B, hAB, hAc, hBc, hdisj, hEq⟩ := two_triples_of_card6 L3 h3_L3 c3 S hc3 hS (σ c) hSc6
    have hfilt : (L3.attach.filter fun C => c3 C = σ c) = {A, B} := by
      ext C; simp only [mem_filter, mem_attach, true_and, mem_insert, mem_singleton]
      constructor
      · intro hCc
        have h3 : (C.1).card = 3 := h3_L3 C.1 C.2
        obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < C.1.card)
        have hxS : x ∈ S (σ c) := (hS (σ c) x).mpr ⟨C, hCc, hx⟩
        rw [hEq, mem_union] at hxS
        rcases hxS with hxA | hxB
        · left; by_contra hne; exact hc3 C A hne ⟨x, mem_inter.mpr ⟨hx, hxA⟩⟩ (hCc.trans hAc.symm)
        · right; by_contra hne; exact hc3 C B hne ⟨x, mem_inter.mpr ⟨hx, hxB⟩⟩ (hCc.trans hBc.symm)
      · rintro (rfl | rfl); exact hAc; exact hBc
    rw [hfilt, sum_pair hAB]
    have hA3 : A.1.card = 3 := h3_L3 A.1 A.2
    have hB3 : B.1.card = 3 := h3_L3 B.1 B.2
    have hSQ : (S (σ c) ∩ P).card + (S (σ c) ∩ Q).card = 6 := by
      rw [← card_union_of_disjoint (hPQ_disj.mono inter_subset_right inter_subset_right),
          ← inter_union_distrib_left, hPQ_union, inter_univ, hSc6]
    have hSQ_eq : (S (σ c) ∩ Q).card = (A.1 ∩ Q).card + (B.1 ∩ Q).card := by
      rw [hEq, union_inter_distrib_right, card_union_of_disjoint (hdisj.mono inter_subset_left inter_subset_left)]
    have h1 := choose2_triple_lb (A.1 ∩ Q).card (B.1 ∩ Q).card
      ((card_le_card inter_subset_left).trans (by omega))
      ((card_le_card inter_subset_left).trans (by omega))
    have hsub_eq : 6 - (A.1 ∩ Q).card - (B.1 ∩ Q).card = (S (σ c) ∩ P).card := by omega
    rw [hsub_eq] at h1; exact h1
  have hqp_col3 : ∀ c : Fin 7, 5 ≤ c.1 →
      qPairs3 (S (σ c) ∩ P).card ≤
      ∑ A ∈ L3.attach.filter (fun A => c3 A = σ c), (A.1 ∩ Q).card * ((A.1 ∩ Q).card - 1) / 2 := by
    intro c hc
    have hSc3 : (S (σ c)).card = 3 := by rw [hScard]; simp [(hσ_lt5 c).not.mpr (by omega)]
    obtain ⟨A, hAc, hEq⟩ := single_triple_of_card3 L3 h3_L3 c3 S hc3 hS (σ c) hSc3
    have hfilt : (L3.attach.filter fun C => c3 C = σ c) = {A} := by
      ext C; simp only [mem_filter, mem_attach, true_and, mem_singleton]
      constructor
      · intro hCc
        have h3 : (C.1).card = 3 := h3_L3 C.1 C.2
        obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < C.1.card)
        have hxA : x ∈ A.1 := hEq ▸ (hS (σ c) x).mpr ⟨C, hCc, hx⟩
        by_contra hne; exact hc3 C A hne ⟨x, mem_inter.mpr ⟨hx, hxA⟩⟩ (hCc.trans hAc.symm)
      · rintro rfl; exact hAc
    rw [hfilt, sum_singleton]
    have hSQ : (S (σ c) ∩ P).card + (S (σ c) ∩ Q).card = 3 := by
      rw [← card_union_of_disjoint (hPQ_disj.mono inter_subset_right inter_subset_right),
          ← inter_union_distrib_left, hPQ_union, inter_univ, hSc3]
    rw [← hEq]
    have hqeq : (S (σ c) ∩ Q).card = 3 - (S (σ c) ∩ P).card := by omega
    rw [hqeq]
    have h3 : ∀ m : Fin 4, qPairs3 m.1 ≤ (3 - m.1) * (3 - m.1 - 1) / 2 := by decide
    exact h3 ⟨(S (σ c) ∩ P).card, by omega⟩
  have hsub_of_inter0 : ∀ t : Finset (Fin 13), (t ∩ P).card = 0 → t ⊆ Q := by
    intro t ht0 x hxt
    have hxP : x ∉ P := fun h => by have := card_pos.mpr ⟨x, mem_inter.mpr ⟨hxt, h⟩⟩; omega
    exact (mem_union.mp (hPQ_union.symm ▸ mem_univ x)).resolve_left hxP
  have hqt_col6 : ∀ c : Fin 7, c.1 < 5 →
      qTri6 (S (σ c) ∩ P).card ≤ (L3.attach.filter fun A => c3 A = σ c ∧ A.1 ⊆ Q).card := by
    intro c hc
    have hSc6 : (S (σ c)).card = 6 := by rw [hScard]; simp [(hσ_lt5 c).mpr hc]
    obtain ⟨A, B, hAB, hAc, hBc, hdisj, hEq⟩ := two_triples_of_card6 L3 h3_L3 c3 S hc3 hS (σ c) hSc6
    have hSP : (S (σ c) ∩ P).card = (A.1 ∩ P).card + (B.1 ∩ P).card := by
      rw [hEq, union_inter_distrib_right, card_union_of_disjoint (hdisj.mono inter_subset_left inter_subset_left)]
    unfold qTri6
    by_cases h0 : (S (σ c) ∩ P).card = 0
    · rw [if_pos ((nat_beq_eq_true _ _).mpr h0)]
      have hsub : ({A, B} : Finset ↑L3) ⊆ L3.attach.filter fun C => c3 C = σ c ∧ C.1 ⊆ Q := by
        intro C hC; simp only [mem_insert, mem_singleton] at hC
        rcases hC with hCA | hCB
        · rw [hCA]; exact mem_filter.mpr ⟨mem_attach _ _, hAc, hsub_of_inter0 A.1 (by omega)⟩
        · rw [hCB]; exact mem_filter.mpr ⟨mem_attach _ _, hBc, hsub_of_inter0 B.1 (by omega)⟩
      have := card_le_card hsub; rw [card_pair hAB] at this; exact this
    · rw [if_neg (fun hb => h0 ((nat_beq_eq_true _ _).mp hb))]
      by_cases h1 : (S (σ c) ∩ P).card = 1
      · rw [if_pos ((nat_beq_eq_true _ _).mpr h1)]
        by_cases hA0 : (A.1 ∩ P).card = 0
        · exact card_pos.mpr ⟨A, mem_filter.mpr ⟨mem_attach _ _, hAc, hsub_of_inter0 A.1 hA0⟩⟩
        · exact card_pos.mpr ⟨B, mem_filter.mpr ⟨mem_attach _ _, hBc, hsub_of_inter0 B.1 (by omega)⟩⟩
      · rw [if_neg (fun hb => h1 ((nat_beq_eq_true _ _).mp hb))]; exact Nat.zero_le _
  have hqt_col3 : ∀ c : Fin 7, 5 ≤ c.1 →
      qTri3 (S (σ c) ∩ P).card ≤ (L3.attach.filter fun A => c3 A = σ c ∧ A.1 ⊆ Q).card := by
    intro c hc
    have hSc3 : (S (σ c)).card = 3 := by rw [hScard]; simp [(hσ_lt5 c).not.mpr (by omega)]
    obtain ⟨A, hAc, hEq⟩ := single_triple_of_card3 L3 h3_L3 c3 S hc3 hS (σ c) hSc3
    unfold qTri3
    by_cases h0 : (S (σ c) ∩ P).card = 0
    · rw [if_pos ((nat_beq_eq_true _ _).mpr h0)]
      exact card_pos.mpr ⟨A, mem_filter.mpr ⟨mem_attach _ _, hAc, hsub_of_inter0 A.1 (hEq ▸ h0)⟩⟩
    · rw [if_neg (fun hb => h0 ((nat_beq_eq_true _ _).mp hb))]; exact Nat.zero_le _
  have hqp_total : qPairs6 (S (σ 0) ∩ P).card + qPairs6 (S (σ 1) ∩ P).card + qPairs6 (S (σ 2) ∩ P).card +
      qPairs6 (S (σ 3) ∩ P).card + qPairs6 (S (σ 4) ∩ P).card + qPairs3 (S (σ 5) ∩ P).card +
      qPairs3 (S (σ 6) ∩ P).card ≤ ∑ t ∈ L3, (t ∩ Q).card * ((t ∩ Q).card - 1) / 2 := by
    have hpart : ∑ c : Fin 7, ∑ A ∈ L3.attach.filter (fun A => c3 A = σ c), (A.1 ∩ Q).card * ((A.1 ∩ Q).card - 1) / 2 =
        ∑ t ∈ L3, (t ∩ Q).card * ((t ∩ Q).card - 1) / 2 := by
      rw [← sum_biUnion]
      · refine sum_bij (fun A _ => A.1) ?_ ?_ ?_ ?_
        · intro A _; exact A.2
        · intro A _ B _ h; exact Subtype.ext h
        · intro b hb; refine ⟨⟨b, hb⟩, mem_biUnion.mpr ⟨σinv (c3 ⟨b, hb⟩), mem_univ _, mem_filter.mpr ⟨mem_attach _ _, (hσinv _).symm⟩⟩, rfl⟩
        · intro A _; rfl
      · intro c1 _ c2 _ hne
        exact disjoint_left.mpr fun A h1 h2 => hne (hσ_inj ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2))
    rw [← hpart, Fin.sum_univ_seven]
    have := hqp_col6 0 (by decide); have := hqp_col6 1 (by decide); have := hqp_col6 2 (by decide)
    have := hqp_col6 3 (by decide); have := hqp_col6 4 (by decide)
    have := hqp_col3 5 (by decide); have := hqp_col3 6 (by decide); omega
  have hqt_total : ∑ c : Fin 7, (L3.attach.filter fun A => c3 A = σ c ∧ A.1 ⊆ Q).card =
      (L.filter fun b => 3 ≤ b.card ∧ b ⊆ Q).card := by
    rw [← card_biUnion]
    · refine card_bij (fun A _ => A.1) ?_ ?_ ?_
      · intro A hA
        obtain ⟨_, _, hAf⟩ := mem_biUnion.mp hA
        exact mem_filter.mpr ⟨(mem_filter.mp A.2).1, (mem_filter.mp A.2).2, (mem_filter.mp hAf).2.2⟩
      · intro A _ B _ h; exact Subtype.ext h
      · intro b hb
        obtain ⟨hbL, hb3', hbQ⟩ := mem_filter.mp hb
        let A : ↑L3 := ⟨b, mem_filter.mpr ⟨hbL, hb3'⟩⟩
        exact ⟨A, mem_biUnion.mpr ⟨σinv (c3 A), mem_univ _, mem_filter.mpr ⟨mem_attach _ _, (hσinv _).symm, hbQ⟩⟩, rfl⟩
    · intro c1 _ c2 _ hne
      exact disjoint_left.mpr fun A h1 h2 => hne (hσ_inj ((mem_filter.mp h1).2.1.symm.trans (mem_filter.mp h2).2.1))
  have hqt_lb : qTri6 (S (σ 0) ∩ P).card + qTri6 (S (σ 1) ∩ P).card + qTri6 (S (σ 2) ∩ P).card +
      qTri6 (S (σ 3) ∩ P).card + qTri6 (S (σ 4) ∩ P).card + qTri3 (S (σ 5) ∩ P).card +
      qTri3 (S (σ 6) ∩ P).card ≤ (L.filter fun b => 3 ≤ b.card ∧ b ⊆ Q).card := by
    rw [← hqt_total, Fin.sum_univ_seven]
    have := hqt_col6 0 (by decide); have := hqt_col6 1 (by decide); have := hqt_col6 2 (by decide)
    have := hqt_col6 3 (by decide); have := hqt_col6 4 (by decide)
    have := hqt_col3 5 (by decide); have := hqt_col3 6 (by decide); omega
  have hFano_w0 : (S (σ 0) ∩ P).card = 0 → (L.filter fun b => 3 ≤ b.card ∧ b ⊆ Q).card ≤ 6 := by
    intro hw0
    have hS06 : (S (σ 0)).card = 6 := by rw [hScard]; simp [(hσ_lt5 0).mpr (by decide)]
    obtain ⟨A, B, _, _, _, hdisj, hEq⟩ := two_triples_of_card6 L3 h3_L3 c3 S hc3 hS (σ 0) hS06
    have hSP : (S (σ 0) ∩ P).card = (A.1 ∩ P).card + (B.1 ∩ P).card := by
      rw [hEq, union_inter_distrib_right, card_union_of_disjoint (hdisj.mono inter_subset_left inter_subset_left)]
    exact no_seven_Q_triples_with_disjoint_pair L hlin hb3 Q hQ7 A.1 B.1
      (mem_filter.mpr ⟨(mem_filter.mp A.2).1, (mem_filter.mp A.2).2, hsub_of_inter0 A.1 (by omega)⟩)
      (mem_filter.mpr ⟨(mem_filter.mp B.2).1, (mem_filter.mp B.2).2, hsub_of_inter0 B.1 (by omega)⟩)
      hdisj
  have hval_w0 : cntBit6 (stateU (ks 0)) (stateU (ks 1)) (stateU (ks 2)) (stateU (ks 3)) (stateU (ks 4)) (stateU (ks 5)) 0 = (S (σ 0) ∩ P).card := hcnt_w 0
  have hval_w1 : cntBit6 (stateU (ks 0)) (stateU (ks 1)) (stateU (ks 2)) (stateU (ks 3)) (stateU (ks 4)) (stateU (ks 5)) 1 = (S (σ 1) ∩ P).card := hcnt_w 1
  have hval_w2 : cntBit6 (stateU (ks 0)) (stateU (ks 1)) (stateU (ks 2)) (stateU (ks 3)) (stateU (ks 4)) (stateU (ks 5)) 2 = (S (σ 2) ∩ P).card := hcnt_w 2
  have hval_w3 : cntBit6 (stateU (ks 0)) (stateU (ks 1)) (stateU (ks 2)) (stateU (ks 3)) (stateU (ks 4)) (stateU (ks 5)) 3 = (S (σ 3) ∩ P).card := hcnt_w 3
  have hval_w4 : cntBit6 (stateU (ks 0)) (stateU (ks 1)) (stateU (ks 2)) (stateU (ks 3)) (stateU (ks 4)) (stateU (ks 5)) 4 = (S (σ 4) ∩ P).card := hcnt_w 4
  have hval_w5 : cntBit6 (stateU (ks 0)) (stateU (ks 1)) (stateU (ks 2)) (stateU (ks 3)) (stateU (ks 4)) (stateU (ks 5)) 5 = (S (σ 5) ∩ P).card := hcnt_w 5
  have hval_w6 : cntBit6 (stateU (ks 0)) (stateU (ks 1)) (stateU (ks 2)) (stateU (ks 3)) (stateU (ks 4)) (stateU (ks 5)) 6 = (S (σ 6) ∩ P).card := hcnt_w 6
  have hcb_56 : cntBoth6 (stateU (ks 0)) (stateU (ks 1)) (stateU (ks 2)) (stateU (ks 3)) (stateU (ks 4)) (stateU (ks 5)) 5 6 = (S (σ 5) ∩ S (σ 6) ∩ P).card := hcnt_both 5 6
  have hcb_05 : cntBoth6 (stateU (ks 0)) (stateU (ks 1)) (stateU (ks 2)) (stateU (ks 3)) (stateU (ks 4)) (stateU (ks 5)) 0 5 = (S (σ 0) ∩ S (σ 5) ∩ P).card := hcnt_both 0 5
  have hcb_15 : cntBoth6 (stateU (ks 0)) (stateU (ks 1)) (stateU (ks 2)) (stateU (ks 3)) (stateU (ks 4)) (stateU (ks 5)) 1 5 = (S (σ 1) ∩ S (σ 5) ∩ P).card := hcnt_both 1 5
  have hcb_25 : cntBoth6 (stateU (ks 0)) (stateU (ks 1)) (stateU (ks 2)) (stateU (ks 3)) (stateU (ks 4)) (stateU (ks 5)) 2 5 = (S (σ 2) ∩ S (σ 5) ∩ P).card := hcnt_both 2 5
  have hcb_35 : cntBoth6 (stateU (ks 0)) (stateU (ks 1)) (stateU (ks 2)) (stateU (ks 3)) (stateU (ks 4)) (stateU (ks 5)) 3 5 = (S (σ 3) ∩ S (σ 5) ∩ P).card := hcnt_both 3 5
  have hcb_45 : cntBoth6 (stateU (ks 0)) (stateU (ks 1)) (stateU (ks 2)) (stateU (ks 3)) (stateU (ks 4)) (stateU (ks 5)) 4 5 = (S (σ 4) ∩ S (σ 5) ∩ P).card := hcnt_both 4 5
  have hcb_06 : cntBoth6 (stateU (ks 0)) (stateU (ks 1)) (stateU (ks 2)) (stateU (ks 3)) (stateU (ks 4)) (stateU (ks 5)) 0 6 = (S (σ 0) ∩ S (σ 6) ∩ P).card := hcnt_both 0 6
  have hcb_16 : cntBoth6 (stateU (ks 0)) (stateU (ks 1)) (stateU (ks 2)) (stateU (ks 3)) (stateU (ks 4)) (stateU (ks 5)) 1 6 = (S (σ 1) ∩ S (σ 6) ∩ P).card := hcnt_both 1 6
  have hcb_26 : cntBoth6 (stateU (ks 0)) (stateU (ks 1)) (stateU (ks 2)) (stateU (ks 3)) (stateU (ks 4)) (stateU (ks 5)) 2 6 = (S (σ 2) ∩ S (σ 6) ∩ P).card := hcnt_both 2 6
  have hcb_36 : cntBoth6 (stateU (ks 0)) (stateU (ks 1)) (stateU (ks 2)) (stateU (ks 3)) (stateU (ks 4)) (stateU (ks 5)) 3 6 = (S (σ 3) ∩ S (σ 6) ∩ P).card := hcnt_both 3 6
  have hcb_46 : cntBoth6 (stateU (ks 0)) (stateU (ks 1)) (stateU (ks 2)) (stateU (ks 3)) (stateU (ks 4)) (stateU (ks 5)) 4 6 = (S (σ 4) ∩ S (σ 6) ∩ P).card := hcnt_both 4 6
  have hval : isValid6N1 (ks 0) (ks 1) (ks 2) (ks 3) (ks 4) (ks 5) = true := by
    unfold isValid6N1; dsimp only
    simp only [hsum_deg, Nat.beq_refl, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      hval_w0, hval_w1, hval_w2, hval_w3, hval_w4, hval_w5, hval_w6,
      hcb_56, hcb_05, hcb_15, hcb_25, hcb_35, hcb_45,
      hcb_06, hcb_16, hcb_26, hcb_36, hcb_46]
    have hw_mono : (Nat.ble (S (σ 0) ∩ P).card (S (σ 1) ∩ P).card &&
        Nat.ble (S (σ 1) ∩ P).card (S (σ 2) ∩ P).card &&
        Nat.ble (S (σ 2) ∩ P).card (S (σ 3) ∩ P).card &&
        Nat.ble (S (σ 3) ∩ P).card (S (σ 4) ∩ P).card &&
        Nat.ble (S (σ 5) ∩ P).card (S (σ 6) ∩ P).card &&
        Nat.ble (S (σ 6) ∩ P).card 3) = true := by
      simp only [Bool.and_eq_true, nat_ble_eq_true]
      have h63 : (S (σ 6) ∩ P).card ≤ 3 := (card_le_card inter_subset_left).trans (by rw [hScard]; simp [(hσ_lt5 6).not.mpr (by decide)])
      refine ⟨⟨⟨⟨⟨hτ5_mono 0 1 (by decide), hτ5_mono 1 2 (by decide)⟩, hτ5_mono 2 3 (by decide)⟩,
        hτ5_mono 3 4 (by decide)⟩, hτ2_mono 0 1 (by decide)⟩, h63⟩
    rw [hw_mono]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have h56b : Nat.ble (S (σ 5) ∩ S (σ 6) ∩ P).card 1 = true :=
      (nat_ble_eq_true _ _).mpr ((card_le_card inter_subset_left).trans hS_inter_56_full)
    rw [h56b]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hcdb : (Nat.ble (S (σ 0) ∩ S (σ 5) ∩ P).card 2 && Nat.ble (S (σ 1) ∩ S (σ 5) ∩ P).card 2 &&
        Nat.ble (S (σ 2) ∩ S (σ 5) ∩ P).card 2 && Nat.ble (S (σ 3) ∩ S (σ 5) ∩ P).card 2 &&
        Nat.ble (S (σ 4) ∩ S (σ 5) ∩ P).card 2 && Nat.ble (S (σ 0) ∩ S (σ 6) ∩ P).card 2 &&
        Nat.ble (S (σ 1) ∩ S (σ 6) ∩ P).card 2 && Nat.ble (S (σ 2) ∩ S (σ 6) ∩ P).card 2 &&
        Nat.ble (S (σ 3) ∩ S (σ 6) ∩ P).card 2 && Nat.ble (S (σ 4) ∩ S (σ 6) ∩ P).card 2) = true := by
      simp only [Bool.and_eq_true, nat_ble_eq_true]
      exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨hS_inter_cd 0 5 (by decide), hS_inter_cd 1 5 (by decide)⟩, hS_inter_cd 2 5 (by decide)⟩,
        hS_inter_cd 3 5 (by decide)⟩, hS_inter_cd 4 5 (by decide)⟩, hS_inter_cd 0 6 (by decide)⟩,
        hS_inter_cd 1 6 (by decide)⟩, hS_inter_cd 2 6 (by decide)⟩, hS_inter_cd 3 6 (by decide)⟩, hS_inter_cd 4 6 (by decide)⟩
    rw [hcdb]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, nat_ble_eq_true]
    have hqpb := q_pairs_bound L hlin Q; rw [hQ7] at hqpb
    change 2 * ∑ t ∈ L3, (t ∩ Q).card * ((t ∩ Q).card - 1) / 2 ≤ 7 * (7 - 1) at hqpb
    have hqtb := q_triples_bound L hlin hb3 Q; rw [hQ7] at hqtb
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    rw [ne_eq, Bool.and_eq_true, nat_beq_eq_true, nat_blt_eq_true]
    rintro ⟨hw0, hgt6⟩
    have := hFano_w0 hw0; omega
  have hdet_bon : ∀ (i : Fin 6) (c : Fin 7), slotV i ∉ S (σ c) →
      detZeroBon (stateU (ks 0)) (stateU (ks 1)) (stateU (ks 2)) (stateU (ks 3)) (stateU (ks 4)) (stateU (ks 5)) i.1 c.1 ≤
      (univ.filter fun u => u ∈ S (σ c) ∧ ∃ B ∈ L.filter (fun b => 3 ≤ b.card), slotV i ∈ B ∧ u ∈ B).card := by
    intro i c _
    unfold detZeroBon; dsimp only
    have hmu : (match i.1 with | 0 => stateU (ks 0) | 1 => stateU (ks 1) | 2 => stateU (ks 2) | 3 => stateU (ks 3) | 4 => stateU (ks 4) | _ => stateU (ks 5)) = stateU (ks i) := by fin_cases i <;> rfl
    rw [hmu]
    by_cases hcond : (Nat.blt c.1 5 && Nat.beq (cntBit6 (stateU (ks 0)) (stateU (ks 1)) (stateU (ks 2)) (stateU (ks 3)) (stateU (ks 4)) (stateU (ks 5)) c.1) 0 &&
        slotHasW1 (stateU (ks 0)) (stateU (ks 1)) (stateU (ks 2)) (stateU (ks 3)) (stateU (ks 4)) (stateU (ks 5)) (stateU (ks i))) = true
    · rw [if_pos hcond]
      simp only [Bool.and_eq_true, nat_blt_eq_true, nat_beq_eq_true, hcnt_w c] at hcond
      obtain ⟨⟨hclt5, hwz⟩, hsw1⟩ := hcond
      have hex_c0 : ∃ c0 : Fin 7, (S (σ c0) ∩ P).card = 1 ∧ slotV i ∈ S (σ c0) := by
        unfold slotHasW1 at hsw1
        simp only [Bool.or_eq_true, Bool.and_eq_true, nat_beq_eq_true,
          hval_w0, hval_w1, hval_w2, hval_w3, hval_w4, hval_w5, hval_w6] at hsw1
        rcases hsw1 with (((((⟨h, hb⟩ | ⟨h, hb⟩) | ⟨h, hb⟩) | ⟨h, hb⟩) | ⟨h, hb⟩) | ⟨h, hb⟩) | ⟨h, hb⟩
        · exact ⟨0, h, of_decide_eq_true ((hu_bit i 0).symm.trans hb)⟩
        · exact ⟨1, h, of_decide_eq_true ((hu_bit i 1).symm.trans hb)⟩
        · exact ⟨2, h, of_decide_eq_true ((hu_bit i 2).symm.trans hb)⟩
        · exact ⟨3, h, of_decide_eq_true ((hu_bit i 3).symm.trans hb)⟩
        · exact ⟨4, h, of_decide_eq_true ((hu_bit i 4).symm.trans hb)⟩
        · exact ⟨5, h, of_decide_eq_true ((hu_bit i 5).symm.trans hb)⟩
        · exact ⟨6, h, of_decide_eq_true ((hu_bit i 6).symm.trans hb)⟩
      obtain ⟨c0, hw0, hvc0⟩ := hex_c0
      have hScz6 : (S (σ c)).card = 6 := by rw [hScard]; simp [(hσ_lt5 c).mpr hclt5]
      exact det_zero_hit L L3 rfl h3_L3 c3 S hS σ P Q hPQ_disj hPQ_union hQ7
        (slotV i) (eP (π i)).2 c0 hvc0 hw0 c hScz6 hwz
    · rw [if_neg hcond]; exact Nat.zero_le _
  have hm2_close : ∀ (witFn : ℕ → ℕ),
      (S (σ 5) ∩ P).card = 1 → bitAt (stateU (ks 5)) 5 = true →
      (∀ c1 c2 : Fin 5, c1 < c2 → checkSched6 (ks 0) (ks 1) (ks 2) (ks 3) (ks 4) (ks 5)
        (witFn (pair10 c1.1 c2.1))
        (bonM2 (stateU (ks 0)) (stateU (ks 1)) (stateU (ks 2)) (stateU (ks 3)) (stateU (ks 4)) (stateU (ks 5)) c1.1 c2.1) = true) →
      False := by
    intro witFn hw5 hb5 hchk_fn
    have h5c : (S (σ 5)).card = 3 := by rw [hScard]; simp [(hσ_lt5 5).not.mpr (by decide)]
    obtain ⟨A5, _, hA5eq⟩ := single_triple_of_card3 L3 h3_L3 c3 S hc3 hS (σ 5) h5c
    have hv5 : slotV 5 ∈ A5.1 := hA5eq ▸ of_decide_eq_true ((hu_bit 5 5).symm.trans hb5)
    have hQ2 : (S (σ 5) ∩ Q).card = 2 := by
      have := card_union_of_disjoint (s := S (σ 5) ∩ P) (t := S (σ 5) ∩ Q)
        (hPQ_disj.mono inter_subset_right inter_subset_right)
      rw [← inter_union_distrib_left, hPQ_union, inter_univ, h5c] at this; omega
    obtain ⟨q1, hq1, q2, hq2, hq12⟩ := one_lt_card.mp (by omega : 1 < (S (σ 5) ∩ Q).card)
    have hex_q : ∃ q ∈ S (σ 5) ∩ Q, q ∉ S (σ 6) := by
      by_cases h1 : q1 ∉ S (σ 6)
      · exact ⟨q1, hq1, h1⟩
      · push Not at h1
        by_cases h2 : q2 ∉ S (σ 6)
        · exact ⟨q2, hq2, h2⟩
        · push Not at h2
          have hsub : ({q1, q2} : Finset (Fin 13)) ⊆ S (σ 5) ∩ S (σ 6) := by
            intro x hx; simp only [mem_insert, mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact mem_inter.mpr ⟨(mem_inter.mp hq1).1, h1⟩
            · exact mem_inter.mpr ⟨(mem_inter.mp hq2).1, h2⟩
          have h2le := card_le_card hsub; rw [card_pair hq12] at h2le; omega
    obtain ⟨q, hq5Q, hqnot6⟩ := hex_q
    obtain ⟨hq5, hqQ⟩ := mem_inter.mp hq5Q
    obtain ⟨c1, c2, h12lt, _, _, hqc1, hqc2⟩ := q_two_big_colors_of_not_small L3 c3 S hc3 hS σ hσ_inj
      q (mem_filter.mp hqQ).2 5 (Or.inl rfl) (Or.inr hqnot6)
    refine close_of_checkSched6 L hsize hlin hcov hb3 hMcore c3 S hc3 hS hScard σ hσ_inj hσ_lt5
      slotV ks hslot_mem hslot_inj hd_eq hu_bit
      (bonM2 (stateU (ks 0)) (stateU (ks 1)) (stateU (ks 2)) (stateU (ks 3)) (stateU (ks 4)) (stateU (ks 5)) c1.1 c2.1)
      ?_ (witFn (pair10 c1.1 c2.1)) (hchk_fn c1 c2 h12lt)
    intro i c hnotS
    unfold bonM2
    by_cases hb : (Nat.beq i.1 5 && (Nat.beq c.1 c1.1 || Nat.beq c.1 c2.1)) = true
    · rw [if_pos hb]
      simp only [Bool.and_eq_true, Bool.or_eq_true, nat_beq_eq_true] at hb
      have hi5 : i = 5 := Fin.ext hb.1
      rw [hi5]
      rcases hb.2 with hc | hc
      · have : c = ⟨c1.1, by omega⟩ := Fin.ext hc; rw [this]
        exact hit_ge_one_of_common_triple L _ (slotV 5) q A5.1 A5.2 hv5 (hA5eq ▸ hq5) hqc1
      · have : c = ⟨c2.1, by omega⟩ := Fin.ext hc; rw [this]
        exact hit_ge_one_of_common_triple L _ (slotV 5) q A5.1 A5.2 hv5 (hA5eq ▸ hq5) hqc2
    · rw [if_neg hb]; exact hdet_bon i c hnotS
  by_cases hm2 : isM2 (idx6 (ks 0) (ks 1) (ks 2) (ks 3) (ks 4) (ks 5)) = true
  · unfold isM2 at hm2
    simp only [Bool.or_eq_true, nat_beq_eq_true] at hm2
    rcases hm2 with (heq | heq) | heq
    · obtain ⟨hk0, hk1, hk2, hk3, hk4, hk5⟩ := idx6_inj _ _ _ _ _ _ m2_0_k0 m2_0_k1 m2_0_k2 m2_0_k3 m2_0_k4 m2_0_k5
        (hks_lt 0) (hks_lt 1) (hks_lt 2) (hks_lt 3) (hks_lt 4) (hks_lt 5)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (heq.trans (by decide))
      exact hm2_close m2_0_wit (by rw [← hval_w5, hk0, hk1, hk2, hk3, hk4, hk5]; exact m2_0_props.1)
        (by rw [hk5]; exact m2_0_props.2) (fun c1 c2 h => by rw [hk0, hk1, hk2, hk3, hk4, hk5]; exact chk_m2_0 c1 c2 h)
    · obtain ⟨hk0, hk1, hk2, hk3, hk4, hk5⟩ := idx6_inj _ _ _ _ _ _ m2_1_k0 m2_1_k1 m2_1_k2 m2_1_k3 m2_1_k4 m2_1_k5
        (hks_lt 0) (hks_lt 1) (hks_lt 2) (hks_lt 3) (hks_lt 4) (hks_lt 5)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (heq.trans (by decide))
      exact hm2_close m2_1_wit (by rw [← hval_w5, hk0, hk1, hk2, hk3, hk4, hk5]; exact m2_1_props.1)
        (by rw [hk5]; exact m2_1_props.2) (fun c1 c2 h => by rw [hk0, hk1, hk2, hk3, hk4, hk5]; exact chk_m2_1 c1 c2 h)
    · obtain ⟨hk0, hk1, hk2, hk3, hk4, hk5⟩ := idx6_inj _ _ _ _ _ _ m2_2_k0 m2_2_k1 m2_2_k2 m2_2_k3 m2_2_k4 m2_2_k5
        (hks_lt 0) (hks_lt 1) (hks_lt 2) (hks_lt 3) (hks_lt 4) (hks_lt 5)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (heq.trans (by decide))
      exact hm2_close m2_2_wit (by rw [← hval_w5, hk0, hk1, hk2, hk3, hk4, hk5]; exact m2_2_props.1)
        (by rw [hk5]; exact m2_2_props.2) (fun c1 c2 h => by rw [hk0, hk1, hk2, hk3, hk4, hk5]; exact chk_m2_2 c1 c2 h)
  · have hnotM2 : isM2 (idx6 (ks 0) (ks 1) (ks 2) (ks 3) (ks 4) (ks 5)) = false :=
      Bool.eq_false_iff.mpr hm2
    rcases chk_all (ks 0) (ks 1) (ks 2) (ks 3) (ks 4) (ks 5)
      (hπ_mono 0 1 (by decide)) (hπ_mono 1 2 (by decide)) (hπ_mono 2 3 (by decide))
      (hπ_mono 3 4 (by decide)) (hπ_mono 4 5 (by decide)) (hks_lt 5) hval hnotM2 with ⟨w, hma⟩ | ⟨w, hw⟩
    · unfold checkMA at hma; dsimp only at hma
      simp only [Bool.and_eq_true, Bool.or_eq_true] at hma
      let vs1 : Fin 6 := ⟨(w / 128 ^ 6) % 6, Nat.mod_lt _ (by decide)⟩
      let vs2 : Fin 6 := ⟨((w / 128 ^ 6) / 6) % 6, Nat.mod_lt _ (by decide)⟩
      have hm1 : (match vs1.1 with | 0 => ks 0 | 1 => ks 1 | 2 => ks 2 | 3 => ks 3 | 4 => ks 4 | _ => ks 5) = ks vs1 := fin6_match ks vs1
      have hm2' : (match vs2.1 with | 0 => ks 0 | 1 => ks 1 | 2 => ks 2 | 3 => ks 3 | 4 => ks 4 | _ => ks 5) = ks vs2 := fin6_match ks vs2
      have hshared : ∃ t ∈ L.filter (fun b => 3 ≤ b.card), slotV vs1 ∈ t ∧ slotV vs2 ∈ t := by
        have hbits := hma.1
        change (bitAt (stateU (match vs1.1 with | 0 => ks 0 | 1 => ks 1 | 2 => ks 2 | 3 => ks 3 | 4 => ks 4 | _ => ks 5)) 5 = true ∧
                bitAt (stateU (match vs2.1 with | 0 => ks 0 | 1 => ks 1 | 2 => ks 2 | 3 => ks 3 | 4 => ks 4 | _ => ks 5)) 5 = true) ∨
               (bitAt (stateU (match vs1.1 with | 0 => ks 0 | 1 => ks 1 | 2 => ks 2 | 3 => ks 3 | 4 => ks 4 | _ => ks 5)) 6 = true ∧
                bitAt (stateU (match vs2.1 with | 0 => ks 0 | 1 => ks 1 | 2 => ks 2 | 3 => ks 3 | 4 => ks 4 | _ => ks 5)) 6 = true) at hbits
        rw [hm1, hm2'] at hbits
        rcases hbits with ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩
        · have h5c : (S (σ 5)).card = 3 := by rw [hScard]; simp [(hσ_lt5 5).not.mpr (by decide)]
          obtain ⟨A5, _, hA5eq⟩ := single_triple_of_card3 L3 h3_L3 c3 S hc3 hS (σ 5) h5c
          exact ⟨A5.1, A5.2, hA5eq ▸ of_decide_eq_true ((hu_bit vs1 5).symm.trans hb1),
                             hA5eq ▸ of_decide_eq_true ((hu_bit vs2 5).symm.trans hb2)⟩
        · have h6c : (S (σ 6)).card = 3 := by rw [hScard]; simp [(hσ_lt5 6).not.mpr (by decide)]
          obtain ⟨A6, _, hA6eq⟩ := single_triple_of_card3 L3 h3_L3 c3 S hc3 hS (σ 6) h6c
          exact ⟨A6.1, A6.2, hA6eq ▸ of_decide_eq_true ((hu_bit vs1 6).symm.trans hb1),
                             hA6eq ▸ of_decide_eq_true ((hu_bit vs2 6).symm.trans hb2)⟩
      exact close_of_checkSched6T2 L hsize hlin hcov hb3 hMcore c3 S hc3 hS hScard σ hσ_inj hσ_lt5
        slotV ks hslot_mem hslot_inj hd_eq hu_bit (fun _ _ => 0) (fun _ _ _ => Nat.zero_le _) w hma.2
        (Or.inr ⟨le_of_eq hn3_one, hshared⟩)
    · exact close_of_checkSched6 L hsize hlin hcov hb3 hMcore c3 S hc3 hS hScard σ hσ_inj hσ_lt5
        slotV ks hslot_mem hslot_inj hd_eq hu_bit
        (detZeroBon (stateU (ks 0)) (stateU (ks 1)) (stateU (ks 2)) (stateU (ks 3)) (stateU (ks 4)) (stateU (ks 5)))
        hdet_bon w hw

end E19H1R1H2H2

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1.H2 := by
  exact E19H1R1H2H2.h2_solution
