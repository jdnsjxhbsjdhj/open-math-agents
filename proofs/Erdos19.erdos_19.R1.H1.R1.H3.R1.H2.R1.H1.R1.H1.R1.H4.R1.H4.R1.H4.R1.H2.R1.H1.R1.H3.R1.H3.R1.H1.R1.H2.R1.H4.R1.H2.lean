import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1

/-!
# Proof of `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H4.R1.H2.R1.H1.R1.H3.R1.H3.R1.H1.R1.H2.R1.H4.R1.H2`

Closes `|L_3| = 12`, `Δ_3 = 4`, `[6,6,6,6,6,3,3]`, `|P| = 6`, `n_3 = 4` (`5049` canonical tuples:
`4927` via `detZeroBon` including Fano Mode 7, `111` via Mode 1, `5` via Mode 1Q, `2` via Mode 2,
`2` via Mode 3, `1` via Mode 4, `1` via Mode 8).
-/

namespace E19H1R1H2H4H2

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

private inductive MTree
  | e
  | n (k v : ℕ) (l r : MTree)

private def ml (k v : ℕ) : MTree := MTree.n k v MTree.e MTree.e

private def MTree.find : MTree → ℕ → ℕ
  | MTree.e, _ => 0
  | MTree.n k v l r, x => if Nat.blt x k then l.find x else if Nat.beq x k then v else r.find x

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
  if (Nat.blt c 5 && Nat.beq (cntBit6 u0 u1 u2 u3 u4 u5 c) 0 && slotHasW1 u0 u1 u2 u3 u4 u5 ui) ||
     (Nat.blt c 3 && Nat.beq (cntBit6 u0 u1 u2 u3 u4 u5 0) 0 &&
      Nat.beq (cntBit6 u0 u1 u2 u3 u4 u5 1) 0 &&
      Nat.beq (cntBit6 u0 u1 u2 u3 u4 u5 2) 0 &&
      Nat.beq (cntBit6 u0 u1 u2 u3 u4 u5 3) 2 && bitAt ui 3)
  then 1 else 0

private def pair10 (c1 c2 : ℕ) : ℕ :=
  match c1, c2 with
  | 0, 1 => 0 | 0, 2 => 1 | 0, 3 => 2 | 0, 4 => 3
  | 1, 2 => 4 | 1, 3 => 5 | 1, 4 => 6
  | 2, 3 => 7 | 2, 4 => 8 | _, _ => 9

private def pair6 (a b : ℕ) : ℕ :=
  match a, b with
  | 0, 1 => 0 | 0, 2 => 1 | 0, 3 => 2
  | 1, 2 => 3 | 1, 3 => 4 | _, _ => 5

private def bonM1 (u0 u1 u2 u3 u4 u5 i0 c1 c2 i c : ℕ) : ℕ :=
  if Nat.beq i i0 && (Nat.beq c c1 || Nat.beq c c2) then 1
  else detZeroBon u0 u1 u2 u3 u4 u5 i c

private def bonPair2 (u0 u1 u2 u3 u4 u5 i0 i1 c1 c2 i c : ℕ) : ℕ :=
  if (Nat.beq i i0 || Nat.beq i i1) && (Nat.beq c c1 || Nat.beq c c2) then 1
  else detZeroBon u0 u1 u2 u3 u4 u5 i c

private def isSpecKey (key : ℕ) : Bool :=
  Nat.beq key 237446953 || Nat.beq key 237447069 || Nat.beq key 488681522 || Nat.beq key 490095242 || Nat.beq key 488607514 || Nat.beq key 408758769

private def isValid6N4 (k0 k1 k2 k3 k4 k5 : ℕ) : Bool :=
  let d0 := stateDeg k0; let d1 := stateDeg k1; let d2 := stateDeg k2
  let d3 := stateDeg k3; let d4 := stateDeg k4; let d5 := stateDeg k5
  if !Nat.beq (d0 + d1 + d2 + d3 + d4 + d5) 12 then false else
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

set_option maxRecDepth 200000 in
private def wTree0 : WTree := N 175886591 (N 172251762 (N 170912915 (N 170838070 (N 170253573 (N 170228403 (N 170228345 (N 170227620 (L 0x114c271c2364) (nl 170228341 0x11aae163260 0x194b8c517860)) (N 170228374 (nl 170228346 0x11a9e163260 0x141a971c2364) (nl 170228402 0x114c471c2362 0x1014c471c2362))) (N 170252730 (N 170230026 (nl 170229186 0x11ace163260 0x11b899c3260) (nl 170230027 0xf11b899c3260 0x11f05963260)) (N 170252761 (nl 170252732 0x194b8c50f860 0x12a9e163260) (nl 170252790 0x114c471c2362 0x12ace163160)))) (N 170816204 (N 170254414 (N 170254412 (L 0x12b899c3160) (nl 170254413 0x14f04d63260 0xf12b899c3160)) (N 170303190 (nl 170278801 0x12f05963160 0x1c704d33160) (nl 170816200 0x2c704cb3160 0x14b1d11b860))) (N 170816262 (N 170816233 (nl 170816205 0x11b8c333860 0x2c1a97192370) (nl 170816261 0x111d053a2a64 0x1011d053a2a64)) (N 170837345 (nl 170837316 0x11b4d133860 0x111d059a2a62) (nl 170838066 0x11b2d133860 0x491aac963860))))) (N 170862457 (N 170839752 (N 170838127 (N 170838071 (L 0x11b8c533860) (nl 170838099 0x2c1b853c2364 0x111d055a2a64)) (N 170838911 (nl 170838128 0x1011d055a2a64 0x11b4d133860) (nl 170839751 0x11b89993860 0xf11b89993860))) (N 170861647 (N 170861618 (nl 170861614 0x11f07133260 0x311aac963860) (nl 170861619 0x11b8c92b860 0x2c1b859c22e2)) (N 170861676 (nl 170861675 0x111d059a2a62 0x1011d059a2a62) (nl 170862455 0x11b4d12b860 0x311aac363860)))) (N 170886846 (N 170864137 (N 170862515 (nl 170862486 0x12b8c52b860 0x112d055a2a62) (nl 170863298 0x12b4d12b860 0x12b8998b860)) (N 170864139 (nl 170864138 0x1c704d2b260 0xf12b8998b860) (nl 170886007 0x12f0712b260 0x1538c91b860))) (N 170911233 (N 170910395 (nl 170888526 0x1638c51b860 0x1c70551b260) (nl 170910396 0xf1538c91b860 0x1570d09aa60)) (N 170911235 (nl 170911234 0x14f0d09aa60 0xf1638c51b860) (nl 170912074 0x14f0d09aa60 0x1c70949b260)))))) (N 171570548 (N 171545293 (N 171521019 (N 171520958 (N 171520208 (L 0x2c70549b260) (nl 171520237 0x111d059a2a62 0x11b2d133860)) (N 171520963 (nl 171520962 0x14b1d11b860 0x11b8c533860) (nl 171520991 0x2c32947a2a70 0x111d055a2a64))) (N 171522644 (N 171521803 (nl 171521020 0x1011d055a2a64 0x11b4d133860) (nl 171522643 0x11b89993860 0xf11b89993860)) (N 171545264 (nl 171545260 0x11f07133260 0x14b2d117860) (nl 171545265 0x11b8c533860 0x2c2a355a2a70)))) (N 171568869 (N 171568808 (N 171545321 (L 0x111d055a2a64) (nl 171545322 0x1011d055a2a64 0x11b4d133860)) (N 171568813 (nl 171568812 0x14b2d10f860 0x11b8c92b860) (nl 171568841 0x2c32359a28f0 0x111d059a2a62))) (N 171569680 (N 171569649 (nl 171568870 0x1011d059a2a62 0x11b4d12b860) (nl 171569651 0x14b2d10f860 0x12b8c52b860)) (N 171569708 (nl 171569707 0x112d055a2a62 0x18a6d12b860) (nl 171569709 0x1012d055a2a62 0x12b4d12b860))))) (N 172227431 (N 171618427 (N 171594040 (N 171571389 (L 0x1c26998b860) (nl 171593201 0x2c26598b860 0x1538c91b860)) (N 171617589 (nl 171594096 0x1638c51b860 0x18acd11b860) (nl 171617590 0xf1538c91b860 0x1570d09aa60))) (N 171618485 (N 171618429 (nl 171618428 0x14f0d09aa60 0xf1638c51b860) (nl 171618456 0x14f0d09aa60 0x18ccd09b860)) (N 172227402 (nl 172227398 0x28acd09b860 0x14b1d11b860) (nl 172227403 0x11b8c933860 0x442a359a2970)))) (N 172229921 (N 172228241 (N 172227460 (nl 172227459 0x111d059a2964 0x1011d059a2964) (nl 172228239 0x11b4d133860 0x14b1d11b860)) (N 172228299 (nl 172228270 0x12b8c533860 0x112d055a2964) (nl 172229082 0x12b1d133860 0x12b89593860))) (N 172251704 (N 172229923 (nl 172229922 0x1c704d33160 0xf12b89593860) (nl 172251700 0x12f07133160 0x14b2d117860)) (N 172251733 (nl 172251705 0x11b8c933860 0x2c2a359a2970) (nl 172251761 0x111d059a2964 0x1011d059a2964))))))) (N 174472027 (N 172937202 (N 172276147 (N 172253440 (N 172252572 (N 172252541 (L 0x11b4d133860) (nl 172252543 0x14b2d117860 0x12b8c533860)) (N 172252600 (nl 172252599 0x112d055a2964 0x18a6d133860) (nl 172252601 0x1012d055a2964 0x12b2d133860))) (N 172276065 (N 172276060 (nl 172254281 0x1c269593860 0x2c265593860) (nl 172276064 0x14b4d10f860 0x11b8c92b860)) (N 172276091 (nl 172276089 0x2c1a559a2970 0x14b2d10f860) (nl 172276120 0x12b8c92b860 0x112d059a2962)))) (N 172324842 (N 172300453 (N 172276148 (L 0x18a6d12b860) (nl 172276149 0x1012d059a2962 0x12b4d12b860)) (N 172300536 (nl 172300480 0x1538c91b860 0x14b8c91b860) (nl 172324841 0x18acd11b860 0xf1538c91b860))) (N 172324896 (N 172324868 (nl 172324867 0x14f0d09a960 0x14f0d09a960) (nl 172324869 0xf14b8c91b860 0x1670d09a960)) (N 172934683 (nl 172324925 0x18ccd09b860 0x28acd09b860) (nl 172935522 0x1538e192360 0x14b8e192360))))) (N 173666265 (N 173032148 (N 172959880 (N 172958985 (L 0x1c705592360) (nl 172959824 0x1538e192360 0x14b8e192360)) (N 172983372 (nl 172983345 0x1c2ae192360 0x14b8e18a360) (nl 172983428 0x1638e18a360 0x1c2ce18a360))) (N 173642802 (N 173641964 (nl 173641963 0x1c70d08e360 0xf1538e192360) (nl 173642801 0x11f0d131a60 0x18f0d131360)) (N 173643642 (nl 173642803 0xf14b8e192360 0x12f0d131960) (nl 173644483 0x1c709591360 0x2c705591360)))) (N 173690626 (N 173667105 (N 173667103 (nl 173666266 0xf1538e192360 0x11f0d131a60) (nl 173667104 0x18f0d131360 0xf14b8e192360)) (N 173667161 (nl 173667132 0x12f0d131960 0x1c4ae191360) (nl 173690625 0x2c2ae191360 0xf14b8e18a360))) (N 173690680 (N 173690652 (nl 173690651 0x11f0d129a60 0x18f0d129360) (nl 173690653 0xf1638e18a360 0x12f0d129a60)) (N 173715040 (nl 173690709 0x1c4ce189360 0x2c2ce189360) (nl 173739429 0x1c70d10d360 0x2c70d08d360)))))) (N 175179428 (N 174499002 (N 174476352 (N 174474670 (N 174474554 (L 0x194b8c517260) (nl 174474641 0x11a9e163260 0x111c271c2664)) (N 174475511 (nl 174474671 0x11aae163260 0x142a371c2662) (nl 174476323 0x11aaa9c3460 0x11ca69c3460))) (N 174498944 (N 174498941 (nl 174498939 0x311a94d92c60 0x194b8e10f260) (nl 174498943 0x12a9e163260 0x11a9e163260)) (N 174499000 (nl 174498972 0x141a971c2364 0x111c471c2662) (nl 174499001 0x1011c471c2662 0x11ace163260)))) (N 174547721 (N 174523332 (N 174500682 (nl 174499842 0x141a571c2662 0x11aca9c3460) (nl 174500683 0x21ac69c3460 0x11a571c2660)) (N 174547717 (nl 174523390 0x11b8e133260 0x11ace153460) (nl 174547720 0x18f0d09a660 0xf11b8e133260))) (N 174547779 (N 174547750 (nl 174547722 0x11f0d0d2660 0x141b8e09a661) (nl 174547778 0x11cce0d3460 0x21ace0d3460)) (N 175179312 (nl 175179221 0x11a5b0ab260 0x19c23c533860) (nl 175179399 0x11a9e163260 0x111c271c2664))))) (N 175205379 (N 175203701 (N 175181081 (N 175179429 (L 0x11aae163260) (nl 175180269 0x142a371c2662 0x11aaa9c3460)) (N 175203697 (nl 175181110 0x11ca69c3460 0x191a94d92c60) (nl 175203699 0x194b8c50f860 0x12a9e163260))) (N 175203759 (N 175203730 (nl 175203702 0x11a9e163260 0x442a371c2662) (nl 175203758 0x111c471c2662 0x1011c471c2662)) (N 175204542 (nl 175203760 0x11ace163260 0x141a571c2662) (nl 175204600 0x11b899c3260 0x11aca9c3460)))) (N 175254160 (N 175205412 (N 175205383 (nl 175205382 0x14f04d63260 0xf11b899c3260) (nl 175205384 0x11f05963260 0x141b84dc2661)) (N 175205441 (nl 175205440 0x11cc69c3460 0x21ac69c3460) (nl 175229772 0x11a571c2660 0x11f05953460))) (N 175885839 (N 175885661 (nl 175254161 0x21f058d3460 0x11f04ce2660) (nl 175885752 0x19c23c933860 0x11a9e163160)) (N 175885869 (nl 175885868 0x111c171c2564 0x11a9e163160) (nl 175886589 0x142a371c2564 0x194b8c517860)))))))) (N 178742627 (N 177327223 (N 175961439 (N 175888333 (N 175887434 (N 175886622 (N 175886593 (L 0x12a9e163160) (nl 175886594 0x11a9e163160 0x1432971c21e4)) (N 175886651 (nl 175886650 0x111c471c2564 0x1011c471c2564) (nl 175886652 0x11ace163160 0x141a571c2564))) (N 175888275 (N 175888271 (nl 175887492 0x11b899c3160 0x11aca9c3460) (nl 175888274 0x14f04d63160 0xf11b899c3160)) (N 175888304 (nl 175888276 0x11f05963160 0x141b84dc24e4) (nl 175888332 0x11cc69c3460 0x21ac69c3460)))) (N 175912660 (N 175911009 (N 175910978 (L 0x11a571c2560) (nl 175910980 0x194b8c50f860 0x12a9e163160)) (N 175911821 (nl 175911038 0x112c471c2562 0x12ace163160) (nl 175911879 0x12b899c3160 0x12a9a9c3460))) (N 175912720 (N 175912662 (nl 175912661 0x14f04d63160 0xf12b899c3160) (nl 175912691 0x12f05963160 0x12c969c3460)) (N 175937051 (nl 175937049 0x192ac478ac60 0x1c704d33160) (nl 175961438 0x12f05553460 0x2c704cb3160))))) (N 177301155 (N 176618319 (N 176593874 (N 175961440 (L 0x22f054d3460) (nl 176593149 0x19670469ac60 0x14b2d1c2360)) (N 176595556 (nl 176593932 0x14b8c5c2360 0x1534d1c2360) (nl 176618261 0x157069a2360 0x1638c5c2360))) (N 177300401 (N 176619943 (nl 176619941 0x14b4d1c2360 0x18f059a2360) (nl 176668719 0x14f069a2360 0x347054d2360)) (N 177301151 (nl 177300430 0x14d2d1c1360 0x11a9b1c1360) (nl 177301154 0x14f0c561360 0xf14b8c5c2360)))) (N 177325540 (N 177301213 (N 177301184 (nl 177301156 0x1570d151360 0x442a3e1a1652) (nl 177301212 0x1554d1c1360 0x2534d1c1360)) (N 177302836 (nl 177301996 0x11acb1c1360 0x1570a9a1360) (nl 177302837 0x257069a1360 0x11f05961360))) (N 177325600 (N 177325542 (nl 177325541 0x14f0c561360 0xf1638c5c2360) (nl 177325571 0x1670d149360 0x14d4d1c1360)) (N 177326383 (nl 177326381 0x12acb1c11e0 0x18f099a1360) (nl 177327222 0x14f0a9a1360 0x28f059a1360)))))) (N 178060694 (N 178035349 (N 178013598 (N 177376000 (N 177327224 (L 0x24f069a1360) (nl 177351611 0x12f059611e0 0x34705551360)) (N 178011046 (nl 178008436 0x2c704cb11e0 0x11a9d153860) (nl 178011075 0x111c253c2c64 0x11aac363860))) (N 178032823 (N 178014440 (nl 178013599 0x11a9a5c3460 0x14c2a87c3225) (nl 178032821 0x142a355c2c64 0x194b8c50f260)) (N 178035344 (nl 178034503 0x12a9d14b860 0x14f04d63260) (nl 178035348 0x194b8e10f260 0x11a9d14b860)))) (N 178036306 (N 178035435 (N 178035405 (nl 178035377 0x5c2a35592c70 0x111c453c2c64) (nl 178035406 0x1011c453c2c64 0x11acc363860)) (N 178035465 (nl 178035464 0x111c253c2c64 0x11aac363860) (nl 178036305 0x1432353c2c64 0x11aaa9c3460))) (N 178037147 (N 178037118 (nl 178037117 0x14c2a8bc3223 0x11ca69c3460) (nl 178037146 0x14c4a4bc3223 0x311b84dc2660)) (N 178059853 (nl 178059737 0x142a359c2c62 0x11b8c333860) (nl 178059854 0x11aad153860 0x142a37133862))))) (N 178108631 (N 178084242 (N 178084125 (N 178061506 (L 0x191a9a91b460) (nl 178061535 0x191c9691b460 0x191a9691b460)) (N 178084213 (nl 178084126 0xf11b8c333860 0x11f0d0b2a60) (nl 178084214 0x11cad0d3860 0x1042a37133862))) (N 178085894 (N 178085054 (nl 178084243 0x191a9b09b260 0x142a3e0b2c62) (nl 178085083 0x191c9a89b460 0x191a9a89b460)) (N 178108515 (nl 178085895 0x1a1c9689b460 0x191c9689b460) (nl 178108602 0x191a9e163260 0x111c253c2c64)))) (N 178135543 (N 178110313 (N 178109472 (nl 178108632 0x11aac363860 0x1432353c2c64) (nl 178110284 0x11aaa9c3460 0x11ca69c3460)) (N 178111155 (nl 178111154 0x311b84b8a660 0x11a9a5c3460) (nl 178111996 0x14c2a87c3225 0x142a355c2c64))) (N 178159933 (N 178159903 (nl 178136385 0x491a69963860 0x142a35563864) (nl 178159932 0x491c698e3860 0x491a698e3860)) (N 178185163 (nl 178184321 0x142a394e3864 0x91a9a523864) (nl 178742625 0x142a35563864 0x194b8e10f160))))))) (N 178841983 (N 178791465 (N 178767018 (N 178742687 (N 178742656 (N 178742629 (L 0x12a9d14b860) (nl 178742630 0x11a9d14b860 0xd4c235392370)) (N 178742685 (nl 178742658 0x112c453c2c62 0x111c453c2c64) (nl 178742686 0x12acc363860 0x1011c453c2c64))) (N 178744368 (N 178743528 (nl 178742688 0x11acc363860 0x5c33847924f0) (nl 178743529 0x11aca9c3460 0x14c2c8bc3123)) (N 178744370 (nl 178744369 0x21ac69c3460 0x11a559c2c60) (nl 178767016 0x141a559c2c62 0x12b8c333860)))) (N 178791404 (N 178767917 (N 178767076 (L 0x11b8c333860) (nl 178767077 0x11acd153860 0x141a57133862)) (N 178768758 (nl 178768757 0x11a59963860 0x21a55963860) (nl 178791403 0x11a55963860 0x14f0c29ac60))) (N 178791408 (N 178791406 (nl 178791405 0xf12b8c333860 0x12f0d0b2960) (nl 178791407 0xf11b8c333860 0x11f0d0b2960)) (N 178791437 (nl 178791436 0x141a9e09ac64 0x11ccd0d3860) (nl 178791464 0x1041a57133862 0x21acd0d3860))))) (N 178815912 (N 178815794 (N 178792305 (N 178791466 (L 0x11a5b0b3860) (nl 178792277 0x141a5e0b2c62 0x11c598e3860)) (N 178793146 (nl 178792306 0x21a598e3860 0x11a598e3860) (nl 178815792 0x21a558e3860 0x391a9c582c70))) (N 178815853 (N 178815797 (nl 178815796 0x192a9e163160 0x191a9e163160) (nl 178815825 0xd4a2353a2370 0x111c453c2c64)) (N 178815855 (nl 178815854 0x1011c453c2c64 0x11acc363860) (nl 178815883 0x5c2b8478a670 0x111c253c2c64)))) (N 178817566 (N 178816754 (N 178816695 (nl 178815913 0x11aac363860 0x1432353c2c64) (nl 178816753 0x11aca9c3460 0x11aaa9c3460)) (N 178817536 (nl 178817535 0x14c2399c3125 0x21ac69c3460) (nl 178817565 0x11a559c2c60 0x11ca69c3460))) (N 178818436 (N 178817595 (nl 178817594 0x14c4359c3125 0x491a565a2660) (nl 178818435 0x142a359c2c62 0x11a9a5c3460)) (N 178841142 (nl 178819277 0x14a2a87c3425 0x142a355c2c64) (nl 178841954 0x314b8871b860 0x314d8471b860)))))) (N 180205968 (N 179498745 (N 178867184 (N 178843666 (N 178841984 (L 0x314b8471b860) (nl 178842824 0x142a35963862 0x311a9b11b860)) (N 178866343 (nl 178866342 0x142a35563864 0x324d8469b860) (nl 178866344 0x314d8469b860 0x142c358e3862))) (N 179498684 (N 178867214 (nl 178867213 0x311c9b09b860 0x311a9b09b860) (nl 179474357 0x142a394e3864 0x11a5e132c60)) (N 179498689 (nl 179498688 0x18f0d09a660 0x11f0d0b2a60) (nl 179498717 0x141b8e09a661 0x11c5e0b2c60)))) (N 179524875 (N 179523193 (N 179523077 (nl 179498746 0x21a5e0b2c60 0x11a5e0b2c60) (nl 179523135 0x11b8c3c2660 0x11acd1c2a60)) (N 179524034 (nl 179523194 0x11aad1c2a60 0x142a371c2662) (nl 179524846 0x191a9b1c2360 0x191c971c2360))) (N 179549264 (N 179525716 (nl 179524876 0x191a971c2360 0x142a359c2c62) (nl 179526558 0x191a9b1c2360 0x142a355c2c64)) (N 179574494 (nl 179573624 0x354b8471a270 0x354d8469a270) (nl 180205965 0x4d1a594e2270 0x28f0d099660))))) (N 180230474 (N 180230357 (N 180205997 (N 180205969 (L 0x21f0d0b1a60) (nl 180205970 0x11f0b099660 0x141d8e099661)) (N 180206026 (nl 180205998 0x21c5e0b1c60 0x11c5e0b1c60) (nl 180230354 0x21a5e0b1c60 0x14f0c361360))) (N 180230415 (N 180230359 (nl 180230358 0xf11b8c3c2660 0x11f0d145660) (nl 180230387 0x141b1e1a1646 0x11ccd1c1a60)) (N 180230445 (nl 180230416 0x21acd1c1a60 0x11a5b1c1660) (nl 180230446 0x11cad1c1a60 0x1042a371c2662)))) (N 180232968 (N 180231316 (N 180231286 (nl 180230475 0x191a9b1c1360 0x141a9e1a1a46) (nl 180231315 0x191c9b1c1360 0x191a9b1c1360)) (N 180232127 (nl 180232126 0x142a399c1c62 0x1a1c971c1360) (nl 180232128 0x191c971c1360 0x142c359c1c62))) (N 180256516 (N 180232998 (nl 180232997 0x191c9b1c1360 0x191a9b1c1360) (nl 180255704 0x142a395c1c64 0x354b88719270)) (N 180280904 (nl 180257386 0x354d84719270 0x4d1a59561270) (nl 180281746 0x364d84699270 0x4d1c594e1270))))))))

set_option maxRecDepth 200000 in
private def wTree1 : WTree := N 213245524 (N 195790627 (N 194200930 (N 192736055 (N 192053078 (N 191371923 (N 191346696 (N 191345856 (N 191345851 (nl 191345130 0x111c85392a70 0x11b8c933860) (nl 191345855 0x14b8c517860 0x11b8c533860)) (N 191345912 (nl 191345884 0x1432947a2a70 0x111c85592a70) (nl 191345913 0x1011c85592a70 0x11b8c533860))) (N 191370242 (N 191347537 (nl 191347536 0x15388d93860 0xf15388d93860) (nl 191370240 0x1c704d33160 0x14b8c50f860)) (N 191370300 (nl 191370271 0x12b8c52b860 0x112c8558aa70) (N 191371083 (L 0x12b8c52b860) (nl 191371922 0x16388d8b860 0x1c704d2b260))))) (N 192028776 (N 192027993 (N 191396311 (nl 191371924 0xf16388d8b860 0x1c704d2b260) (nl 191420700 0x1c70551b260 0x2c70549b260)) (N 192028743 (nl 192028022 0x111c85392a70 0x11b8c933860) (N 192028747 (L 0x14b8c51b860) (nl 192028748 0x11b8c533860 0x1432947a2a70)))) (N 192030428 (N 192028805 (nl 192028804 0x111c85592a70 0x1011c85592a70) (nl 192029588 0x11b8c533860 0x15388d93860)) (N 192053045 (nl 192030429 0xf15388d93860 0x1c704d330e0) (N 192053049 (L 0x14b8c517860) (nl 192053050 0x11b8c533860 0x142aa47a2a70)))))) (N 192078333 (N 192077410 (N 192054730 (N 192053107 (nl 192053106 0x111c85592a70 0x1011c85592a70) (nl 192053890 0x11b8c533860 0x15388d93860)) (N 192077405 (nl 192054731 0xf15388d93860 0x1c704d330e0) (nl 192077409 0x14b8c50f860 0x11b8c32b860))) (N 192077492 (N 192077436 (nl 192077434 0x1432c47a28f0 0x14b8c50f860) (nl 192077465 0x12b8c52b860 0x112c8558aa70)) (N 192077494 (nl 192077493 0x1c26c32b860 0x1012c8558aa70) (N 192078250 (L 0x12b8c52b860) (nl 192078277 0x14b88d8b860 0x16388d8b860))))) (N 192127894 (N 192079117 (N 192079091 (nl 192079090 0x1c2c8d8b860 0xf14b88d8b860) (nl 192079116 0x1c704d2b260 0x1c704d2b260)) (N 192079145 (nl 192079118 0xf16388d8b860 0x1c704d2b260) (N 192079174 (L 0x1c4c4d8b860) (nl 192103505 0x2c2c4d8b860 0x1c70551b260)))) (N 192735216 (N 192735187 (nl 192735183 0x2c70549b260 0x14b8c91b860) (nl 192735188 0x11b8c933860 0x442a359a2970)) (N 192735245 (nl 192735244 0x111c85992970 0x1011c85992970) (N 192736024 (L 0x11b8c933860) (nl 192736026 0x14b8c51b860 0x12b8c533860))))))) (N 192786369 (N 192760357 (N 192759490 (N 192737707 (N 192736867 (nl 192736084 0x112c85592970 0x12b8c533860) (nl 192737706 0x14b88d93860 0x1c704d33160)) (N 192759485 (nl 192737708 0xf14b88d93860 0x1c704d33160) (nl 192759489 0x14b8c917860 0x11b8c933860))) (N 192760297 (N 192759546 (nl 192759518 0x5c1ac71c2361 0x111c85992970) (nl 192759547 0x1011c85992970 0x11b8c933860)) (N 192760302 (nl 192760301 0x14b8c517860 0x11b8c533860) (N 192760326 (L 0x142ac47a2970) (nl 192760328 0x14b8c517860 0x12b8c533860))))) (N 192762008 (N 192761142 (N 192760385 (nl 192760384 0x112c85592970 0x1c26c533860) (nl 192760386 0x1012c85592970 0x12b8c533860)) (N 192761225 (nl 192761169 0x15388d93860 0x14b88d93860) (N 192761982 (L 0x1c2a8d93860) (nl 192761983 0xf15388d93860 0x1c704d33160)))) (N 192762066 (N 192762010 (nl 192762009 0x1c704d33160 0xf14b88d93860) (nl 192762037 0x1c704d33160 0x1c4a4d93860)) (N 192784688 (nl 192784686 0x2c2a4d93860 0x14b8c50f860) (N 192785529 (L 0x12b8c52b860) (nl 192786368 0x16388d8b860 0x1c704b2b160)))))) (N 194150588 (N 193467609 (N 193442468 (N 192810757 (nl 192786370 0xf16388d8b860 0x1c704b2b160) (nl 192835146 0x1c70591b160 0x2c70589b160)) (N 193444987 (nl 193443307 0x1538c392360 0x14b8c592360) (N 193466770 (L 0x1c705592360) (nl 193467582 0x1538c392360 0x14b8c592360)))) (N 193493649 (N 193469289 (nl 193467665 0x14b8c592360 0x1c2ac392360) (nl 193491969 0x1c705592360 0x1638c38a360)) (N 194149749 (nl 194149748 0x1c70598a360 0xf1538c392360) (N 194150586 (L 0x11f0d131a60) (nl 194150587 0x1c70c531360 0xf14b8c592360))))) (N 194174890 (N 194174051 (N 194152268 (nl 194151427 0x12f0d131960 0x1c709591360) (nl 194174050 0x2c705591360 0xf1538c392360)) (N 194174863 (nl 194174862 0x11f0d131a60 0xf14b8c592360) (N 194174888 (L 0x11f0d131a60) (nl 194174889 0x1c70c531360 0xf14b8c592360)))) (N 194176570 (N 194174946 (nl 194174917 0x12f0d131960 0x1c4ac391360) (nl 194175729 0x2c2ac391360 0x1c709591360)) (N 194199249 (nl 194199248 0x2c705591360 0x1c70c329360) (N 194199250 (L 0xf1638c38a360) (nl 194200089 0x12f0d129a60 0x1c709989360)))))))) (N 195617295 (N 195083255 (N 194912594 (N 194889916 (N 194888234 (N 194885620 (nl 194863754 0x2c705989360 0x14b8e11b260) (nl 194888147 0x14b8e117260 0x11b8e133260)) (N 194888264 (nl 194888263 0x111c27192670 0x11b8e133260) (nl 194889104 0x142a37192570 0x11aab193260))) (N 194912534 (N 194909168 (nl 194889945 0x11ca7193260 0x311a94d92c60) (nl 194912532 0x14b8e10f260 0x14b8e10f260)) (N 194912537 (nl 194912536 0x12b8e12b260 0x11b8e12b260) (N 194912565 (L 0x2c1a971c2364) (nl 194912593 0x111c4718a670 0x1011c4718a670))))) (N 194961314 (N 194914276 (N 194913435 (nl 194912595 0x11b8e12b260 0x141a5718a670) (nl 194914275 0x11acb18b260 0x21ac718b260)) (N 194936983 (nl 194936925 0x191a571c2660 0x1538e11b260) (N 194961310 (L 0x1538e11b260) (nl 194961313 0x18f0d09a660 0xf1538e11b260)))) (N 194961372 (N 194961343 (nl 194961315 0x1970d09a660 0x141b8e096564) (nl 194961371 0x1558e09b260 0x2538e09b260)) (N 195010088 (nl 194985703 0x11a9b09b260 0x11a9e163260) (N 195010090 (L 0x194b8e10f260) (nl 195058866 0x12a9e163260 0x18f0d09a660)))))) (N 195133805 (N 195084216 (N 195083316 (N 195083260 (nl 195083259 0x94b1d182370 0x11a9e163260) (nl 195083288 0x2c1a971c2364 0x111c47186670)) (N 195083346 (nl 195083317 0x1011c47186670 0x11ace163260) (N 195083375 (L 0x111c27186670) (nl 195083376 0x11aae163260 0x143237186670)))) (N 195085057 (N 195085028 (nl 195084217 0x11aaa9c3460 0x14c2393c3226) (nl 195085029 0x11ca69c3460 0x14c4353c3226)) (N 195108605 (nl 195085058 0x611a971c2360 0x142a369a2570) (N 195109417 (L 0x314b8871b860) (nl 195109446 0x314d8471b860 0x314b8471b860))))) (N 195594703 (N 195592992 (N 195592814 (nl 195133806 0x324d8469b860 0x314d8469b860) (nl 195592905 0x14b8e117260 0x11b8e133260)) (N 195593022 (nl 195593021 0x111c27192670 0x11b8e133260) (N 195593862 (L 0x1432371924f0) (nl 195594674 0x11aab193260 0x11ca7193260)))) (N 195616569 (N 195616453 (nl 195616362 0x191a94dc2c60 0x14b8e10f260) (nl 195616540 0x11b8e12b260 0x111c1718a670)) (N 195617290 (nl 195616570 0x11b8e12b260 0x142a3718a670) (N 195617292 (L 0x14b8e10f260) (nl 195617294 0x12b8e12b260 0x11b8e12b260))))))) (N 195696465 (N 195643365 (N 195618975 (N 195617353 (N 195617351 (nl 195617323 0x2c32947c2c64 0x111c4718a670) (nl 195617352 0x1011c4718a670 0x11b8e12b260)) (N 195618193 (nl 195618135 0x141a5718a670 0x11b8998b260) (nl 195618972 0x11acb18b260 0x1c704d2b260))) (N 195619033 (N 195618977 (nl 195618976 0xf11b8998b260 0x11f0712b260) (nl 195619005 0x141b84d86670 0x11cc718b260)) (N 195640958 (nl 195619034 0x21ac718b260 0x11a565a2660) (N 195641683 (L 0x1538e11b260) (nl 195641741 0x1538e11b260 0x1538e11b260))))) (N 195666130 (N 195666071 (N 195665347 (nl 195665318 0x1570711b260 0x1558e09b260) (nl 195666068 0x11a9b09b260 0x18f0d09a660)) (N 195666073 (nl 195666072 0xf1538e11b260 0x1970d09a660) (N 195666101 (L 0x141b8e09a4e4) (nl 195666129 0x1558e09b260 0x2538e09b260)))) (N 195690461 (N 195667753 (nl 195666913 0x11a9b09b260 0x1570b09b260) (nl 195667754 0x2570709b260 0x11f0709a660)) (N 195693100 (nl 195693071 0x11a9e163260 0x111c27192670) (N 195695623 (L 0x11aae163260) (nl 195695624 0x11a9a5c3460 0x14c2987c3226)))))) (N 195719172 (N 195717431 (N 195717369 (N 195714848 (nl 195714846 0x142a365a2670 0x194b8c50f860) (nl 195716528 0x12a9e163260 0x14f04d63260)) (N 195717374 (nl 195717373 0x311a9c563260 0x11a9e163260) (N 195717402 (L 0x5c2a35592c70) (nl 195717430 0x111c4718a670 0x1011c4718a670)))) (N 195718330 (N 195717489 (nl 195717460 0x11ace163260 0x111c1718a670) (nl 195717490 0x11aae163260 0x142a3718a670)) (N 195719142 (nl 195718331 0x11aaa9c3460 0x14c2399c30a6) (N 195719143 (L 0x11ca69c3460) (nl 195719171 0x14c4359c30a6 0x311b84dc2660))))) (N 195766238 (N 195742719 (N 195741878 (nl 195741762 0x1432369a24f0 0x11b8e133260) (nl 195741879 0x11aae153460 0x1432371330f0)) (N 195743560 (nl 195743531 0x191a9b11b860 0x191c9711b860) (N 195766150 (L 0x191a9711b860) (nl 195766151 0xf11b8e133260 0x11f0d0d2660)))) (N 195767079 (N 195766267 (nl 195766239 0x11cae0d3460 0x10432371330f0) (nl 195766268 0x191a9b09b860 0x142a3e0e2662)) (N 195767919 (nl 195767108 0x191c9b09b860 0x191a9b09b860) (N 195767920 (L 0x1a1c9709b860) (nl 195790540 0x191c9709b860 0x11a9e163260))))))))) (N 196524849 (N 196400382 (N 196326313 (N 196323730 (N 195794021 (N 195792309 (N 195790657 (nl 195790656 0x111c27186670 0x11aae163260) (nl 195791497 0x143237186670 0x11aaa9c3460)) (N 195793179 (nl 195792338 0x11ca69c3460 0x311b84b8a660) (nl 195793180 0x11a9a5c3460 0x14c2987c3226))) (N 195841957 (N 195818410 (nl 195817568 0x142a365a2670 0x491a69963860) (nl 195841928 0x142a35563270 0x491c698e3860)) (N 195866346 (nl 195841958 0x491a698e3860 0x142a394e3270) (N 195867188 (L 0x91a9b10b270) (nl 196323614 0x142a35563270 0x14b8e10f160))))) (N 196324573 (N 196323763 (N 196323734 (nl 196323732 0x14b8e10f160 0x12b8e12b160) (nl 196323735 0x11b8e127160 0x442a3598ac70)) (N 196323792 (nl 196323791 0x111c47186570 0x1011c47186570) (N 196323793 (L 0x11b8e127160) (nl 196324571 0x2c1a559c2c62 0x14b8e10f160)))) (N 196325472 (N 196324631 (nl 196324602 0x12b8e12b160 0x112c4718a570) (nl 196325414 0x12b8e12b160 0x12b8998b160)) (N 196326254 (nl 196326253 0x12acb18b160 0x1c704d27160) (N 196326255 (L 0xf12b8998b160) (nl 196326284 0x12f0712b160 0x12cc718b160)))))) (N 196373409 (N 196372512 (N 196349020 (N 196348181 (nl 196348123 0x192ac47c2c60 0x14b8e11b160) (nl 196348962 0x14b8e11b160 0x1638e11b160)) (N 196350644 (nl 196350642 0x1638e11b160 0x1c70591b160) (N 196372508 (L 0x1670711b160) (nl 196372511 0x18f0d09a560 0xf14b8e11b160)))) (N 196372570 (N 196372541 (nl 196372513 0x18f0d09a560 0x141b8e096564) (nl 196372569 0x14d8e09b160 0x24b8e09b160)) (N 196373350 (nl 196373349 0x11acb097160 0x18f0d09a560) (N 196373351 (L 0xf1638e11b160) (nl 196373380 0x1a70d09a560 0x1658e09b160))))) (N 196399420 (N 196375032 (N 196374192 (nl 196374190 0x12acb08f160 0x1c70989b160) (nl 196375031 0x1670b09b160 0x2c70589b160)) (N 196396901 (nl 196375033 0x2670709b160 0x12f0708e560) (N 196397738 (L 0x11a9e163160) (nl 196397740 0x194b8c517860 0x12a9e163160)))) (N 196400294 (N 196400265 (nl 196400261 0x14f04d63160 0x491a9c563260) (nl 196400266 0x11a9e163160 0x442a35592c70)) (N 196400323 (nl 196400322 0x111c47192570 0x1011c47192570) (N 196400352 (L 0x11ace163160) (nl 196400381 0x111c17192570 0x11a9e163160))))))) (N 196473461 (N 196425553 (N 196424652 (N 196402035 (N 196401223 (nl 196401222 0x142a37192570 0x11aaa9c3460) (nl 196402034 0x14c2399c30a6 0x11ca69c3460)) (N 196402064 (nl 196402063 0x14c4359c30a6 0x311a94d92c60) (nl 196424650 0x142a369a2570 0x311a9c563860))) (N 196424683 (N 196424655 (nl 196424654 0x12a9e163160 0x11a9e163160) (nl 196424681 0xa4a2353a2370 0x112c4718a570)) (N 196424711 (nl 196424710 0x111c4718a4f0 0x12ace163160) (N 196424712 (L 0x1011c4718a4f0) (nl 196424713 0x11ace163160 0x5c2b84792570))))) (N 196449942 (N 196426395 (N 196426393 (nl 196425554 0x11aca9c3460 0x141b899c30a6) (nl 196426394 0x21ac69c3460 0x11a571c2560)) (N 196449043 (nl 196449041 0x141a569a2570 0x12b8e133160) (N 196449101 (L 0x11b8e133160) (nl 196449102 0x11ace153460 0x141a57133170)))) (N 196473429 (N 196450783 (nl 196450782 0x11a59963160 0x21a55963160) (nl 196473428 0x11a55963160 0x18f0d09a560)) (N 196473431 (nl 196473430 0xf12b8e133160 0x12f0d0d2560) (N 196473432 (L 0xf11b8e133160) (nl 196473433 0x11f0d0d2560 0x141b8e09a4e4)))))) (N 196497937 (N 196497817 (N 196473491 (N 196473489 (nl 196473462 0x11cce0d3460 0x1041a57133170) (nl 196473490 0x21ace0d3460 0x11a5b0b3160)) (N 196474330 (nl 196474302 0x141a5e0e2564 0x11c598e3160) (N 196474331 (L 0x21a598e3160) (nl 196475171 0x11a598e3160 0x21a558e3160)))) (N 196497850 (N 196497821 (nl 196497819 0x391a9c582c70 0x12a9e163160) (nl 196497822 0x11a9e163160 0xa4a2353a2370)) (N 196497879 (nl 196497878 0x111c47186570 0x1011c47186570) (N 196497880 (L 0x11ace163160) (nl 196497908 0x5c2b8478a670 0x291c253c2c64))))) (N 196499619 (N 196498779 (N 196498720 (nl 196497938 0x11a9e163160 0x2c32353c2c64) (nl 196498778 0x11aca9c3460 0x11aaa9c3460)) (N 196499561 (nl 196499560 0x14c2399c30a6 0x21ac69c3460) (N 196499590 (L 0x11a571c2560) (nl 196499591 0x11ca69c3460 0x14c4359c30a6)))) (N 196501302 (N 196500460 (nl 196499620 0x491a565a2660 0x142a369a2570) (nl 196500461 0x11a9a5c3460 0x14a2987c3426)) (N 196523979 (nl 196523167 0x2c2a355c2c64 0x314b8871b860) (N 196524008 (L 0x314d8471b860) (nl 196524009 0x314b8471b860 0x142a35963170)))))))) (N 197839273 (N 197205219 (N 197109344 (N 197079793 (N 196548369 (N 196548367 (nl 196525691 0x311a9b11b860 0x2c2a35563864) (nl 196548368 0x324d8469b860 0x314d8469b860)) (N 196549238 (nl 196549209 0x142c358e3170 0x311c9b09b860) (nl 196549239 0x311a9b09b860 0x2c2a394e3864))) (N 197107546 (N 197080632 (nl 197080630 0x1970d0b2360 0x1c70d08e360) (nl 197082312 0x1a70d0aa360 0x347068aa360)) (N 197107663 (nl 197107662 0x1538c3c2360 0x14b2d1c2360) (N 197108503 (L 0x141a97192370) (nl 197109315 0x11a9b1c2360 0x11c971c2360))))) (N 197180709 (N 197131994 (N 197131935 (nl 197131933 0x11a971c2360 0x1638c3c2360) (nl 197131993 0x1538c3c2360 0x1534d1c2360)) (N 197133674 (nl 197132834 0x141ac718a2f0 0x11acb1c2360) (N 197133675 (L 0x21ac71c2360) (nl 197156382 0x11ac71c2360 0x11ace162360)))) (N 197180770 (N 197180714 (nl 197180713 0x18f0d0b2360 0x1570d0d2360) (nl 197180742 0x141b8e0b22e2 0x11cce0e2360)) (N 197205102 (nl 197180771 0x21ace0e2360 0x11ace0e2360) (N 197205160 (L 0x1538c3c2360) (nl 197205218 0x1534d1c2360 0x14b2d1c2360)))))) (N 197814826 (N 197256519 (N 197206901 (N 197206871 (nl 197206059 0x2c2a371c2662 0x11a9b1c2360) (nl 197206900 0x11c971c2360 0x11a971c2360)) (N 197208583 (nl 197207741 0x141a969a2370 0x11a9b1c2360) (N 197231289 (L 0x2c2a355c2c64) (nl 197255649 0x354b8471a270 0x354d8469a270)))) (N 197787912 (N 197787074 (nl 197787073 0x4d1a594e2270 0x2970d0b1360) (nl 197787911 0x14f0b08d360 0x2c70d08d360)) (N 197788752 (nl 197787913 0x2a70d0a9360 0x1670b08d360) (N 197789593 (L 0x3470a8a9360) (nl 197812300 0x2c70588d360 0x14f0c561360))))) (N 197816596 (N 197814943 (N 197814914 (nl 197814827 0xf1538c3c2360 0x1570d151360) (nl 197814915 0x14d2d1c1360 0x1041a97192370)) (N 197815755 (nl 197814944 0x11a9b1c1360 0x141a9e1a1354) (N 197815784 (L 0x11c9b1c1360) (nl 197816595 0x11a9b1c1360 0x21c971c1360)))) (N 197839215 (N 197839213 (nl 197839212 0x11c971c1360 0x14f0c361360) (nl 197839214 0xf1638c3c2360 0x1670d149360)) (N 197839217 (nl 197839216 0xf1538c3c2360 0x14f0d149360) (N 197839245 (L 0x141a9e1a1354) (nl 197839246 0x1554d1c1360 0x1041ac718a2f0))))))) (N 197914152 (N 197888022 (N 197863605 (N 197840114 (N 197839275 (nl 197839274 0x2534d1c1360 0x11acb1c1360) (nl 197840086 0x141ace1a12d2 0x11ccb1c1360)) (N 197840955 (nl 197840115 0x21acb1c1360 0x11acb1c1360) (nl 197863601 0x21ac71c1360 0x18f0d131360))) (N 197863663 (N 197863634 (nl 197863606 0x1570d151360 0x141b8e1312e2) (nl 197863662 0x11cce161360 0x21ace161360)) (N 197887993 (nl 197887990 0x11ace161360 0x28f0d0b1360) (N 197887994 (L 0x2570d0d1360) (nl 197887995 0x11f0b0b1360 0x141d8e0b12e2))))) (N 197912441 (N 197912382 (N 197888051 (nl 197888023 0x21cce0e1360 0x11cce0e1360) (nl 197912379 0x21ace0e1360 0x14f0c361360)) (N 197912384 (nl 197912383 0xf1538c3c2360 0x1570d145360) (N 197912412 (L 0x141a9e1a1354) (nl 197912440 0x1554d1c1360 0x2534d1c1360)))) (N 197912500 (N 197912471 (nl 197912470 0x11acb1c1360 0x14d2d1c1360) (nl 197912499 0x11c2a371c2662 0x11a9b1c1360)) (N 197913340 (nl 197913311 0x141a9e1a1354 0x11c9b1c1360) (N 197913341 (L 0x11a9b1c1360) (nl 197914151 0x141a9a9a1370 0x21c971c1360)))))) (N 212540650 (N 197963771 (N 197915023 (N 197914993 (nl 197914153 0x11c971c1360 0x141c969a1370) (nl 197915022 0x11c9b1c1360 0x11a9b1c1360)) (N 197938541 (nl 197937729 0x2c2a395c1c64 0x354b88719270) (N 197939411 (L 0x354d84719270) (nl 197962929 0x4d1a59561270 0x364d84699270)))) (N 212539809 (N 212538330 (nl 212538301 0x4d1c594e1270 0x111c85592a70) (nl 212539805 0x11b8c933860 0x14b8c51b860)) (N 212539838 (nl 212539810 0x11b8c533860 0x142aa47a2a70) (N 212539866 (L 0x111c85592a70) (nl 212539867 0x1011c85592a70 0x11b8c533860))))) (N 212589423 (N 212588551 (N 212541491 (nl 212541490 0x15388d93860 0xf15388d93860) (nl 212564191 0x1c704d330e0 0x1538c517860)) (N 212588582 (nl 212588580 0x1538c30f860 0x1538c30f860) (N 212588611 (L 0x1338c32b860) (nl 212588640 0x11348538aa70 0x1338c32b860)))) (N 212614651 (N 212590263 (nl 212590262 0x16388d8b860 0x1c704d2b260) (nl 212590264 0xf16388d8b860 0x1c704d2b260)) (N 213245491 (nl 212639040 0x1c70551b260 0x2c70549b260) (N 213245495 (L 0x14b8c91b860) (nl 213245496 0x11b8c933860 0x741a94d92c70)))))))))) (N 216837373 (N 215518716 (N 214686034 (N 213273154 (N 213247146 (N 213246307 (N 213246249 (N 213245553 (nl 213245552 0x111c85992970 0x1011c85992970) (nl 213246245 0x11b8c933860 0x14b8c91b860)) (N 213246278 (nl 213246250 0x11b8c933860 0x2c2a359a2970) (nl 213246306 0x111c85992970 0x1011c85992970))) (N 213247086 (N 213247061 (nl 213247057 0x11b8c933860 0x14b8c51b860) (nl 213247062 0x11b8c533860 0x142ac47a2970)) (N 213247117 (nl 213247088 0x14b8c51b860 0x12b8c533860) (N 213247144 (L 0x112c85592970) (nl 213247145 0x1c26c533860 0x1012c85592970))))) (N 213248797 (N 213248742 (N 213247929 (nl 213247902 0x12b8c533860 0x15388d93860) (nl 213247985 0x14b88d93860 0x1c2a8d93860)) (N 213248768 (nl 213248743 0xf15388d93860 0x1c704d33160) (N 213248769 (L 0x1c704d33160) (nl 213248770 0xf14b88d93860 0x1c704d33160)))) (N 213271472 (N 213270631 (nl 213248826 0x1c4a4d93860 0x2c2a4d93860) (nl 213271443 0x1538c917860 0x1538c517860)) (N 213271503 (nl 213271474 0x1538c517860 0x1338c533860) (N 213271532 (L 0x113485392970) (nl 213272315 0x1338c533860 0x15388d93860)))))) (N 213956049 (N 213297515 (N 213295832 (N 213273156 (nl 213273155 0x1c704d33160 0xf15388d93860) (nl 213295831 0x1c704d33160 0x1638c50f860)) (N 213296675 (nl 213295834 0x1538c30f860 0x1338c32b860) (nl 213297514 0x16388d8b860 0x1c704b2b160))) (N 213952776 (N 213321903 (nl 213297516 0xf16388d8b860 0x1c704b2b160) (nl 213346292 0x1c70591b160 0x2c70589b160)) (N 213954342 (nl 213953530 0x14b8c592360 0x1538c392360) (N 213954369 (L 0x14b8c592360) (nl 213954425 0x14b8c592360 0x1c2ac392360))))) (N 214661622 (N 214004795 (N 213980435 (nl 213978755 0x1c705592360 0x1538c392360) (nl 214003115 0x1c705592360 0x1638c38a360)) (N 214660057 (nl 214660056 0x1c70598a360 0xf14b8c592360) (N 214660810 (L 0x11f0d131a60) (nl 214660811 0xf1538c392360 0x11f0d131a60)))) (N 214661650 (N 214661648 (nl 214661623 0xf14b8c592360 0x11f0d131a60) (nl 214661649 0x1c70c531360 0xf14b8c592360)) (N 214661706 (nl 214661677 0x12f0d131960 0x1c4ac391360) (N 214662489 (L 0x2c2ac391360) (nl 214663330 0x1c709591360 0x2c705591360))))))) (N 215421191 (N 215376705 (N 214711235 (N 214687716 (N 214686036 (nl 214686035 0x1c70c531360 0xf1538c392360) (nl 214686875 0x1370d131960 0x1c709591360)) (N 214710395 (nl 214710394 0x2c705591360 0x1c70c329360) (nl 214710396 0xf1638c38a360 0x1370d129a60))) (N 215374994 (N 215372380 (nl 214712076 0x1c709989360 0x2c705989360) (nl 215374907 0x14b8e11b260 0x11b8e133260)) (N 215375024 (nl 215375023 0x111c27192670 0x11b8e133260) (N 215375864 (L 0x142a37192570) (nl 215376676 0x11aab193260 0x11ca7193260))))) (N 215420230 (N 215396889 (N 215396773 (nl 215396682 0x311a94dc2c60 0x14b8e117260) (nl 215396860 0x11b8e133260 0x111c27192670)) (N 215397730 (nl 215396890 0x11b8e133260 0x142a37192570) (N 215398542 (L 0x11aab193260) (nl 215398571 0x11ca7193260 0x191b84dc2660)))) (N 215420438 (N 215420408 (nl 215420321 0x14b8e10f260 0x11b8e12b260) (nl 215420437 0x111c1718a670 0x11b8e12b260)) (N 215421160 (nl 215421158 0x142a3718a670 0x14b8e10f260) (N 215421162 (L 0x12b8e12b260) (nl 215421163 0x11b8e12b260 0x2c33847c2661)))))) (N 215469215 (N 215422845 (N 215422003 (N 215421220 (nl 215421219 0x111c4718a670 0x1011c4718a670) (nl 215421221 0x11b8e12b260 0x141a5718a670)) (N 215422840 (nl 215422061 0x11b8998b260 0x11acb18b260) (N 215422843 (L 0x1c704d2b260) (nl 215422844 0xf11b8998b260 0x11f0712b260)))) (N 215444826 (N 215422901 (nl 215422873 0x141b84d86670 0x11cc718b260) (nl 215422902 0x21ac718b260 0x11a565a2660)) (N 215445609 (nl 215445551 0x1538e11b260 0x1538e11b260) (N 215447233 (L 0x1538e11b260) (nl 215469186 0x1570711b260 0x1558e09b260))))) (N 215471621 (N 215469941 (N 215469939 (nl 215469936 0x11a9b09b260 0x18f0d09a660) (nl 215469940 0xf1538e11b260 0x1970d09a660)) (N 215469997 (nl 215469969 0x141b8e096564 0x1558e09b260) (N 215469998 (L 0x2538e09b260) (nl 215470781 0x11a9b09b260 0x1570b09b260)))) (N 215496968 (N 215494329 (nl 215471622 0x2570709b260 0x11f0709a660) (nl 215496939 0x11a9e163260 0x111c27192670)) (N 215499492 (nl 215499491 0x11aae163260 0x11a9a5c3460) (N 215500333 (L 0x14c2a87c3225) (nl 215518714 0x142a365a2670 0x194b8c50f260)))))))) (N 216177135 (N 215594524 (N 215545630 (N 215521328 (N 215521242 (N 215521237 (nl 215520396 0x12a9e163260 0x14f04d63260) (nl 215521241 0x194b8e10f260 0x11a9e163260)) (N 215521298 (nl 215521270 0x442a355c2c64 0x111c4718a670) (nl 215521299 0x1011c4718a670 0x11ace163260))) (N 215522199 (N 215521358 (nl 215521357 0x111c1718a670 0x11aae163260) (nl 215522198 0x142a3718a670 0x11aaa9c3460)) (N 215523011 (nl 215523010 0x14c2399c3125 0x11ca69c3460) (N 215523039 (L 0x14c4359c3125) (nl 215523040 0x311a94dc2c60 0x142a369a2570))))) (N 215570107 (N 215547399 (N 215545747 (nl 215545746 0x11b8e133260 0x11aae153460) (nl 215546587 0x142a37133170 0x191a9a91b460)) (N 215570018 (nl 215547428 0x191c9691b460 0x191a9691b460) (N 215570019 (L 0xf11b8e133260) (nl 215570106 0x11f0d0d2660 0x11cae0d3460)))) (N 215570976 (N 215570136 (nl 215570135 0x1042a37133170 0x191a9b09b260) (nl 215570947 0x14323e0e2661 0x191c9a89b460)) (N 215571788 (nl 215571787 0x191a9a89b460 0x1a1c9689b460) (N 215594408 (L 0x191c9689b460) (nl 215594495 0x11a9e163260 0x111c27186670)))))) (N 216127515 (N 215622278 (N 215596206 (N 215595365 (nl 215594525 0x11aae163260 0x143237186670) (nl 215596177 0x11aaa9c3460 0x11ca69c3460)) (N 215597048 (nl 215597047 0x611a971c2360 0x11a9a5c3460) (N 215597889 (L 0x14c2a87c3225) (nl 215621436 0x142a365a2670 0x311a9b11b860)))) (N 215670214 (N 215645825 (nl 215645796 0x142a35563270 0x311c9b09b860) (nl 215645826 0x311a9b09b860 0x142a394e3270)) (N 216103960 (nl 215671056 0x91a9b10b270 0x142a35563270) (N 216103967 (L 0x1538e117260) (nl 216127508 0x11b8e133260 0x1538e10f260))))) (N 216128415 (N 216128357 (N 216128354 (nl 216128352 0x11b8e12b260 0x14b8e10f260) (nl 216128356 0x12b8e12b260 0x11b8e12b260)) (N 216128410 (nl 216128385 0x441a971c2364 0x111c4718a670) (N 216128413 (L 0x1c26e12b260) (nl 216128414 0x1011c4718a670 0x11b8e12b260)))) (N 216152745 (N 216130095 (nl 216129255 0x141a67186670 0x11acb18b260) (nl 216130096 0x21ac718b260 0x194a34dc2c60)) (N 216177130 (nl 216152803 0x1538e11b260 0x1538e11b260) (N 216177133 (L 0x18f0d09a660) (nl 216177134 0xf1538e11b260 0x1970d09a660))))))) (N 216230320 (N 216226086 (N 216225908 (N 216201523 (N 216177191 (nl 216177163 0x141b8e09a4e4 0x1558e09b260) (nl 216177192 0x2538e09b260 0x11aab097260)) (N 216201726 (nl 216201697 0x11aae163260 0x111c27192670) (nl 216206772 0x11aae163260 0x11a9a5c3460))) (N 216225999 (N 216225966 (nl 216225910 0x19c23c32b860 0x12aae163260) (nl 216225995 0x14a6e163260 0x194b8c50f860)) (N 216226028 (nl 216226000 0x11a9e163260 0x442a371c2662) (N 216226056 (L 0x111c4718a670) (nl 216226057 0x1011c4718a670 0x11ace163260))))) (N 216227769 (N 216226956 (N 216226116 (nl 216226115 0x111c1718a670 0x11aae163260) (nl 216226840 0x142a3718a670 0x11b899c3260)) (N 216227680 (nl 216226957 0x11aaa9c3460 0x14c2395c3225) (N 216227681 (L 0xf11b899c3260) (nl 216227768 0x11f05963260 0x11ca69c3460)))) (N 216228609 (N 216227798 (nl 216227797 0x14c4355c3225 0x491a65392c60) (nl 216228522 0x1432369a24f0 0x11a9e163260)) (N 216228639 (nl 216228638 0x111c1718a670 0x11aae163260) (N 216229479 (L 0x142a3718a670) (nl 216230291 0x11aaa9c3460 0x11ca69c3460)))))) (N 216834767 (N 216256392 (N 216251345 (N 216231162 (nl 216231161 0x311b84dc2660 0x11a9a5c3460) (nl 216232003 0x14c2a87c3225 0x142a365a2670)) (N 216252186 (nl 216252157 0x194b8871b860 0x194d8471b860) (N 216253027 (L 0x194b8471b860) (nl 216255550 0x11aae153460 0x191a9b11b860)))) (N 216277416 (N 216276546 (nl 216276545 0x142a35563270 0x1a4d8469b860) (nl 216277387 0x194d8469b860 0x11cae0d3460)) (N 216279939 (nl 216279910 0x191a9b09b860 0x191c9b09b860) (N 216279940 (L 0x191a9b09b860) (nl 216834760 0x142a394e3270 0x1538e10f0e0))))) (N 216834855 (N 216834797 (N 216834794 (nl 216834792 0x11b8e127160 0x14b8e10f160) (nl 216834796 0x12b8e12b160 0x11b8e127160)) (N 216834850 (nl 216834825 0x2c2a3598ac70 0x111c47186570) (N 216834853 (L 0x1c26e127160) (nl 216834854 0x1011c47186570 0x11b8e127160)))) (N 216835691 (N 216835635 (nl 216835633 0x2c1a559a2970 0x14b8e10f160) (nl 216835664 0x12b8e12b160 0x112c4718a570)) (N 216835693 (nl 216835692 0x1c26e127160 0x1012c4718a570) (N 216836532 (L 0x12b8e12b160) (nl 216836534 0x1c269987160 0x12acb18b160))))))))) (N 216984698 (N 216934121 (N 216908920 (N 216884412 (N 216861762 (N 216859243 (N 216837375 (nl 216837374 0x2c265987160 0x22ac718b160) (nl 216859185 0x196234dc2c60 0x14b8e11b160)) (N 216860080 (nl 216860024 0x14b8e11b160 0x1638e11b160) (nl 216860082 0x1c2ce11b160 0x1638e11b160))) (N 216883575 (N 216883573 (nl 216883570 0x382c711b160 0x18f0d09a560) (nl 216883574 0xf14b8e11b160 0x18f0d09a560)) (N 216883631 (nl 216883603 0x141b8e096564 0x14d8e09b160) (N 216883632 (L 0x24b8e09b160) (nl 216884411 0x11acb097160 0x18f0d09a560))))) (N 216907963 (N 216884469 (N 216884440 (nl 216884413 0xf1638e11b160 0x1a70d09a560) (nl 216884442 0x1c4ce09b160 0x1658e09b160)) (N 216884471 (nl 216884470 0x2c2ce09b160 0x2638e09b160) (N 216885310 (L 0x12acb08f160) (nl 216886151 0x382cb09b160 0x2c26588f0e0)))) (N 216908802 (N 216908166 (nl 216908137 0x11aae1630e0 0x111c17192570) (nl 216908800 0x11a9e163160 0x19c23c533860)) (N 216908887 (nl 216908858 0x12aae163160 0x14a6e163160) (N 216908891 (L 0x194b8c517860) (nl 216908892 0x11a9e163160 0x2c3294792c70)))))) (N 216911531 (N 216910572 (N 216909007 (N 216908949 (nl 216908948 0x111c47192570 0x1011c47192570) (nl 216908978 0x11ace163160 0x111c17192570)) (N 216909732 (nl 216909008 0x11a9e163160 0x142a37192570) (N 216909848 (L 0x11b899c3160) (nl 216909849 0x11aaa9c3460 0x14c2399c3125)))) (N 216910689 (N 216910660 (nl 216910573 0xf11b899c3160 0x11f05963160) (nl 216910661 0x11ca69c3460 0x14c4359c3125)) (N 216911414 (nl 216910690 0x191a94d92c60 0x142a369a2570) (N 216911501 (L 0x11a9e163160) (nl 216911530 0x111c17192570 0x11a9e163160))))) (N 216933280 (N 216914053 (N 216913183 (nl 216912371 0x142a37192570 0x11aaa9c3460) (nl 216913212 0x11ca69c3460 0x311a94d92c60)) (N 216914895 (nl 216914054 0x11a9a5c3460 0x14a2a87c3425) (N 216933276 (L 0x2c2a35592c70) (nl 216933278 0x194b8c50f860 0x12a9e163160)))) (N 216933336 (N 216933307 (nl 216933281 0x11a9e163160 0x4432353c2c64) (nl 216933309 0x112c4718a570 0x111c4718a4f0)) (N 216933338 (nl 216933337 0x12ace163160 0x1011c4718a4f0) (N 216933339 (L 0x11ace163160) (nl 216934119 0x441a653c2c64 0x12b899c3160))))))) (N 216938443 (N 216935804 (N 216934963 (N 216934959 (N 216934180 (nl 216934179 0x11b899c3160 0x11aca9c3460) (nl 216934958 0x141b899c3125 0x14f04d63160)) (N 216934961 (nl 216934960 0xf12b899c3160 0x12f05963160) (nl 216934962 0xf11b899c3160 0x11f05963160))) (N 216935020 (N 216934992 (nl 216934991 0x442a359c2c62 0x11cc69c3460) (nl 216935019 0x141d859c3125 0x21ac69c3460)) (N 216935799 (nl 216935021 0x11a571c2560 0x141a569a2570) (N 216935801 (L 0x311a9c563860) (nl 216935803 0x12a9e163160 0x11a9e163160))))) (N 216936760 (N 216935862 (N 216935860 (nl 216935832 0x442a355c2c64 0x111c4718a4f0) (nl 216935861 0x1011c4718a4f0 0x11ace163160)) (N 216935919 (nl 216935890 0x441a555c2c64 0x411c155c2c64) (N 216935920 (L 0x11a9e163160) (nl 216936702 0x442a355c2c64 0x11aca9c3460)))) (N 216937572 (N 216937542 (nl 216936761 0x11aaa9c3460 0x14c2399c3125) (nl 216937543 0x21ac69c3460 0x11a571c2560)) (N 216937601 (nl 216937573 0x11ca69c3460 0x14c4359c3125) (N 216937602 (L 0x311a94dc2c60) (nl 216938442 0x142a369a2570 0x11a9a5c3460)))))) (N 216963673 (N 216960192 (N 216959351 (N 216958568 (nl 216939284 0x14a2a87c3425 0x442a355c2c64) (nl 216959347 0x11a59963160 0x1c704d33160)) (N 216959380 (nl 216959352 0x11f05953460 0x141b84d330f0) (N 216959408 (L 0x11c55963160) (nl 216959409 0x21a55963160 0x11a55963160)))) (N 216961149 (N 216960308 (nl 216960250 0x11b8e133160 0x11ace153460) (nl 216960309 0x11aae153460 0x142a37133170)) (N 216961990 (nl 216961961 0x191a9b11b860 0x191c9711b860) (N 216961991 (L 0x191a9711b860) (nl 216962831 0x142a35963170 0x191a9b11b860))))) (N 216984580 (N 216983741 (N 216983739 (nl 216983736 0x442a35563864 0x2c704cb3160) (nl 216983740 0x21f058d3460 0x11f04ce24e0)) (N 216983769 (nl 216983768 0x141d84cb30f0 0x21c558e3160) (N 216983797 (L 0x11c558e3160) (nl 216984577 0x21a558e3160 0x18f0d09a560)))) (N 216984638 (N 216984582 (nl 216984581 0xf11b8e133160 0x11f0d0d2560) (nl 216984610 0x141b8e09a4e4 0x11cce0d3460)) (N 216984668 (nl 216984639 0x21ace0d3460 0x11a5b0b3160) (N 216984669 (L 0x11cae0d3460) (nl 216984697 0x1042a37133170 0x191a9b09b860)))))))) (N 218324410 (N 217643142 (N 217617129 (N 216987220 (N 216986349 (N 216985538 (nl 216985509 0x142a3e0e2564 0x191c9b09b860) (nl 216985539 0x191a9b09b860 0x142a398e3170)) (N 216986351 (nl 216986350 0x1a1c9709b860 0x191c9709b860) (nl 216987191 0x142c358e3170 0x191c9b09b860))) (N 217591694 (N 217590855 (nl 216987221 0x191a9b09b860 0x442a394e3864) (nl 217591692 0x1970d0b2360 0x1c70d08e360)) (N 217616172 (nl 217591750 0x1a70d0aa360 0x3434e0aa360) (N 217616288 (L 0x14b8c5c2360) (nl 217616289 0x14b2d1c2360 0x141a97192370))))) (N 217640620 (N 217621334 (N 217617970 (nl 217617941 0x11a9b1c2360 0x11c971c2360) (nl 217618811 0x11a971c2360 0x14b2d1c2360)) (N 217640559 (nl 217622176 0x11a9b1c2360 0x2c2a355a2a70) (N 217640561 (L 0x1638c5c2360) (nl 217640619 0x14b8c5c2360 0x1534d1c2360)))) (N 217642244 (N 217642239 (nl 217641460 0x141ac718a2f0 0x11acb1c2360) (nl 217642243 0x18f059a2360 0x157069a2360)) (N 217642300 (nl 217642272 0x141b159a2370 0x11cc71c2360) (N 217642301 (L 0x21ac71c2360) (nl 217643084 0x11ac71c2360 0x1538c3c2360)))))) (N 217692819 (N 217666632 (N 217644853 (N 217643201 (nl 217643200 0x1534d1c2360 0x14b2d1c2360) (nl 217644041 0x2c2a3718a670 0x11a9b1c2360)) (N 217644883 (nl 217644882 0x11c971c2360 0x11a971c2360) (N 217645723 (L 0x141a969a2370) (nl 217646565 0x11a9b1c2360 0x2c2a355a2a70)))) (N 217691021 (N 217669271 (nl 217667589 0x11f05962360 0x11a9e162360) (nl 217691020 0x1d1a9691a470 0x21f058e2360)) (N 217691949 (nl 217691862 0x11f058e2360 0x1570d0d2360) (N 217691978 (L 0x11c9e0e2360) (nl 217691979 0x11a9e0e2360 0x141a9e0e2364))))) (N 218299031 (N 218298136 (N 217694501 (nl 217693631 0x1d1a9a89a470 0x1d1c9689a470) (nl 218298135 0x4d1a594e2270 0x2970d0b1360)) (N 218298974 (nl 218298973 0x14f0b08d360 0x2c70d08d360) (N 218298975 (L 0x2a70d0a9360) (nl 218299002 0x1670b08d360 0x3454e0a9360)))) (N 218323540 (N 218323452 (nl 218323362 0x2c2ce08d360 0x14f0c561360) (nl 218323453 0xf14b8c5c2360 0x1570d151360)) (N 218323569 (nl 218323541 0x14d2d1c1360 0x1041a97192370) (N 218323570 (L 0x11a9b1c1360) (nl 218324381 0x141a9e1a1354 0x11c9b1c1360))))))) (N 218350366 (N 218347900 (N 218347838 (N 218326092 (N 218325222 (nl 218325221 0x11a9b1c1360 0x21c971c1360) (nl 218326063 0x11c971c1360 0x14d2d1c1360)) (N 218328615 (nl 218328586 0x11a9b1c1360 0x11c9b1c1360) (nl 218328616 0x11a9b1c1360 0x2c2a395a1a70))) (N 218347842 (N 218347840 (nl 218347839 0x14f0c561360 0xf1638c5c2360) (nl 218347841 0x1670d149360 0xf14b8c5c2360)) (N 218347871 (nl 218347843 0x14f0d149360 0x141a9e1a1354) (N 218347872 (L 0x1554d1c1360) (nl 218347899 0x1041ac718a2f0 0x2534d1c1360))))) (N 218349523 (N 218348684 (N 218348679 (nl 218347901 0x11acb1c1360 0x141ace1a1351) (nl 218348683 0x18f099a1360 0x1570a9a1360)) (N 218348740 (nl 218348712 0x141b199a1370 0x11ccb1c1360) (N 218348741 (L 0x21acb1c1360) (nl 218349520 0x11acb1c1360 0x28f059a1360)))) (N 218349553 (N 218349525 (nl 218349524 0x257069a1360 0x11f05961360) (nl 218349552 0x141d159a1370 0x21cc71c1360)) (N 218350361 (nl 218349581 0x11cc71c1360 0x21ac71c1360) (N 218350364 (L 0x14f0c361360) (nl 218350365 0xf1538c3c2360 0x14f0d149360)))))) (N 218373912 (N 218351322 (N 218350452 (N 218350422 (nl 218350394 0x141a9e1a1354 0x1554d1c1360) (nl 218350423 0x2534d1c1360 0x11acb1c1360)) (N 218350481 (nl 218350453 0x14d2d1c1360 0x11c2a3718a670) (N 218350482 (L 0x11a9b1c1360) (nl 218351293 0x141a9e1a1354 0x11c9b1c1360)))) (N 218352135 (N 218352133 (nl 218351323 0x11a9b1c1360 0x141a9a9a1370) (nl 218352134 0x21c971c1360 0x11c971c1360)) (N 218353004 (nl 218352975 0x141c969a1370 0x11c9b1c1360) (N 218353005 (L 0x11a9b1c1360) (nl 218373072 0x2c2a395a1a70 0x11f09961360))))) (N 218398301 (N 218374870 (N 218374754 (nl 218373913 0x21f05961360 0x11f05961360) (nl 218374841 0x1570d151360 0x11c9e161360)) (N 218375711 (nl 218374871 0x11a9e161360 0x141a9e161364) (N 218376523 (L 0x1d1a9a919470) (nl 218377393 0x1d1c96919470 0x4d1a59561270)))) (N 218399230 (N 218399143 (nl 218399142 0x21f058e1360 0x2570d0d1360) (nl 218399229 0x11f0b0b1360 0x21c9e0e1360)) (N 218400071 (nl 218399231 0x11c9e0e1360 0x141c9e0e1364) (N 218400911 (L 0x1d1c9a899470) (nl 218401753 0x1e1c96899470 0x4d1c594e1270))))))))))

set_option maxRecDepth 200000 in
private def wTree2 : WTree := N 238885961 (N 236765017 (N 236081197 (N 235908821 (N 235171930 (N 233782591 (N 233757454 (N 233757370 (N 233756700 (N 233756642 (L 0x14b8c91b860) (nl 233756671 0x12b8c533860 0x112c85592970)) (N 233757365 (L 0x12b8c533860) (nl 233757369 0x14b8c91b860 0x11b8c933860))) (N 233757425 (N 233757394 (L 0x141ac4ba2970) (nl 233757396 0x14b8c91b860 0x12b8c333860)) (N 233757452 (L 0x112c85392970) (nl 233757453 0x1c26c333860 0x1012c85392970)))) (N 233759890 (N 233759049 (N 233758206 (L 0x12b8c333860) (nl 233758208 0x14b8c51b860 0x12b8c533860)) (N 233759888 (L 0x14b88d93860) (nl 233759889 0x1c704d33160 0xf14b88d93860))) (N 233781782 (N 233781751 (L 0x1c704d33160) (nl 233781780 0x1538c917860 0x1538c917860)) (N 233781811 (L 0x1338c333860) (nl 233781840 0x113485392970 0x1338c333860))))) (N 234464650 (N 233784276 (N 233783435 (N 233782592 (L 0x1638c517860) (nl 233782594 0x1538c517860 0x1338c533860)) (N 233784274 (L 0x15388d93860) (nl 233784275 0x1c704d33160 0xf15388d93860))) (N 233833051 (N 233806980 (L 0x1c704d33160) (nl 233808662 0x1638c50f860 0x1c704b2b160)) (N 233857440 (L 0x1c70591b160) (nl 234463923 0x2c70589b160 0x14b8c592360)))) (N 234489875 (N 234465489 (N 234464677 (L 0x1538c392360) (nl 234464733 0x14b8c392360 0x1c2ac392360)) (N 234467169 (L 0x14b8c592360) (nl 234489063 0x1c705592360 0x1538c392360))) (N 235171202 (N 234491555 (L 0x1538c392360) (nl 234515943 0x1c705592360 0x1c70598a360)) (N 235171203 (L 0x1c70c531360) (nl 235171204 0xf14b8c592360 0x12f0d131960)))))) (N 235886052 (N 235196342 (N 235172014 (N 235171957 (N 235171931 (L 0xf1538c392360) (nl 235171956 0x11f0d131a60 0x1c70c331360)) (N 235171958 (L 0xf14b8c392360) (nl 235171985 0x12f0d131960 0x1c4ac391360))) (N 235172770 (N 235172768 (L 0x2c2ac391360) (nl 235172769 0x1c70c531360 0xf14b8c592360)) (N 235173609 (L 0x12f0d131960) (nl 235174450 0x1c709591360 0x2c705591360)))) (N 235197995 (N 235197154 (N 235196343 (L 0x1c70c331360) (nl 235196344 0xf1538c392360 0x1370d131960)) (N 235197155 (L 0x1c70c531360) (nl 235197156 0xf1538c392360 0x1370d131960))) (N 235222383 (N 235198836 (L 0x1c709591360) (nl 235221542 0x2c705591360 0x1c70c329360)) (N 235223224 (L 0x1c709989360) (nl 235882688 0x2c705989360 0x14b8e11b260))))) (N 235907081 (N 235886114 (N 235886057 (N 235886054 (L 0x14b8e11b260) (nl 235886056 0x12b8e12b260 0x11b8e133260)) (N 235886085 (L 0x141a97192370) (nl 235886113 0x111c17192670 0x1011c17192670))) (N 235887795 (N 235886115 (L 0x11b8e133260) (nl 235886955 0x141a57192570 0x11a9b193260)) (N 235887796 (L 0x21a97193260) (nl 235906990 0x314a34dc2c60 0x14b8e117260)))) (N 235907922 (N 235907198 (N 235907168 (L 0x11b8e133260) (nl 235907197 0x111c27192670 0x11b8e133260)) (N 235907918 (L 0x142a37192570) (nl 235907920 0x14b8e117260 0x12b8e127260))) (N 235907979 (N 235907923 (L 0x11b8e133260) (nl 235907951 0x141a97192370 0x111c17192670)) (N 235907981 (nl 235907980 0x1011c17192670 0x11b8e133260) (nl 235908763 0x141a57192570 0x11b89593260))))))) (N 235982768 (N 235933990 (N 235931471 (N 235909661 (N 235909604 (N 235909600 (L 0x11a9b193260) (nl 235909603 0x1c704d27260 0xf11b89593260)) (N 235909605 (L 0x11f07133260) (nl 235909633 0x2c1b84bc2662 0x11c97193260))) (N 235931466 (N 235909662 (L 0x21a97193260) (nl 235931350 0x11a565a2660 0x14b8e10f260)) (N 235931468 (L 0x14b8e10f260) (nl 235931470 0x12b8e12b260 0x11b8e12b260)))) (N 235932309 (N 235931528 (N 235931499 (L 0x2c1b84bc2662) (nl 235931527 0x111c4718a670 0x1011c4718a670)) (N 235931529 (L 0x11b8e12b260) (nl 235932307 0x141a5718a670 0x14b8e10f260))) (N 235933150 (N 235932338 (L 0x12b8e12b260) (nl 235932367 0x112c1718a670 0x12b8e12b260)) (N 235933208 (L 0x12b8958b260) (nl 235933989 0x12a9b18b260 0x1c704d2b260))))) (N 235980248 (N 235956698 (N 235934049 (N 235933991 (L 0xf12b8958b260) (nl 235934020 0x12f0712b260 0x12c9718b260)) (N 235955859 (L 0x192b847c2660) (nl 235955917 0x1538e11b260 0x1538e11b260))) (N 235958380 (N 235956756 (L 0x14b8e11b260) (nl 235958378 0x14b8e11b260 0x1c70551b260)) (N 235980244 (L 0x14f0711b260) (nl 235980247 0x18f0d09a660 0xf1538e11b260)))) (N 235981086 (N 235980305 (N 235980249 (L 0x1970d09a660) (nl 235980277 0x141b8e096662 0x1558e09b260)) (N 235980306 (L 0x2538e09b260) (nl 235981085 0x11a9b09b260 0x18f0d09a660))) (N 235981145 (N 235981087 (L 0xf14b8e11b260) (nl 235981116 0x18f0d09a660 0x14d8e09b260)) (N 235981928 (nl 235981926 0x311a6b0b3860 0x1c70949b260) (nl 235982767 0x14f0b09b260 0x2c70549b260)))))) (N 236032391 (N 236008088 (N 236007997 (N 236005474 (N 235982769 (L 0x24f0709b260) (nl 236004637 0x12f0708e660 0x11a9e163260)) (N 236005476 (L 0x194b8c517260) (nl 236007156 0x12a9e163260 0x14f04d63260))) (N 236008030 (N 236008001 (L 0x194b8e117260) (nl 236008002 0x11a9e163260 0x2c1a97192370)) (N 236008058 (L 0x111c17192670) (nl 236008059 0x1011c17192670 0x11ace163260)))) (N 236009771 (N 236008958 (N 236008117 (L 0x111c27192670) (nl 236008118 0x11aae163260 0x142a37192570)) (N 236008959 (L 0x11aaa9c3460) (nl 236009770 0x14c2a8bc3223 0x11ca69c3460))) (N 236032386 (N 236009799 (L 0x14c4a4bc3223) (nl 236009800 0x311a94d92c60 0x142a369a2570)) (N 236032388 (L 0x194b8e10f260) (nl 236032390 0x12a9e163260 0x11a9e163260))))) (N 236056777 (N 236032449 (N 236032446 (N 236032417 (L 0x8c2a355a2a70) (nl 236032419 0x112c1718a670 0x111c4718a670)) (N 236032447 (L 0x12a9e163260) (nl 236032448 0x1011c4718a670 0x11ace163260))) (N 236034129 (N 236033289 (L 0x141a5718a670) (nl 236033290 0x11aca9c3460 0x14c2c8bc3123)) (N 236034130 (L 0x21ac69c3460) (nl 236034131 0x11a571c2660 0x141a569a2570)))) (N 236058519 (N 236056838 (N 236056779 (L 0x12b8e12b260) (nl 236056837 0x11b8e133260 0x11ace153460)) (N 236057678 (L 0x141a57133170) (nl 236058518 0x191a9a91b460 0x1a1a9691b460))) (N 236081166 (N 236081164 (L 0x191a9691b460) (nl 236081165 0x18f0d09a660 0xf12b8e12b260)) (N 236081168 (nl 236081167 0x12f0d0ca660 0xf11b8e133260) (nl 236081169 0x11f0d0d2660 0x141b8e09a661)))))))) (N 236688337 (N 236615117 (N 236107297 (N 236105558 (N 236082066 (N 236081226 (N 236081198 (L 0x11cce0d3460) (nl 236081225 0x1041a57133170 0x21ace0d3460)) (N 236081227 (L 0x11a5b0ab260) (nl 236082038 0x141a5e0e2662 0x191c9a89b460))) (N 236105553 (N 236082067 (L 0x1a1a9a89b460) (nl 236082907 0x191a9a89b460 0x1a1a9689b460)) (N 236105555 (L 0x94b1d182370) (nl 236105557 0x12a9e163260 0x11a9e163260)))) (N 236105673 (N 236105615 (N 236105586 (L 0x8c2a355a2a70) (nl 236105614 0x111c47186670 0x1011c47186670)) (N 236105616 (L 0x11ace163260) (nl 236105644 0x741ac7186370 0x111c27186670))) (N 236106514 (N 236105674 (L 0x11aae163260) (nl 236106456 0x143237186670 0x11aca9c3460)) (N 236106515 (L 0x11aaa9c3460) (nl 236107296 0x14c2a8bc3223 0x21ac69c3460))))) (N 236132585 (N 236108197 (N 236107355 (N 236107326 (L 0x11a571c2660) (nl 236107327 0x11ca69c3460 0x14c4a4bc3223)) (N 236107356 (L 0x611a971c2360) (nl 236108196 0x142a369a2570 0x11a9a5c3460))) (N 236131715 (N 236109038 (L 0x1433893c3223) (nl 236130903 0x142a365a2670 0x314b8871b860)) (N 236131744 (L 0x314d8471b860) (nl 236131745 0x314b8471b860 0x142a35963170)))) (N 236156974 (N 236156104 (N 236133427 (L 0x311a9b11b860) (nl 236156103 0x142a35563270 0x324d8469b860)) (N 236156105 (L 0x314d8469b860) (nl 236156945 0x142c358e3170 0x311c9b09b860))) (N 236614275 (N 236156975 (L 0x311a9b09b860) (nl 236614268 0x142a394e3270 0x1538e117260)) (N 236615114 (nl 236615112 0x11b8e133260 0x14b8e117260) (nl 236615116 0x12b8e127260 0x11b8e133260)))))) (N 236639560 (N 236638662 (N 236616015 (N 236615173 (N 236615145 (L 0x141aa71922f0) (nl 236615170 0x111c27192670 0x1c26e127260)) (N 236615174 (L 0x1011c27192670) (nl 236615175 0x11b8e133260 0x141a671924f0))) (N 236638628 (N 236616855 (L 0x11aab193260) (nl 236616856 0x21aa7193260 0x194a34dc2c60)) (N 236638635 (L 0x1538e10f260) (nl 236638660 0x11b8e12b260 0x14b8e10f260)))) (N 236638722 (N 236638693 (N 236638664 (L 0x12b8e12b260) (nl 236638665 0x11b8e12b260 0x2c2a3598ac70)) (N 236638718 (L 0x111c4718a670) (nl 236638721 0x1c26e12b260 0x1011c4718a670))) (N 236639503 (N 236638723 (L 0x11b8e12b260) (nl 236639501 0x141a67186670 0x14b8e10f260)) (N 236639532 (L 0x12b8e12b260) (nl 236639559 0x112c2718a670 0x1c26e12b260))))) (N 236665630 (N 236641243 (N 236640402 (N 236639561 (L 0x1012c2718a670) (nl 236640400 0x12b8e12b260 0x1c269587260)) (N 236641241 (L 0x12aab18b260) (nl 236641242 0x2c265587260 0x22aa718b260))) (N 236663892 (N 236663053 (L 0x196234dc2c60) (nl 236663111 0x1538e11b260 0x1538e11b260)) (N 236663948 (L 0x14b8e11b260) (nl 236663950 0x1c2ae11b260 0x14b8e11b260)))) (N 236687499 (N 236687442 (N 236687438 (L 0x382a711b260) (nl 236687441 0x18f0d09a660 0xf1538e11b260)) (N 236687443 (L 0x1970d09a660) (nl 236687471 0x141b8e096662 0x1558e09b260))) (N 236688280 (N 236687500 (L 0x2538e09b260) (nl 236688279 0x11aab097260 0x18f0d09a660)) (N 236688308 (nl 236688281 0xf14b8e11b260 0x18f0d09a660) (nl 236688310 0x1c4ae09b260 0x14d8e09b260))))))) (N 236737987 (N 236714441 (N 236712759 (N 236712005 (N 236689178 (N 236688338 (L 0x2c2ae09b260) (nl 236688339 0x24b8e09b260 0x12aab08f260)) (N 236690019 (L 0x382ab09b260) (nl 236711831 0x1ac234cb3860 0x11aae163260))) (N 236712670 (N 236712034 (L 0x111c27192670) (nl 236712668 0x11aae163260 0x19c23c533860)) (N 236712726 (L 0x12aae163260) (nl 236712755 0x14a6e163260 0x194b8c517860)))) (N 236712875 (N 236712816 (N 236712760 (L 0x11a9e163260) (nl 236712788 0x2c3294792c70 0x111c17192670)) (N 236712817 (L 0x1011c17192670) (nl 236712846 0x11ace163260 0x111c27192670))) (N 236713716 (N 236712876 (L 0x11aae163260) (nl 236713600 0x1432371924f0 0x11b899c3260)) (N 236713717 (L 0x11aaa9c3460) (nl 236714440 0x14c298dc3223 0xf11b899c3260))))) (N 236717921 (N 236715369 (N 236714557 (N 236714528 (L 0x11f05963260) (nl 236714529 0x11ca69c3460 0x14c494dc3223)) (N 236714558 (L 0x191a94d92c60) (nl 236715282 0x1432369a24f0 0x11a9e163260))) (N 236716239 (N 236715398 (L 0x111c27192670) (nl 236715399 0x11aae163260 0x1432371924f0)) (N 236717051 (L 0x11aaa9c3460) (nl 236717080 0x11ca69c3460 0x311b84b92560)))) (N 236737149 (N 236737144 (N 236717922 (L 0x11a9a5c3460) (nl 236718763 0x1433893c3223 0x142a365a2670)) (N 236737146 (L 0x194b8c50f860) (nl 236737148 0x12a9e163260 0x11a9e163260))) (N 236737204 (N 236737175 (L 0x442a371c2662) (nl 236737177 0x112c1718a670 0x111c4718a670)) (N 236737206 (nl 236737205 0x12a9e163260 0x1011c4718a670) (nl 236737207 0x11ace163260 0x141a5718a670)))))) (N 236739787 (N 236738887 (N 236738828 (N 236738048 (N 236737989 (L 0x12b895c3260) (nl 236738047 0x11b899c3260 0x11aca9c3460)) (N 236738826 (L 0x14c2c8dc30a3) (nl 236738827 0x14f04d63260 0xf12b895c3260))) (N 236738831 (N 236738829 (L 0x12f05563260) (nl 236738830 0xf11b899c3260 0x11f05963260)) (N 236738859 (L 0x141b14da2670) (nl 236738860 0x11cc69c3460 0x14c4c4dc30a3)))) (N 236739672 (N 236739667 (N 236738888 (L 0x21ac69c3460) (nl 236738889 0x11a571c2660 0x2c1ac4b8ac70)) (N 236739669 (L 0x311a9c563260) (nl 236739671 0x12a9e163260 0x11a9e163260))) (N 236739729 (N 236739700 (L 0x14a70d1292a3) (nl 236739728 0x111c4718a670 0x1011c4718a670)) (N 236739730 (L 0x11ace163260) (nl 236739758 0x141a5718a670 0x111c1718a670))))) (N 236742311 (N 236741411 (N 236740628 (N 236739788 (L 0x11aae163260) (nl 236740570 0x142a3718a670 0x11aca9c3460)) (N 236740629 (L 0x11aaa9c3460) (nl 236741410 0x14c2a8bc3223 0x21ac69c3460))) (N 236741469 (N 236741440 (L 0x11a571c2660) (nl 236741441 0x11ca69c3460 0x14c4a4bc3223)) (N 236741470 (L 0x311b84dc2660) (nl 236742310 0x1432369a24f0 0x11a9a5c3460)))) (N 236763248 (N 236763215 (N 236743152 (L 0x1433893c3223) (nl 236762436 0x142a365a2670 0x11a59563260)) (N 236763219 (L 0x1c704d2b260) (nl 236763220 0x11f05953460 0x141b84d330f0))) (N 236764060 (N 236763276 (L 0x11c55563260) (nl 236763277 0x21a55563260 0x11a55563260)) (N 236764176 (nl 236764118 0x11b8e133260 0x11ace153460) (nl 236764177 0x11aae153460 0x1432371330f0))))))))) (N 237495846 (N 237421781 (N 237394690 (N 236789377 (N 236787665 (N 236787604 (N 236765859 (N 236765829 (L 0x191a9b11b860) (nl 236765858 0x191c9711b860 0x191a9711b860)) (N 236766699 (L 0x1432359630f0) (nl 236767541 0x191a9b11b860 0x142a35563270))) (N 236787609 (N 236787607 (L 0x2c704cab260) (nl 236787608 0x21f058d3460 0x11f04ce2660)) (N 236787636 (L 0x141d84cb30f0) (nl 236787637 0x21c554e3260 0x11c554e3260)))) (N 236788506 (N 236788449 (N 236788445 (L 0x21a554e3260) (nl 236788448 0x18f0d09a660 0xf11b8e133260)) (N 236788450 (L 0x11f0d0d2660) (nl 236788478 0x141b8e09a661 0x11cce0d3460))) (N 236788537 (N 236788507 (L 0x21ace0d3460) (nl 236788536 0x11a5b0ab260 0x11cae0d3460)) (N 236788565 (L 0x10432371330f0) (nl 236788566 0x191a9b09b860 0x142a3e0e2662))))) (N 237345916 (N 236791059 (N 236790217 (N 236789406 (L 0x191c9b09b860) (nl 236789407 0x191a9b09b860 0x1432398e30f0)) (N 236790218 (L 0x1a1c9709b860) (nl 236790219 0x191c9709b860 0x1434358e30f0))) (N 237345908 (N 236791088 (L 0x191c9b09b860) (nl 236791089 0x191a9b09b860 0x142a394e3270)) (N 237345912 (L 0x1638e10f160) (nl 237345914 0x14b8e10f160 0x12b8e12b160)))) (N 237346000 (N 237345943 (N 237345917 (L 0x11b8e127160) (nl 237345941 0x142ac718a1f0 0x14b8e10f160)) (N 237345972 (L 0x12b8e12b160) (nl 237345999 0x112c4718a570 0x1c26e127160))) (N 237370332 (N 237346001 (L 0x1012c4718a570) (nl 237370305 0x12b8e12b160 0x14b8e11b160)) (N 237370388 (L 0x1638e11b160) (nl 237370390 0x1c2ce11b160 0x1638e11b160)))))) (N 237419316 (N 237419083 (N 237394721 (N 237394695 (N 237394693 (L 0x18f0d09a560) (nl 237394694 0xf14b8e11b160 0x18f0d09a560)) (N 237394719 (L 0x2c1a5c8aac70) (nl 237394720 0x18f0d09a560 0xf1638e11b160))) (N 237394777 (N 237394748 (L 0x1a70d09a560) (nl 237394750 0x1c4ce09b160 0x1658e09b160)) (N 237394778 (L 0x2c2ce09b160) (nl 237394779 0x2638e09b160 0x12acb08f160)))) (N 237419200 (N 237419166 (N 237419108 (L 0x11ace163160) (nl 237419110 0x19c23c933860 0x12aae163160)) (N 237419195 (L 0x14a6e163160) (nl 237419199 0x194b8c917860 0x11a9e163160))) (N 237419257 (N 237419228 (L 0x1432969a21f0) (nl 237419256 0x111c47192570 0x1011c47192570)) (N 237419286 (L 0x11ace163160) (nl 237419315 0x111c17192570 0x11a9e163160))))) (N 237420881 (N 237420069 (N 237420040 (N 237420036 (L 0x142a37192570) (nl 237420038 0x194b8c517860 0x12a9e163160)) (N 237420041 (L 0x11a9e163160) (nl 237420067 0x2c3294792c70 0x112c17192570))) (N 237420098 (N 237420096 (L 0x111c47192570) (nl 237420097 0x12ace163160 0x1011c47192570)) (N 237420099 (L 0x11ace163160) (nl 237420879 0x141a57192570 0x12b899c3160)))) (N 237421721 (N 237421718 (N 237420939 (L 0x11b899c3160) (nl 237420940 0x11aca9c3460 0x14c2c8dc30a3)) (N 237421719 (L 0x14f04d63160) (nl 237421720 0xf12b899c3160 0x12f05963160))) (N 237421751 (N 237421722 (L 0xf11b899c3160) (nl 237421723 0x11f05963160 0x2c1a94d92c70)) (N 237421779 (nl 237421752 0x11cc69c3460 0x14c4c4dc30a3) (nl 237421780 0x21ac69c3460 0x11a571c2560))))))) (N 237447909 (N 237444425 (N 237423462 (N 237422620 (N 237422563 (N 237422559 (L 0x141a569a2570) (nl 237422561 0x491a9c563260 0x12a9e163160)) (N 237422564 (L 0x11a9e163160) (nl 237422592 0x442a35592c70 0x111c47192570))) (N 237422650 (N 237422621 (L 0x1011c47192570) (nl 237422622 0x11ace163160 0x141a57192570)) (N 237422679 (L 0x111c17192570) (nl 237422680 0x11a9e163160 0x142a37192570)))) (N 237424333 (N 237424302 (N 237423520 (L 0x11aca9c3460) (nl 237423521 0x11aaa9c3460 0x14a2a8bc3423)) (N 237424303 (L 0x21ac69c3460) (nl 237424332 0x11a571c2560 0x11ca69c3460))) (N 237425202 (N 237424361 (L 0x14a4a4bc3423) (nl 237424362 0x311a94d92c60 0x142a369a2570)) (N 237425203 (L 0x11a9a5c3460) (nl 237426044 0x1433893911f0 0x2c2a35592c70))))) (N 237446950 (N 237446107 (N 237444485 (N 237444427 (L 0x194b8c50f860) (nl 237444456 0x12a9e163160 0x112c4718a570)) (N 237445268 (L 0x12ace163160) (nl 237445326 0x12b899c3160 0x12a9a9c3460))) (N 237446138 (N 237446108 (L 0x14f04d63160) (nl 237446109 0xf12b899c3160 0x12f05963160)) (N 237446167 (L 0x12c969c3460) (nl 237446948 0x192ac478ac60 0x311a9c563860)))) (N 237447010 (N 237446981 (N 237446952 (L 0x12a9e163160) (nl 237446979 0x11a9e163160 0x112c4718a570)) (N 237447008 (L 0x111c4718a4f0) (nl 237447009 0x12ace163160 0x1011c4718a4f0))) (N 237447068 (N 237447011 (L 0x11ace163160) (nl 237447039 0x14a25e1a2523 0x1c49e1891e0)) (N 237447851 (nl 237447849 0x11a9e163160 0x12a9a9c3460) (nl 237447852 0x11aca9c3460 0x14c2c8bc3123)))))) (N 237473081 (N 237470527 (N 237448722 (N 237448692 (N 237447910 (L 0x11aaa9c3460) (nl 237448691 0x14a2a8bc3423 0x21ac69c3460)) (N 237448693 (L 0x11a571c2560) (nl 237448721 0x141a569a2570 0x11ca69c3460))) (N 237469715 (N 237448750 (L 0x14a4a4bc3423) (nl 237448751 0x311a94dc2c60 0x142a369a2570)) (N 237470496 (L 0x19638871b860) (nl 237470498 0x1c704d33160 0x12f05553460)))) (N 237471400 (N 237471341 (N 237470556 (L 0x19658471b860) (nl 237471339 0x19638471b860 0x12b8e133160)) (N 237471397 (L 0x11b8e133160) (nl 237471399 0x12a9e153460 0x11ace153460))) (N 237472240 (N 237471457 (L 0x141a57133170) (nl 237471458 0x11aae153460 0x142a37133170)) (N 237472298 (L 0x11a59963160) (nl 237473080 0x191a9b11b860 0x21a55963160))))) (N 237495728 (N 237494886 (N 237473139 (N 237473082 (L 0x11a55963160) (nl 237473110 0x141a55963170 0x191c9711b860)) (N 237473140 (L 0x191a9711b860) (nl 237494885 0x142a35963170 0x2c704cb3160))) (N 237494916 (N 237494887 (L 0x22f054d3460) (nl 237494915 0x19670469ac60 0x1a658469b860)) (N 237495726 (L 0x19658469b860) (nl 237495727 0x18f0d09a560 0xf12b8e133160)))) (N 237495760 (N 237495731 (N 237495729 (L 0x12f0d0d2560) (nl 237495730 0xf11b8e133160 0x11f0d0d2560)) (N 237495757 (L 0x442a3c4b2c70) (nl 237495759 0x12c9e0d3460 0x11cce0d3460))) (N 237495788 (N 237495786 (L 0x1041a57133170) (nl 237495787 0x192acb08f860 0x21ace0d3460)) (N 237495817 (nl 237495789 0x11a5b0b3160 0x2c1ace096c62) (nl 237495818 0x11cae0d3460 0x1042a37133170)))))))) (N 238833877 (N 238154233 (N 238128220 (N 237497500 (N 237496658 (N 237496628 (N 237495847 (L 0x191a9b09b860) (nl 237496600 0x442a3c4b2c70 0x11c598e3160)) (N 237496629 (L 0x21a598e3160) (nl 237496630 0x11a598e3160 0x141a598e3170))) (N 237497469 (N 237496687 (L 0x191c9b09b860) (nl 237496688 0x191a9b09b860 0x142a398e3170)) (N 237497498 (L 0x21a558e3160) (nl 237497499 0x1a1c9709b860 0x191c9709b860)))) (N 238126596 (N 238102002 (N 238101975 (L 0x142c358e3170) (nl 238102000 0x1970d0b2360 0x1c70d08e360)) (N 238102058 (L 0x1a70d0aa360) (nl 238126480 0x3434e0aa360 0x1538c9c2360))) (N 238127321 (N 238126597 (L 0x14b2d1c2360) (nl 238127319 0x141a97192370 0x1638c5c2360)) (N 238127379 (L 0x14b8c5c2360) (nl 238127380 0x1534d1c2360 0x141a97192370))))) (N 238131613 (N 238129061 (N 238129004 (N 238128999 (L 0x11acb1c2360) (nl 238129003 0x18f059a2360 0x157069a2360)) (N 238129032 (L 0x141b159a2370) (nl 238129060 0x11cc71c2360 0x21ac71c2360))) (N 238129960 (N 238129844 (L 0x11ac71c2360) (nl 238129902 0x1538c3c2360 0x1534d1c2360)) (N 238129961 (L 0x14b2d1c2360) (nl 238130801 0x141a97192370 0x11a9b1c2360)))) (N 238151766 (N 238132483 (N 238131642 (L 0x11c971c2360) (nl 238131643 0x11a971c2360 0x141a969a2370)) (N 238133325 (L 0x11a9b1c2360) (nl 238151708 0x2c2a355a2a70 0x1638c5c2360))) (N 238153390 (N 238152607 (L 0x14b4d1c2360) (nl 238153388 0x12acb1c21e0 0x18f059a2360)) (N 238153448 (nl 238153419 0x14f069a2360 0x12cc71c21e0) (nl 238154231 0x12ac71c21e0 0x1638c3c2360)))))) (N 238203011 (N 238156031 (N 238155132 (N 238154292 (N 238154289 (L 0x1538c3c2360) (nl 238154291 0x14b4d1c2360 0x1534d1c2360)) (N 238154349 (L 0x141ac718a2f0) (nl 238154350 0x14b2d1c2360 0x2c2a3718a670))) (N 238155973 (N 238155190 (L 0x11acb1c2360) (nl 238155972 0x11a9b1c2360 0x21ac71c2360)) (N 238155974 (L 0x11ac71c2360) (nl 238156002 0x141ac63a2370 0x11c971c2360)))) (N 238180420 (N 238178680 (N 238156032 (L 0x11a971c2360) (nl 238177779 0x141a969a2370 0x12f059621e0)) (N 238178738 (L 0x11ace162360) (nl 238180362 0x11a9e162360 0x51a55962170))) (N 238202168 (N 238202166 (L 0x1d1a9691a470) (nl 238202167 0x347054d2360 0x22f058e21e0)) (N 238203007 (L 0x12f058e21e0) (nl 238203009 0x18f0d0b2360 0x14f0d0d2360))))) (N 238204780 (N 238203098 (N 238203068 (N 238203012 (L 0x1570d0d2360) (nl 238203040 0x141b8e0b22e2 0x11cce0e2360)) (N 238203069 (L 0x21ace0e2360) (nl 238203070 0x11ace0e2360 0x141ace0e22e2))) (N 238203910 (N 238203127 (L 0x11c9e0e2360) (nl 238203128 0x11a9e0e2360 0x442a3c4b2c70)) (N 238203968 (L 0x51a598e2170) (nl 238204750 0x1d1a9a89a470 0x61a558e2170)))) (N 238809310 (N 238809281 (N 238809255 (L 0x1d1c9689a470) (nl 238809256 0x2970d0b1360 0x14f0b08d360)) (N 238809282 (L 0x2c70d08d360) (nl 238809283 0x2a70d0a9360 0x1670b08d360))) (N 238833760 (N 238809339 (L 0x3454e0a9360) (nl 238833670 0x2c2ce08d360 0x14f0c961360)) (N 238833848 (nl 238833761 0xf1538c9c2360 0x1570d151360) (nl 238833849 0x14d2d1c1360 0x1041a97192370))))))) (N 238859018 (N 238836313 (N 238834661 (N 238834602 (N 238834599 (N 238833878 (L 0x11a9b1c1360) (nl 238834598 0x5c1a9d1c1a46 0x14f0c561360)) (N 238834600 (L 0xf1638c5c2360) (nl 238834601 0x14f0d151360 0xf14b8c5c2360))) (N 238834632 (N 238834603 (L 0x1570d151360) (nl 238834631 0x442a3e1a1652 0x1554d1c1360)) (N 238834659 (L 0x1041a97192370) (nl 238834660 0x2534d1c1360 0x11acb1c1360)))) (N 238835501 (N 238835444 (N 238835439 (L 0x141ace1a12d2) (nl 238835443 0x18f099a1360 0x1570a9a1360)) (N 238835472 (L 0x141b199a1370) (nl 238835500 0x11ccb1c1360 0x21acb1c1360))) (N 238836284 (N 238836280 (L 0x11acb1c1360) (nl 238836283 0x28f059a1360 0x257069a1360)) (N 238836285 (L 0x11f05961360) (nl 238836312 0x141d159a1370 0x21cc71c1360))))) (N 238837242 (N 238837154 (N 238837124 (N 238836341 (L 0x11cc71c1360) (nl 238837121 0x21ac71c1360 0x14f0c361360)) (N 238837125 (L 0xf1538c3c2360) (nl 238837126 0x1570d151360 0x741a9e191358))) (N 238837212 (N 238837182 (L 0x1554d1c1360) (nl 238837183 0x2534d1c1360 0x11acb1c1360)) (N 238837213 (L 0x14d2d1c1360) (nl 238837241 0x1041a97192370 0x11a9b1c1360)))) (N 238838895 (N 238838083 (N 238838053 (L 0x2c2a3e1a1652) (nl 238838082 0x11c9b1c1360 0x11a9b1c1360)) (N 238838893 (L 0x141a9a9a1370) (nl 238838894 0x21c971c1360 0x11c971c1360))) (N 238839765 (N 238839735 (L 0x141c969a1370) (nl 238839764 0x11c9b1c1360 0x11a9b1c1360)) (N 238858988 (nl 238858987 0x2c2a395a1a70 0x14f0c561360) (nl 238858989 0xf1638c5c2360 0x1670d149360)))))) (N 238861601 (N 238861511 (N 238860669 (N 238859830 (N 238859047 (L 0x14d4d1c1360) (nl 238859828 0x12acb1c11e0 0x18f099a1360)) (N 238859859 (L 0x14f0a9a1360) (nl 238859888 0x12ccb1c11e0 0x12acb1c11e0))) (N 238860699 (N 238860670 (L 0x28f059a1360) (nl 238860671 0x24f069a1360 0x12f059611e0)) (N 238860700 (L 0x22cc71c11e0) (nl 238861510 0x12cc71c11e0 0x14f0c361360)))) (N 238861543 (N 238861514 (N 238861512 (L 0xf1638c3c2360) (nl 238861513 0x1670d149360 0xf1538c3c2360)) (N 238861515 (L 0x14f0d149360) (nl 238861541 0x442a3d1c1652 0x14d4d1c1360))) (N 238861571 (N 238861544 (L 0x1554d1c1360) (nl 238861570 0x1041ac718a2f0 0x12acb1c11e0)) (N 238861572 (L 0x2534d1c1360) (nl 238861573 0x11acb1c1360 0x141ace1a12d2))))) (N 238863282 (N 238862413 (N 238861631 (N 238861602 (L 0x14d2d1c1360) (nl 238861630 0x11c2a3718a670 0x11a9b1c1360)) (N 238862384 (L 0x2c2a3e1a1652) (nl 238862412 0x11ccb1c1360 0x21acb1c1360))) (N 238862471 (N 238862414 (L 0x11acb1c1360) (nl 238862442 0x141aca3a1370 0x11c9b1c1360)) (N 238862472 (L 0x11a9b1c1360) (nl 238863253 0x141a9a9a1370 0x21ac71c1360)))) (N 238885060 (N 238884219 (N 238863283 (L 0x21c971c1360) (nl 238863284 0x11c971c1360 0x141c969a1370)) (N 238885058 (L 0x12f099611e0) (nl 238885059 0x34705551360 0x22f059611e0))) (N 238885903 (N 238885899 (L 0x12f059611e0) (nl 238885901 0x18f0d131360 0x14f0d151360)) (N 238885932 (nl 238885904 0x1570d151360 0x141b8e1312e2) (nl 238885960 0x11cce161360 0x21ace161360)))))))))) (N 277129625 (N 257984288 (N 257224025 (N 256492236 (N 238911162 (N 238910289 (N 238886860 (N 238886019 (N 238885962 (L 0x11ace161360) (nl 238885990 0x141ace1612e2 0x11c9e161360)) (N 238886020 (L 0x11a9e161360) (nl 238886802 0x442a3c531c70 0x51a59961170))) (N 238909447 (N 238887642 (L 0x1d1a9a919470) (nl 238887672 0x61a55961170 0x1d1c96919470)) (N 238909448 (L 0x2c704cb11e0) (nl 238910288 0x22f058e11e0 0x28f0d0b1360)))) (N 238910321 (N 238910292 (N 238910290 (L 0x24f0d0d1360) (nl 238910291 0x12f0b0b11e0 0x2570d0d1360)) (N 238910293 (L 0x11f0b0b1360) (nl 238910320 0x141d8e0b12e2 0x21cce0e1360))) (N 238910378 (N 238910322 (L 0x11cce0e1360) (nl 238910349 0x141cce0e12e2 0x21ace0e1360)) (N 238910379 (L 0x21c9e0e1360) (nl 238910380 0x11c9e0e1360 0x442c3c4b1c70))))) (N 256418346 (N 255683917 (N 238912060 (N 238911190 (L 0x51c598e1170) (nl 238911220 0x61a598e1170 0x1d1c9a899470)) (N 255682351 (L 0x1e1c96899470) (nl 255683105 0x1c70c5312c2 0x1c70c331342))) (N 255732691 (N 255707491 (L 0x1c70c331342) (nl 255708303 0x1c70c331342 0x1c70c331342)) (N 256397205 (L 0x1c70c329344) (nl 256397263 0x11b8e133242 0x11b8e133242)))) (N 256443458 (N 256420753 (N 256419071 (L 0x11b8e133242) (nl 256419129 0x11b8e133242 0x11b8e133242)) (N 256442619 (L 0x11f07133242) (nl 256442677 0x11b8e12b244 0x11b8e12b244))) (N 256445140 (N 256443516 (L 0x12b8e12b242) (nl 256445138 0x12b8e12b242 0x1c704d27242)) (N 256491397 (L 0x12f0712b242) (nl 256492234 0x18f0d09a642 0x18f0d09a642)))))) (N 256616822 (N 256544438 (N 256520919 (N 256519266 (N 256493916 (L 0x18f0d09a642) (nl 256519150 0x2c705497242 0x11a9e163244)) (N 256519267 (L 0x11aae163244) (nl 256520107 0x141a971c3246 0x11aaa9c3444))) (N 256543539 (N 256520948 (L 0x11ca69c3444) (nl 256543537 0x311a94d92c50 0x12a9e163242)) (N 256543597 (L 0x11a9e163244) (nl 256543598 0x11ace163242 0x141ac71c3145)))) (N 256592318 (N 256567986 (N 256545278 (L 0x11aca9c3442) (nl 256545279 0x21ac69c3442 0x11a571c2642)) (N 256592313 (L 0x11ace153442) (nl 256592317 0x18f0d09a642 0x11f0d0d2642))) (N 256592375 (N 256592346 (L 0x141b8e0b3145) (nl 256592374 0x11cce0d3442 0x21ace0d3442)) (N 256616706 (L 0x11a5b0ab250) (nl 256616764 0x11a9e163244 0x11ace163242))))) (N 257126323 (N 256619345 (N 256618475 (N 256616823 (L 0x11aae163244) (nl 256617663 0x141a971c3246 0x11aaa9c3444)) (N 256618504 (L 0x11ca69c3444) (nl 256618505 0x611a969c2348 0x142a359c3452))) (N 256667253 (N 256620187 (L 0x11a9a5c3444) (nl 256642893 0x142a355c3454 0x314b8471b844)) (N 256668123 (L 0x314d8469b844) (nl 257126265 0x311a9b09b844 0x11b8e133242)))) (N 257152390 (N 257150652 (N 257149813 (L 0x11b8e133242) (nl 257149871 0x11b8e12b244 0x11b8e12b244)) (N 257150708 (L 0x12b8e12b242) (nl 257150710 0x1c26e127242 0x12b8e12b242))) (N 257199430 (N 257198591 (L 0x2c265587250) (nl 257199428 0x18f0d09a642 0x18f0d09a642)) (N 257223908 (nl 257199486 0x18f0d09a642 0x2c2ae097242) (nl 257224024 0x11a9e163244 0x11aae163244))))))) (N 257930464 (N 257252618 (N 257249975 (N 257229912 (N 257225706 (N 257224865 (L 0x141a971c3246) (nl 257225677 0x11aaa9c3444 0x11ca69c3444)) (N 257226547 (L 0x191a94d92c50) (nl 257229070 0x11aae163244 0x11a9a5c3444))) (N 257248355 (N 257248295 (L 0x142a355c3454) (nl 257248297 0x12a9e163242 0x11a9e163244)) (N 257248356 (L 0x11ace163242) (nl 257249196 0x141ac71c30c6 0x11aca9c3442)))) (N 257250820 (N 257250008 (N 257249979 (L 0x14f04d63242) (nl 257249980 0x11f05963242 0x141b859c30c6)) (N 257250036 (L 0x11cc69c3442) (nl 257250037 0x21ac69c3442 0x11a571c2642))) (N 257250937 (N 257250878 (L 0x11a9e163244) (nl 257250936 0x11ace163242 0x11aae163244)) (N 257251777 (L 0x141a971c3246) (nl 257252589 0x11aaa9c3444 0x11ca69c3444))))) (N 257299715 (N 257277007 (N 257254301 (N 257252619 (L 0x311b84bc2642) (nl 257253459 0x142a359c3452 0x11a9a5c3444)) (N 257274368 (L 0x142a355c3454) (nl 257275325 0x11f05953442 0x11aae153444))) (N 257299598 (N 257298756 (L 0x191a9711b844) (nl 257298757 0x21f058d3442 0x11f04ce2641)) (N 257299685 (L 0x11f0d0d2642) (nl 257299714 0x11cae0d3444 0x191a9b09b844)))) (N 257857148 (N 257302237 (N 257300555 (L 0x142a3e0b3452) (nl 257301367 0x191a9b09b844 0x191c9709b844)) (N 257857065 (L 0x191a9b09b844) (nl 257857092 0x11b8e127144 0x12b8e12b144))) (N 257905868 (N 257857150 (L 0x1c26e127144) (nl 257905843 0x12b8e12b144 0x18f0d09a544)) (N 257905926 (nl 257905870 0x18f0d09a544 0x1a70d096542) (nl 257930348 0x2c2ce097142 0x11a9e163144)))))) (N 257955634 (N 257932929 (N 257932088 (N 257931189 (N 257930465 (L 0x11a9e163144) (nl 257931187 0x2c2a359a3852 0x12a9e163144)) (N 257931247 (L 0x11a9e163144) (nl 257931248 0x11ace163144 0x141ac71c30c6))) (N 257932872 (N 257932867 (L 0x11aca9c3442) (nl 257932871 0x14f04d63144 0x11f05963144)) (N 257932900 (L 0x141b859c30c6) (nl 257932928 0x11cc69c3442 0x21ac69c3442)))) (N 257935481 (N 257933828 (N 257933712 (L 0x11a571c2544) (nl 257933770 0x11a9e163144 0x11ace163144)) (N 257933829 (L 0x11a9e163144) (nl 257934669 0x2c1a97193846 0x11aaa9c3444))) (N 257936351 (N 257935510 (L 0x11ca69c3444) (nl 257935511 0x311a94d92c50 0x142a359c3452)) (N 257937193 (L 0x11a9a5c3444) (nl 257955576 0x142a355c3454 0x12a9e163144))))) (N 257958218 (N 257958099 (N 257957258 (N 257956475 (L 0x12ace163142) (nl 257957256 0x12a9a9c3442 0x14f04d63144)) (N 257957287 (L 0x12f05963142) (nl 257957316 0x12c969c3442 0x192ac478ac50))) (N 257958159 (N 257958101 (L 0x12a9e163144) (nl 257958157 0x11a9e163144 0x12ace163142)) (N 257958160 (L 0x11ace163144) (nl 257958217 0x141ac71c30c6 0x11a9e163144)))) (N 257959870 (N 257959840 (N 257959000 (L 0x442a355c3454) (nl 257959058 0x11aca9c3442 0x11aaa9c3444)) (N 257959841 (L 0x21ac69c3442) (nl 257959842 0x11a571c2544 0x141a559c3452))) (N 257981647 (N 257959899 (L 0x11ca69c3444) (nl 257959900 0x311a94dc2c44 0x142a359c3452)) (N 257982606 (nl 257982548 0x12f05553442 0x11ace153442) (nl 257984230 0x11aae153444 0x11a55963150)))))))) (N 276908383 (N 259348391 (N 258662915 (N 258006966 (N 258006879 (N 258006036 (N 258006034 (L 0x191a9711b844) (nl 258006035 0x2c704cb30c2 0x22f054d3442)) (N 258006875 (L 0x196704696c42) (nl 258006877 0x18f0d09a544 0x12f0d0d2542))) (N 258006936 (N 258006880 (L 0x11f0d0d2544) (nl 258006908 0x141b8e0b30c6 0x11cce0d3442)) (N 258006937 (L 0x21ace0d3442) (nl 258006938 0x11a5b0b3150 0x141a5e0b3452)))) (N 258008648 (N 258007778 (N 258006995 (L 0x11cae0d3444) (nl 258006996 0x191a9b09b844 0x142a3e0b3452)) (N 258007836 (L 0x11a598e3150) (nl 258008618 0x191a9b09b844 0x21a558e3150))) (N 258640152 (N 258637745 (L 0x191c9709b844) (nl 258638528 0x14b2d1c2344 0x14b4d1c2342)) (N 258641109 (L 0x14f069a2342) (nl 258642791 0x14b2d1c2344 0x11a971c2344))))) (N 259345026 (N 258713315 (N 258665498 (N 258664539 (L 0x14b4d1c2342) (nl 258665440 0x14f069a2342 0x14b4d1c2342)) (N 258667122 (L 0x14b2d1c2344) (nl 258667180 0x11ac71c22c2 0x11a971c2344))) (N 258714276 (N 258714160 (L 0x347054d22c2) (nl 258714218 0x14f0d0d2342 0x11ace0e22c2)) (N 259320430 (L 0x11a9e0e2344) (nl 259344997 0x2c70d08d344 0x14d2d1c1344)))) (N 259345809 (N 259345752 (N 259345747 (L 0x11a9b1c1344) (nl 259345751 0x14f0c561344 0x14f0d151342)) (N 259345780 (L 0x442a3e1a1652) (nl 259345808 0x14d4d1c1342 0x24b4d1c1342))) (N 259347433 (N 259346592 (L 0x11acb1c12c2) (nl 259347432 0x14f0a9a1342 0x24f069a1342)) (N 259348361 (nl 259348274 0x11f059612c2 0x14f0d151342) (nl 259348390 0x14d2d1c1344 0x11a9b1c1344)))))) (N 259373620 (N 259372659 (N 259370167 (N 259350913 (N 259349231 (L 0x141a9e1a1354) (nl 259350043 0x11a9b1c1344 0x11c971c1344)) (N 259370136 (L 0x11a9b1c1344) (nl 259370138 0x14f0c561344 0x1670d1492c2))) (N 259371818 (N 259370196 (L 0x14d4d1c1342) (nl 259370979 0x12acb1c11c2 0x14f0a9a1342)) (N 259371819 (L 0x28f059a1342) (nl 259371820 0x24f069a1342 0x12f059611c2)))) (N 259372721 (N 259372664 (N 259372661 (L 0x14f0c361344) (nl 259372663 0x1670d1492c2 0x14f0d149344)) (N 259372692 (L 0x2c1b8e185646) (nl 259372720 0x14d4d1c1342 0x24b4d1c1342))) (N 259372779 (N 259372722 (L 0x11acb1c12c2) (nl 259372750 0x141ace1a12d2 0x14d2d1c1344)) (N 259372780 (L 0x11a9b1c1344) (nl 259373562 0x141a9e1a1354 0x11acb1c12c2))))) (N 259421470 (N 259397168 (N 259396207 (N 259374402 (L 0x11a9b1c1344) (nl 259374432 0x21ac71c12c2 0x11c971c1344)) (N 259397052 (L 0x347055512c2) (nl 259397110 0x14f0d151342 0x11ace1612c2))) (N 259421440 (N 259420596 (L 0x11a9e161344) (nl 259421437 0x2c704cb11c1 0x28f0d0b1342)) (N 259421441 (L 0x24f0d0d1342) (nl 259421442 0x11f0b0b12c2 0x141e8e0b12d2)))) (N 276218640 (N 276193500 (N 259421498 (L 0x11cce0e12c2) (nl 259421528 0x21ace0e12c2 0x11c9e0e1344)) (N 276194254 (L 0x1c70c531185) (nl 276195066 0x1c70c331186 0x1c70c331186))) (N 276908350 (N 276219452 (L 0x1c70c331186) (nl 276243840 0x1c70c331186 0x194e4e161186)) (N 276908354 (nl 276908353 0x14b8e11b203 0xf11b8e133242) (nl 276908355 0x11b8e12b205 0x141b8e192525))))))) (N 277030416 (N 276954607 (N 276931061 (N 276930219 (N 276929466 (N 276908411 (L 0x51cce1a3034) (nl 276908412 0x61ace1a3034 0x11a5e133412)) (N 276929495 (L 0x51cae1a3034) (nl 276930216 0x791a9c91b818 0x491a9c963806))) (N 276930249 (N 276930220 (L 0xf11b8e133242) (nl 276930221 0x11b8e127206 0x141b8e192525)) (N 276930277 (L 0x51cce1a3034) (nl 276930278 0x61ace1a3034 0x11a5e133412)))) (N 276953769 (N 276953764 (N 276931901 (L 0x194b887c3206) (nl 276931902 0xf11b89593250 0x11f04d33411)) (N 276953767 (L 0x14b8e10f206) (nl 276953768 0xf11b8e12b244 0x11b8e127206))) (N 276953826 (N 276953797 (L 0x141b8e186626) (nl 276953825 0x51cce1a3034 0x61ace1a3034)) (N 276954605 (L 0x11a5e12b414) (nl 276954606 0x14b8e10f206 0xf12b8e12b242))))) (N 277002545 (N 276956288 (N 276955446 (N 276954636 (L 0x12b8e12b203) (nl 276954665 0x52cce1a3032 0x791a5d14b80c)) (N 276955448 (L 0x194b887c3206) (nl 276956287 0x194b887c3206 0x1c704d27203))) (N 276978994 (N 276956289 (L 0xf12b8958b250) (nl 276978157 0x194f04763206 0x14b8e10f206)) (N 276978996 (L 0x14b8e10f206) (nl 276980676 0x14b8e10f206 0x1c70550f205)))) (N 277005065 (N 277003384 (N 277002546 (L 0xf14b8e11b242) (nl 277003383 0x11f0d096612 0x18f0d08e606)) (N 277003385 (L 0xf14b8e11b242) (nl 277004224 0x12f0d08e612 0x1c70948f205))) (N 277030299 (N 277027772 (L 0x2c70548f205) (nl 277030298 0x491a9c963806 0xf11a9e163244)) (N 277030387 (nl 277030386 0x11a9e163206 0x51cad1c3034) (nl 277030415 0x1041a971c3246 0x11a9e163206)))))) (N 277079134 (N 277054718 (N 277054685 (N 277032067 (N 277031227 (L 0x142a3e1a2632) (nl 277031256 0xf21aa69c3444 0x311a98da3814)) (N 277032068 (L 0xf11aaa9c3444) (nl 277054684 0x311c94da3814 0x194b8e10f206))) (N 277054688 (N 277054686 (L 0xf12a9e163242) (nl 277054687 0x192b8e12b203 0xf11a9e163244)) (N 277054689 (L 0x11a9e163206) (nl 277054717 0x141b1e1a2626 0x51ccd1c3034)))) (N 277055587 (N 277054747 (N 277054745 (L 0x1041ac71c3145) (nl 277054746 0x61acd1c3034 0x11a9e163206)) (N 277055558 (L 0x141a5e1a2632) (nl 277055586 0xf21ac69c3442 0xf11cc69c3442))) (N 277079077 (N 277056427 (L 0x11a599c3412) (nl 277079073 0x21a559c3412 0x14b8e11b203)) (N 277079078 (L 0x11b8e12b205) (nl 277079106 0x141b8e133125 0xf21ace0d3442))))) (N 277127856 (N 277103494 (N 277103465 (N 277079135 (L 0xf11cce0d3442) (nl 277103462 0x11a5e133412 0x18f0d09a603)) (N 277103466 (L 0xf11b8e133242) (nl 277103467 0x11f0d09a611 0x141d8e0b3125))) (N 277127851 (N 277103495 (L 0xf11ace153442) (nl 277103523 0x11c5e0b3412 0x21a5e0b3412)) (N 277127854 (L 0x54f0c363026) (nl 277127855 0xf11a9e163244 0x11a9e163206)))) (N 277127971 (N 277127913 (N 277127884 (L 0x141b1e1a2626) (nl 277127912 0x51ccd1c3034 0x61acd1c3034)) (N 277127942 (L 0x11a9e163206) (nl 277127943 0x51cad1c3034 0x1041a971c3246))) (N 277128812 (N 277127972 (L 0x11a9e163206) (nl 277128783 0x142a3e1a2632 0xf21aa69c3444)) (N 277129623 (nl 277128813 0x311a98da3814 0x142a399c3432) (nl 277129624 0xf11aaa9c3444 0x311c94da3814))))))))) (N 278447501 (N 277763737 (N 277735173 (N 277661800 (N 277637415 (N 277154883 (N 277130495 (N 277130465 (L 0x142c359c3432) (nl 277130494 0xf21a965c3444 0x491a595a3814)) (N 277153201 (L 0x142a395c3434) (nl 277154013 0x314b8871b824 0x314d8471b824))) (N 277637410 (N 277178401 (L 0x311a9b11b824) (nl 277179243 0x324d8469b824 0x311c9b09b824)) (N 277637413 (L 0x311b8e12b205) (nl 277637414 0xf11b8e133242 0x11b8e127206)))) (N 277660962 (N 277637472 (N 277637443 (L 0x141b8e1924a6) (nl 277637471 0x51cce1a3034 0x61ace1a3034)) (N 277660958 (L 0x11a6e133411) (nl 277660961 0x14b8e10f206 0xf11b8e12b244))) (N 277661019 (N 277660963 (L 0x11b8e127206) (nl 277660991 0x141b8e186626 0x51cce1a3034)) (N 277661020 (L 0x61ace1a3034) (nl 277661799 0x11a6e127414 0x14b8e10f206))))) (N 277686246 (N 277661859 (N 277661830 (N 277661801 (L 0xf12b8e12b242) (nl 277661828 0x12b8e12b203 0xf1c26e127242)) (N 277661857 (L 0x52cce1a3032) (nl 277661858 0x1c26e127203 0x62ace1a3032))) (N 277685351 (N 277662698 (L 0x19623c363806) (nl 277663539 0x311a599c3412 0x321a559c3412)) (N 277686188 (L 0x14b8e10f206) (nl 277686190 0x14b8e10f206 0x14b8e10f206)))) (N 277710606 (N 277710577 (N 277709739 (L 0x1c2ae10f205) (nl 277709740 0xf14b8e11b242 0x11f0d096612)) (N 277710578 (L 0x18f0d08e606) (nl 277710579 0xf14b8e11b242 0x12f0d08e612))) (N 277735056 (N 277710635 (L 0x1c4ae08f205) (nl 277734966 0x2c2ae08f205 0x19c23c333806)) (N 277735144 (nl 277735057 0xf11a9e163244 0x11a9e163206) (nl 277735145 0x51cad1c3034 0x1041a971c3246)))))) (N 277760288 (N 277759443 (N 277737667 (N 277736014 (N 277735174 (L 0x11a9e163206) (nl 277735985 0x142a3e1a2632 0xf21aa69c3444)) (N 277736825 (L 0x191a98da3814) (nl 277736826 0xf11aaa9c3444 0x191c94da3814))) (N 277740219 (N 277737696 (L 0x51cad1c3034) (nl 277740190 0x11a9e163206 0xf21a965c3444)) (N 277740220 (L 0x491a595a3814) (nl 277759442 0x142a395c3434 0x311a9e163206)))) (N 277759476 (N 277759446 (N 277759444 (L 0xf12a9e163242) (nl 277759445 0x311a9e163206 0xf11a9e163244)) (N 277759447 (L 0x11a9e163206) (nl 277759475 0x141b1e1a2626 0x51ccd1c3034))) (N 277759505 (N 277759503 (L 0x1041ac71c30c6) (nl 277759504 0x61acd1c3034 0x11a9e163206)) (N 277760283 (L 0x141a5e1a2632) (nl 277760287 0x14b88dc3203 0x11b895c3205))))) (N 277761968 (N 277761128 (N 277760345 (N 277760316 (L 0x141b899c30a6) (nl 277760344 0xf21ac69c3442 0xf11cc69c3442)) (N 277761124 (L 0x11a599c3412) (nl 277761127 0x14f04d63203 0xf11b899c3242))) (N 277761157 (N 277761129 (L 0x11f05563205) (nl 277761156 0x141d859c30a6 0xf11aca9c3442)) (N 277761185 (L 0x11c559c3412) (nl 277761965 0x21a559c3412 0xd91a5c92b818)))) (N 277762056 (N 277761998 (N 277761969 (L 0xf11a9e163244) (nl 277761970 0x11a9e163206 0x141b1e1a2626)) (N 277762026 (L 0x51ccd1c3034) (nl 277762027 0x61acd1c3034 0x11a9e163206))) (N 277762086 (N 277762057 (L 0x51cad1c3034) (nl 277762085 0x1041a971c3246 0x11a9e163206)) (N 277762926 (nl 277762897 0x142a3e1a2632 0xf21aa69c3444) (nl 277762927 0x311a98dc3414 0x142a399c3432))))))) (N 278441496 (N 277813357 (N 277786475 (N 277784676 (N 277764579 (N 277763738 (L 0xf11aaa9c3444) (nl 277763739 0x311c94dc3414 0x142c359c3432)) (N 277764608 (L 0xf21a965c3444) (nl 277764609 0x491a595a3814 0x142a395c3434))) (N 277786358 (N 277785516 (L 0x194b8871b824) (nl 277785517 0xf11f098d3442 0x11f04d33411)) (N 277786445 (L 0x11b8e12b205) (nl 277786474 0xf21aae0d3444 0x191a9d11b814)))) (N 277810747 (N 277788997 (N 277787315 (L 0x142a3e133432) (nl 277788127 0x191a9b11b824 0x191c9711b824)) (N 277809905 (L 0x191a9b11b824) (nl 277810746 0x21f04cb3411 0xf11b8e133242))) (N 277810835 (N 277810833 (L 0x11f0d09a611) (nl 277810834 0xf11aae153444 0x191c9d09b814)) (N 277811675 (L 0x142c3e0b3432) (nl 277812515 0x191c9b09b824 0x1a1c9709b824))))) (N 278368299 (N 278368240 (N 278368214 (N 278368210 (L 0x191c9b09b824) (nl 278368213 0x311a9c963806 0xf11b8e127144)) (N 278368215 (L 0x191a9c963806) (nl 278368239 0x2c1acc3c2c26 0x194a3c963806))) (N 278368270 (N 278368241 (L 0xf12b8e12b144) (nl 278368268 0x192aac963803 0xf1c26e127144)) (N 278368297 (L 0x52cce1a3032) (nl 278368298 0x194a3c963806 0x62ace1a3032)))) (N 278416992 (N 278392630 (N 278392603 (L 0x194a3c963806) (nl 278392628 0x191a5d133812 0x19c23c333806)) (N 278392686 (L 0x1638e10f086) (nl 278416991 0x1c2ce10f086 0xf14b8e11b144))) (N 278417019 (N 278417017 (L 0x11f0d096514) (nl 278417018 0x311f0c2b2c06 0xf1638e117142)) (N 278417075 (nl 278417046 0x12f0d08e514 0x1c4ce08f086) (nl 278441406 0x2c2ce08f086 0x19c23c333806)))))) (N 278444019 (N 278442367 (N 278442334 (N 278441585 (N 278441497 (L 0xf11a9e163144) (nl 278441584 0x191b8c333806 0x51cad1c3034)) (N 278441613 (L 0x11c2a359a3852) (nl 278441614 0x491a9e163206 0x142a3e1a2534))) (N 278442337 (N 278442335 (L 0x1094b8c517844) (nl 278442336 0xf12a9e163144 0x192b8c533803)) (N 278442338 (L 0xf11a9e163144) (nl 278442339 0x191b8c333806 0x441a9e192c26)))) (N 278443179 (N 278442396 (N 278442368 (L 0x51ccd1c3034) (nl 278442395 0x1041ac71c30c6 0x61acd1c3034)) (N 278442397 (L 0x11ace163086) (nl 278443175 0x141a5e1a2534 0x194b88793806))) (N 278443236 (N 278443180 (L 0x11b899c3086) (nl 278443208 0x141b899c30a6 0xf21ac69c3442)) (N 278443237 (L 0xf11cc69c3442) (nl 278444016 0x11a599c3412 0x198f04733406))))) (N 278444919 (N 278444857 (N 278444048 (N 278444020 (L 0xf11b899c3144) (nl 278444021 0x11f05963086 0x141d859c30a6)) (N 278444049 (L 0xf11aca9c3442) (nl 278444077 0x11c559c3412 0x21a559c3412))) (N 278444862 (N 278444860 (L 0x1391a9c563250) (nl 278444861 0xf11a9e163144 0x191b8c333806)) (N 278444890 (L 0x2c1a9e192c26) (nl 278444918 0x51ccd1c3034 0x61acd1c3034)))) (N 278445818 (N 278444977 (N 278444948 (L 0x11ace163086) (nl 278444949 0x51cad1c3034 0x11c1a97193846)) (N 278444978 (L 0x51a9b1c3026) (nl 278445789 0x142a3e1a2534 0xf21aa69c3444))) (N 278446630 (N 278445819 (L 0x311a98da3814) (nl 278446629 0x142a399c3432 0xf11aaa9c3444)) (N 278447471 (nl 278446631 0x311c94da3814 0x142c359c3432) (nl 278447500 0xf21a965c3444 0x491a595c3414)))))))) (N 279153911 (N 278493639 (N 278469306 (N 278468407 (N 278467564 (N 278466725 (N 278466723 (L 0x142a395c3434) (nl 278466724 0x1094b8c50f844 0xf12a9e163144)) (N 278466754 (L 0x612b8c50f80c) (nl 278466783 0x52ccd1c3032 0x12ace163103))) (N 278467624 (N 278467566 (L 0xa91a98dc3414) (nl 278467595 0x12b899c3103 0xf22a969c3442)) (N 278468405 (L 0x192ac87a3812) (nl 278468406 0x311e15963806 0xf12b899c3142)))) (N 278469249 (N 278469246 (N 278468435 (L 0x12f05963103) (nl 278468436 0xf12a9a9c3442 0x192cc47a3812)) (N 278469247 (L 0x1211a9c563844) (nl 278469248 0xf12a9e163144 0x792a3c56380c))) (N 278469277 (N 278469250 (L 0xf11a9e163144) (nl 278469251 0x54f0d14b026 0x8c2a3d1c292c)) (N 278469279 (L 0x52ccd1c3032) (nl 278469280 0x51ccd1c3034 0x1041ac71c30c6))))) (N 278470178 (N 278469366 (N 278469309 (N 278469307 (L 0x12ace163103) (nl 278469308 0x61acd1c3034 0x11ace163086)) (N 278469337 (L 0x141a5e1a2534) (nl 278469338 0x51cad1c3034 0x1342a355c3454))) (N 278470148 (N 278469367 (L 0x51a9b1c3026) (nl 278470120 0x142a3e1a2534 0xf21ac69c3442)) (N 278470149 (L 0xf11cc69c3442) (nl 278470150 0x11a599c3412 0x141a599c3432)))) (N 278471020 (N 278470989 (N 278470207 (L 0xf21aa69c3444) (nl 278470208 0x311a98da3814 0x142a399c3432)) (N 278471018 (L 0x21a559c3412) (nl 278471019 0xf11aaa9c3444 0x311c94da3814))) (N 278492795 (N 278491955 (L 0x142c359c3432) (nl 278492794 0x196388717822 0x1c704d33083)) (N 278493635 (nl 278492796 0xf12f094d3442 0x196704717412) (nl 278493637 0xf18f0d09a544 0x12b8e133103)))))) (N 278518085 (N 278495408 (N 278493726 (N 278493696 (N 278493640 (L 0x11b8e133086) (nl 278493668 0x141b8e1330a6 0xf21ace0d3442)) (N 278493697 (L 0xf11cce0d3442) (nl 278493698 0x11a5e133412 0x141a5e133432))) (N 278494538 (N 278493755 (L 0xf21aae0d3444) (nl 278493756 0x191a9d11b814 0x142a3e133432)) (N 278494596 (L 0x11a59963130) (nl 278495378 0x191a9b11b824 0x21a55963130)))) (N 278518027 (N 278518024 (N 278517183 (L 0x191c9711b824) (nl 278517184 0x2c704cb3083 0x1a6704697412)) (N 278518025 (L 0xf14b8e11b144) (nl 278518026 0xf12b8e133142 0x19670d08e905))) (N 278518056 (N 278518028 (L 0xf11b8e133144) (nl 278518029 0x11f0d09a494 0x141d8e0b30a6)) (N 278518057 (L 0xf11ace153442) (nl 278518058 0x11c5e0b3412 0x141c5e0b3432))))) (N 279149619 (N 278518956 (N 278518116 (N 278518114 (L 0x21a5e0b3412) (nl 278518115 0xf11aae153444 0x191c9d09b814)) (N 278518898 (L 0x142c3e0b3432) (nl 278518926 0x11c598e3130 0x21a598e3130))) (N 279148865 (N 278519796 (L 0x191c9b09b824) (nl 279124298 0x1a1c9709b824 0x311f0d09a611)) (N 279148894 (L 0xf24b2d1c1344) (nl 279149615 0x11a9d1c2314 0x791a9e192318)))) (N 279151300 (N 279149676 (N 279149620 (L 0x492a3d1c2612) (nl 279149648 0x442a3e1a2632 0xf24b4d1c1342)) (N 279149677 (L 0xf14d4d1c1342) (nl 279150460 0x11acd1c2292 0x11b899c22a2))) (N 279152229 (N 279151301 (L 0xf14f0a9a1342) (nl 279152142 0x11f059a2292 0x191b8e186606)) (N 279152259 (nl 279152258 0xf24b2d1c1344 0x11a9d1c2314) (nl 279153099 0x141a9e1a2334 0x11a9b1c2324))))))) (N 279858581 (N 279178300 (N 279176531 (N 279174847 (N 279174006 (N 279154781 (L 0x11c971c2324) (nl 279174004 0x11a9b1c2324 0x791a9d1c2314)) (N 279174035 (L 0x1638c5c2185) (nl 279174064 0xf24b4d1c1342 0x12acd1c2192))) (N 279175688 (N 279175686 (L 0x12b899c21a2) (nl 279175687 0x18f059a2186 0xf14f0a9a1342)) (N 279176527 (L 0x12f059a2192) (nl 279176529 0xf14f0c361344 0x1638c3c2186)))) (N 279176618 (N 279176588 (N 279176532 (L 0x191b8e186606) (nl 279176560 0x2c1b8e186626 0xf24b4d1c1342)) (N 279176589 (L 0xf14d4d1c1342) (nl 279176590 0x11acd1c2292 0x141ace1a22b2))) (N 279177430 (N 279176647 (L 0xf24b2d1c1344) (nl 279176648 0x11a9d1c2314 0x141a9e1a2334)) (N 279177488 (L 0x11acb1c22a2) (nl 279178270 0x11a9b1c2324 0x21ac71c22a2))))) (N 279225396 (N 279225305 (N 279200978 (N 279200075 (L 0x11c971c2324) (nl 279200920 0x1c704d321a1 0x11b8e1322a2)) (N 279201036 (L 0x11ace1622a2) (nl 279224464 0x11a9e162324 0x34704cb2191))) (N 279225310 (N 279225308 (L 0x18f0d0b2186) (nl 279225309 0xf14f0d151342 0x11f0d0b2292)) (N 279225338 (L 0x141e8e0b22b2) (nl 279225366 0x11cce0e22a2 0x21ace0e22a2)))) (N 279856900 (N 279856146 (N 279831579 (L 0x11c9e0e2324) (nl 279856145 0x321f0d099611 0xf14b2d1c2344)) (N 279856896 (L 0x11c9d1c1314) (nl 279856899 0x19c70c515603 0xf14b8c5c2344))) (N 279856929 (N 279856901 (L 0x14f0d151186) (nl 279856928 0x442c3e1a1632 0xf14b4d1c2342)) (N 279857740 (nl 279856957 0x11ccd1c1292 0x21acd1c1292) (nl 279857741 0xf14f069a2342 0x11f099a1292)))))) (N 279883813 (N 279881315 (N 279860351 (N 279859509 (N 279859422 (L 0x21f059a1292) (nl 279859423 0xf1538c3c2344 0x14f0d151186)) (N 279859510 (L 0xf14b2d1c2344) (nl 279859511 0x11c9d1c1314 0x141c9e1a1334))) (N 279881285 (N 279861191 (L 0x11c9b1c1324) (nl 279862033 0x21c971c1324 0x11c9b1c1324)) (N 279881286 (L 0x19c70c30d606) (nl 279881287 0xf1638c5c22c2 0x1670d149185)))) (N 279882968 (N 279882127 (N 279881316 (L 0xf14b4d1c2342) (nl 279882126 0x12ccd1c1192 0x18f099a1186)) (N 279882128 (L 0xf14f069a2342) (nl 279882967 0x12f099a1192 0x28f059a1186))) (N 279883810 (N 279883808 (L 0x22f059a1192) (nl 279883809 0x198f0d10d606 0xf1638c3c2342)) (N 279883811 (L 0x1670d149185) (nl 279883812 0xf1538c3c2344 0x611f0d125314))))) (N 279906515 (N 279883899 (N 279883842 (N 279883840 (L 0x2c1d8e185626) (nl 279883841 0xf14b4d1c2342 0x11ccd1c1292)) (N 279883869 (L 0x141cce1a12b2) (nl 279883898 0x21acd1c1292 0xf14b2d1c2344))) (N 279884710 (N 279883900 (L 0x11c9d1c1314) (nl 279884682 0x141c9e1a1334 0x11ccb1c12a2)) (N 279884740 (L 0x21acb1c12a2) (nl 279885580 0x11c9b1c1324 0x21c971c1324)))) (N 279908230 (N 279908200 (N 279907356 (L 0x1c708d311a1) (nl 279908197 0x34704d31191 0x18f0d131186)) (N 279908201 (L 0xf14f0d0d2342) (nl 279908202 0x11f0d131292 0x141e8e1312b2))) (N 279932586 (N 279908258 (L 0x11cce1612a2) (nl 279908288 0x21ace1612a2 0x11c9e161324)) (N 279932618 (nl 279932589 0x28f0d0b1186 0x21f0d0b1292) (nl 279932676 0x21cce0e12a2 0x21c9e0e1324))))))))))

set_option maxRecDepth 200000 in
private def wTree3 : WTree := N 342249124 (N 320880155 (N 301858298 (N 299005687 (N 298297623 (N 298148559 (N 297639091 (N 297614611 (N 297541448 (N 297441365 (L 0x14b8e11b260) (nl 297464913 0x14b8e117260 0x14b8e10f260)) (N 297565833 (L 0x11a9e163260) (nl 297565835 0x194b8e10f260 0x12a9e163260))) (N 297639005 (N 297639000 (L 0x18f0d09a660) (nl 297639004 0x94b8e182364 0x11a9e163260)) (N 297639061 (nl 297639033 0x141a971c2364 0x111c171c2664) (nl 297639062 0x1011c171c2664 0x11ace163260)))) (N 297640802 (N 297639961 (N 297639120 (L 0x111c271c2664) (nl 297639121 0x11aae163260 0x142a371c2662)) (N 297640773 (nl 297639962 0x11aaa9c3460 0x14c2393c3226) (nl 297640774 0x11ca69c3460 0x14c4353c3226))) (N 297665162 (N 297640803 (L 0x611a971c2360) (nl 297664350 0x142a369c2568 0x314b8871b860)) (N 297689550 (nl 297665191 0x314d8471b860 0x314b8471b860) (nl 297689551 0x324d8469b860 0x314d8469b860))))) (N 298273119 (N 298251369 (N 298248816 (N 298172107 (L 0x14b8e117260) (nl 298246206 0x14b8e10f260 0x11a9e163260)) (N 298248845 (L 0x111c271c2664) (nl 298251368 0x11aae163260 0x11a9a5c3460))) (N 298270593 (N 298252210 (L 0x14c2987c3226) (nl 298270591 0x142a365c2668 0x194b8c50f860)) (N 298273114 (nl 298272273 0x12a9e163260 0x14f04d63260) (nl 298273118 0x311a9c563260 0x11a9e163260)))) (N 298274075 (N 298273176 (N 298273147 (L 0x5c2a35592c70) (nl 298273175 0x111c171c2664 0x1011c171c2664)) (N 298273234 (nl 298273205 0x11ace163260 0x111c271c2664) (nl 298273235 0x11aae163260 0x142a371c2662))) (N 298274888 (N 298274076 (L 0x11aaa9c3460) (nl 298274887 0x14c2399c30a6 0x11ca69c3460)) (N 298274917 (nl 298274916 0x14c4359c30a6 0x311b84dc2660) (nl 298297507 0x1432369c24e8 0x11b8e133260)))))) (N 298956126 (N 298323664 (N 298321896 (N 298299276 (N 298297624 (L 0x11aae153460) (nl 298298464 0x2c1a9711b864 0x191a9b11b860)) (N 298299305 (L 0x191c9711b860) (nl 298321895 0x191a9711b860 0xf11b8e133260))) (N 298322012 (N 298321983 (L 0x11f0d0d2660) (nl 298321984 0x11cae0d3460 0x11c1a9711b864)) (N 298322824 (nl 298322013 0x191a9b09b860 0x14323e0d24e8) (nl 298322853 0x191c9b09b860 0x191a9b09b860)))) (N 298956006 (N 298952646 (N 298323665 (L 0x1a1c9709b860) (nl 298879359 0x191c9709b860 0x14b8e10f160)) (N 298953485 (nl 298953483 0x11a9e163160 0x194b8c517860) (nl 298955165 0x12a9e163160 0x14f04d63160))) (N 298956039 (N 298956010 (L 0x491a9c563260) (nl 298956011 0x11a9e163160 0x1432971c21e4)) (N 298956068 (nl 298956067 0x111c471c2564 0x1011c471c2564) (nl 298956097 0x11ace163160 0x111c171c2564))))) (N 298980428 (N 298957808 (N 298956968 (N 298956127 (L 0x11a9e163160) (nl 298956967 0x142a371c2564 0x11aaa9c3460)) (N 298957779 (L 0x14c2399c30a6) (nl 298957780 0x11ca69c3460 0x14c4359c30a6))) (N 298980397 (N 298957809 (L 0x311a94d92c60) (nl 298980395 0x142a369c2568 0x311a9c563860)) (N 298980400 (nl 298980399 0x12a9e163160 0x11a9e163160) (nl 298980426 0x1432971c21e4 0x112c171c2564)))) (N 298982138 (N 298980457 (N 298980455 (L 0x111c471c2564) (nl 298980456 0x12ace163160 0x1011c471c2564)) (N 298981298 (nl 298980458 0x11ace163160 0x141a571c2564) (nl 298981299 0x11aca9c3460 0x141b899c30a6))) (N 299004786 (N 298982139 (L 0x21ac69c3460) (nl 298982140 0x11a571c2560 0x141a569c2568)) (N 299004846 (nl 299004788 0x12b8e133160 0x11b8e133160) (nl 299004847 0x11ace153460 0x2c1ac7117862))))))) (N 300394962 (N 299687739 (N 299029236 (N 299029176 (N 299029173 (N 299006527 (L 0x11a59963160) (nl 299006528 0x21a55963160 0x11a55963160)) (N 299029174 (L 0x18f0d09a560) (nl 299029175 0xf12b8e133160 0x12f0d0d2560))) (N 299029206 (N 299029177 (L 0xf11b8e133160) (nl 299029178 0x11f0d0d2560 0x141b8e09a4e4)) (N 299029234 (nl 299029207 0x11cce0d3460 0x11c1ac7117862) (nl 299029235 0x21ace0d3460 0x11a5b0b3160)))) (N 299663408 (N 299030076 (N 299030047 (L 0x141a5e0d2568) (nl 299030075 0x11c598e3160 0x21a598e3160)) (N 299663291 (nl 299030916 0x11a598e3160 0x21a558e3160) (nl 299663407 0x1538c3c2360 0x14b2d1c2360))) (N 299665089 (N 299664248 (L 0x141a971c2364) (nl 299665060 0x11a9b1c2360 0x11c971c2360)) (N 299687680 (nl 299687678 0x11a971c2360 0x1638c3c2360) (nl 299687738 0x1538c3c2360 0x1534d1c2360))))) (N 300370572 (N 299736458 (N 299689420 (N 299688579 (L 0x141ac71c22e2) (nl 299689419 0x11acb1c2360 0x21ac71c2360)) (N 299712127 (L 0x11ac71c2360) (nl 299736454 0x11ace162360 0x18f0d0b2360))) (N 299736515 (N 299736459 (L 0x1570d0d2360) (nl 299736487 0x141b8e0b22e2 0x11cce0e2360)) (N 300368045 (nl 299736516 0x21ace0e2360 0x11ace0e2360) (nl 300370571 0x14f0c561360 0xf1538c3c2360)))) (N 300372340 (N 300370688 (N 300370659 (L 0x1570d151360) (nl 300370660 0x14d2d1c1360 0x1041a971c2364)) (N 300371500 (nl 300370689 0x11a9b1c1360 0x141b1e1a134c) (nl 300371529 0x11c9b1c1360 0x11a9b1c1360))) (N 300394958 (N 300372341 (L 0x21c971c1360) (nl 300394957 0x11c971c1360 0x14f0c361360)) (N 300394960 (nl 300394959 0xf1638c3c2360 0x1670d149360) (nl 300394961 0xf1538c3c2360 0x14f0d149360)))))) (N 301102243 (N 300419379 (N 300395831 (N 300395018 (N 300394990 (L 0x141b1e1a134c) (nl 300394991 0x1554d1c1360 0x1041ac71c22e2)) (N 300395019 (L 0x2534d1c1360) (nl 300395020 0x11acb1c1360 0x141b4e1a12ca))) (N 300396700 (N 300395859 (L 0x11ccb1c1360) (nl 300395860 0x21acb1c1360 0x11acb1c1360)) (N 300419350 (nl 300419346 0x21ac71c1360 0x18f0d131360) (nl 300419351 0x1570d151360 0x141b8e1312e2)))) (N 300443767 (N 300443735 (N 300419407 (L 0x11cce161360) (nl 300419408 0x21ace161360 0x11ace161360)) (N 300443739 (nl 300443738 0x28f0d0b1360 0x2570d0d1360) (nl 300443740 0x11f0b0b1360 0x141d8e0b12e2))) (N 301077940 (N 300443768 (L 0x21cce0e1360) (nl 300443796 0x11cce0e1360 0x21ace0e1360)) (N 301102238 (nl 301077969 0x111c253c2c64 0x11aac363860) (nl 301102242 0x194b8e10f260 0x11a9d14b860))))) (N 301178048 (N 301175409 (N 301102300 (N 301102271 (L 0x5c2a35592c70) (nl 301102299 0x111c453c2c64 0x1011c453c2c64)) (N 301151019 (nl 301126631 0x11acc363860 0x11b8c333860) (nl 301151020 0xf11b8c333860 0x11f0d0b2a60))) (N 301175526 (N 301175496 (L 0x191a9e163260) (nl 301175525 0x111c253c2c64 0x11aac363860)) (N 301177178 (nl 301176366 0x1432353c2c64 0x11aaa9c3460) (nl 301177207 0x11ca69c3460 0x311b84b8a660)))) (N 301226827 (N 301202437 (N 301178049 (L 0x11a9a5c3460) (nl 301178890 0x14c2987c3226 0x142a355c2c64)) (N 301226797 (nl 301203279 0x491a69963860 0x142a35563864) (nl 301226826 0x491c698e3860 0x491a698e3860))) (N 301809550 (N 301809519 (L 0x142a394e3864) (nl 301809521 0x194b8e10f160 0x12a9d14b860)) (N 301833910 (nl 301809579 0x292d0718a564 0x12acc363860) (nl 301858297 0x12b8c333860 0x14f0c29ac60)))))))) (N 318781831 (N 303298210 (N 301933237 (N 301883589 (N 301882719 (N 301882688 (N 301858299 (L 0xf12b8c333860) (nl 301882686 0x12f0d0b2960 0x214b8e1821e4)) (N 301882690 (L 0x192a9e163160) (nl 301882691 0x191a9e163160 0x2c32971c21e4))) (N 301882749 (N 301882747 (L 0x111c453c2c64) (nl 301882748 0x1011c453c2c64 0x11acc363860)) (N 301882806 (nl 301882777 0x2c1a571c2564 0x111c253c2c64) (nl 301882807 0x11aac363860 0x1432353c2c64)))) (N 301884488 (N 301884429 (N 301883647 (L 0x11aca9c3460) (nl 301883648 0x11aaa9c3460 0x14c238bc312c)) (N 301884459 (nl 301884430 0x21ac69c3460 0x11a559c2c60) (nl 301884460 0x11ca69c3460 0x14c434bc312c))) (N 301908848 (N 301884489 (L 0x491a565a2660) (nl 301908036 0x142a359c2c62 0x314b8871b860)) (N 301908878 (nl 301908877 0x314d8471b860 0x314b8471b860) (nl 301933236 0x142a35963862 0x324d8469b860))))) (N 303272859 (N 302590088 (N 302589971 (N 301933238 (L 0x314d8469b860) (nl 302565578 0x142c358e3862 0x18f0d09a660)) (N 302590029 (L 0x11b8c3c2660) (nl 302590087 0x11acd1c2a60 0x11aad1c2a60))) (N 302591769 (N 302590928 (L 0x142a371c2662) (nl 302591740 0x191a9b1c2360 0x191c971c2360)) (N 302616158 (nl 302591770 0x191a971c2360 0x142a359c2c62) (nl 302640518 0x354b8471a270 0x354d8469a270)))) (N 303297310 (N 303297252 (N 303297248 (L 0x28f0d099660) (nl 303297251 0x14f0c361360 0xf11b8c3c2660)) (N 303297281 (nl 303297253 0x11f0d145660 0x141b1e1a134c) (nl 303297309 0x11ccd1c1a60 0x21acd1c1a60))) (N 303297368 (N 303297339 (L 0x11a5b1c1660) (nl 303297340 0x11cad1c1a60 0x1042a371c2662)) (N 303298180 (nl 303297369 0x191a9b1c1360 0x142a3e1a1a4a) (nl 303298209 0x191c9b1c1360 0x191a9b1c1360)))))) (N 304030720 (N 304004620 (N 303347798 (N 303299022 (N 303299020 (L 0x142a399c1c62) (nl 303299021 0x1a1c971c1360 0x191c971c1360)) (N 303322598 (L 0x142c359c1c62) (nl 303323410 0x354b88719270 0x354d84719270))) (N 304004534 (N 304004529 (L 0x364d84699270) (nl 304004533 0x7868a2a7026 0x51a9e163064)) (N 304004590 (nl 304004562 0x731e1a30e0 0x111c453c2c64) (nl 304004591 0x1011c453c2c64 0x11acc363860)))) (N 304006331 (N 304005490 (N 304004649 (L 0x111c253c2c64) (nl 304004650 0x11aac363860 0x1432353c2c64)) (N 304006302 (nl 304005491 0x11aaa9c3460 0x14c2399c30a6) (nl 304006303 0x11ca69c3460 0x14c4359c30a6))) (N 304007173 (N 304006332 (L 0x651a971c3046) (nl 304007172 0x142a359c2c62 0x11a9a5c3460)) (N 304029879 (nl 304008014 0x14a2987c3426 0x142a355c2c64) (nl 304030691 0x354b8871b070 0x354d8471b070))))) (N 318659705 (N 304055950 (N 304055079 (N 304031561 (L 0x354b8471b070) (nl 304032403 0x491a59963160 0x142a35563864)) (N 304055080 (L 0x364d8469b070) (nl 304055921 0x354d8469b070 0x491c598e3160))) (N 304081181 (N 304055951 (L 0x491a598e3160) (nl 304080339 0x142a394e3864 0x91a9b10b864)) (N 305470483 (nl 304763231 0x142a35563864 0x351a9b09a270) (nl 305494901 0x351c9b099270 0x511a59511c70)))) (N 318781711 (N 318757442 (N 318683253 (L 0x1538e117260) (nl 318757268 0x1538e10f260 0x11aae163260)) (N 318781653 (nl 318757471 0x111c271c2664 0x11aae163260) (nl 318781655 0x19c23c32b860 0x12aae163260))) (N 318781745 (N 318781740 (L 0x14a6e163260) (nl 318781744 0x194b8c50f860 0x11a9e163260)) (N 318781801 (nl 318781773 0x442a371c2662 0x111c171c2664) (nl 318781802 0x1011c171c2664 0x11ace163260))))))) (N 319489924 (N 319464665 (N 318807902 (N 318783425 (N 318782585 (N 318781860 (L 0x111c271c2664) (nl 318781861 0x11aae163260 0x1432371c2661)) (N 318782701 (L 0x11b899c3260) (nl 318782702 0x11aaa9c3460 0x14c2395c3225))) (N 318783514 (N 318783426 (L 0xf11b899c3260) (nl 318783513 0x11f05963260 0x11ca69c3460)) (N 318783543 (nl 318783542 0x14c4355c3225 0x491a65392c60) (nl 318807090 0x1432369c24e8 0x194b8871b860)))) (N 319463911 (N 318832291 (N 318807931 (L 0x194d8471b860) (nl 318832290 0x194b8471b860 0x1a4d8469b860)) (N 319463708 (nl 319390505 0x194d8469b860 0x1538e10f0e0) (nl 319463882 0x11aae1630e0 0x111c171c2564))) (N 319464603 (N 319464545 (L 0x11a9e163160) (nl 319464547 0x19c23c533860 0x12aae163160)) (N 319464636 (nl 319464632 0x14a6e163160 0x194b8c517860) (nl 319464637 0x11a9e163160 0x1432971c21e4))))) (N 319466434 (N 319465477 (N 319464723 (N 319464693 (L 0x111c471c2564) (nl 319464694 0x1011c471c2564 0x11ace163160)) (N 319464752 (L 0x111c171c2564) (nl 319464753 0x11a9e163160 0x142a371c2564))) (N 319466317 (N 319465593 (L 0x11b899c3160) (nl 319465594 0x11aaa9c3460 0x14c2399c3125)) (N 319466405 (nl 319466318 0xf11b899c3160 0x11f05963160) (nl 319466406 0x11ca69c3460 0x14c4359c3125)))) (N 319489054 (N 319489023 (N 319466435 (L 0x191a94d92c60) (nl 319489021 0x142a369c2568 0x194b8c50f860)) (N 319489026 (nl 319489025 0x12a9e163160 0x11a9e163160) (nl 319489052 0x1432971c21e4 0x112c171c2564))) (N 319489083 (N 319489081 (L 0x111c471c2564) (nl 319489082 0x12ace163160 0x1011c471c2564)) (N 319489864 (nl 319489084 0x11ace163160 0x141a571c2564) (nl 319489866 0x12b899c3160 0x11b899c3160)))))) (N 320171917 (N 319514313 (N 319490707 (N 319490704 (N 319489925 (L 0x11aca9c3460) (nl 319490703 0x141b899c3125 0x14f04d63160)) (N 319490705 (L 0xf12b899c3160) (nl 319490706 0x12f05963160 0xf11b899c3160))) (N 319490737 (N 319490708 (L 0x11f05963160) (nl 319490736 0x141b84dc24e4 0x11cc69c3460)) (N 319490765 (nl 319490764 0x141d859c3125 0x21ac69c3460) (nl 319490766 0x11a571c2560 0x141a569c2568)))) (N 319539481 (N 319515097 (N 319515092 (L 0x11a59963160) (nl 319515096 0x1c704d33160 0x11f05953460)) (N 319515153 (nl 319515125 0x442a35963862 0x11c55963160) (nl 319515154 0x21a55963160 0x11a55963160))) (N 319539486 (N 319539484 (L 0x2c704cb3160) (nl 319539485 0x21f058d3460 0x11f04ce24e0)) (N 319539514 (nl 319539513 0x442c358e3862 0x21c558e3160) (nl 319539542 0x11c558e3160 0x21a558e3160))))) (N 320198017 (N 320196306 (N 320172874 (N 320172033 (L 0x14b8c5c2360) (nl 320172034 0x14b2d1c2360 0x141a971c2364)) (N 320173715 (nl 320173686 0x11a9b1c2360 0x11c971c2360) (nl 320196304 0x11a971c2360 0x1638c5c2360))) (N 320197205 (N 320196364 (L 0x14b8c5c2360) (nl 320196365 0x1534d1c2360 0x141ac71c2361)) (N 320197988 (nl 320197984 0x11acb1c2360 0x18f059a2360) (nl 320197989 0x157069a2360 0x141b859c2361)))) (N 320879197 (N 320222377 (N 320198045 (L 0x11cc71c2360) (nl 320198046 0x21ac71c2360 0x11ac71c2360)) (N 320246766 (nl 320246765 0x11f05962360 0x21f058e2360) (nl 320879107 0x11f058e2360 0x14f0c561360))) (N 320879286 (N 320879198 (L 0xf14b8c5c2360) (nl 320879285 0x1570d151360 0x14d2d1c1360)) (N 320879315 (nl 320879314 0x1041a971c2364 0x11a9b1c1360) (nl 320880126 0x141b1e1a134c 0x11c9b1c1360))))))))) (N 339975842 (N 322368605 (N 321640419 (N 320928817 (N 320903646 (N 320903586 (N 320903583 (N 320880966 (L 0x11a9b1c1360) (nl 320880967 0x21c971c1360 0x11c971c1360)) (N 320903584 (L 0x14f0c561360) (nl 320903585 0xf1638c5c2360 0x1670d149360))) (N 320903616 (N 320903587 (L 0xf14b8c5c2360) (nl 320903588 0x14f0d149360 0x141b1e1a134c)) (N 320903644 (nl 320903617 0x1554d1c1360 0x1041ac71c2361) (nl 320903645 0x2534d1c1360 0x11acb1c1360)))) (N 320905265 (N 320904429 (N 320904424 (L 0x141b4e1a1349) (nl 320904428 0x18f099a1360 0x1570a9a1360)) (N 320904485 (nl 320904457 0x141b899c1361 0x11ccb1c1360) (nl 320904486 0x21acb1c1360 0x11acb1c1360))) (N 320905270 (N 320905268 (L 0x28f059a1360) (nl 320905269 0x257069a1360 0x11f05961360)) (N 320905298 (nl 320905297 0x141d859c1361 0x21cc71c1360) (nl 320905326 0x11cc71c1360 0x21ac71c1360))))) (N 321611709 (N 321591641 (N 320954046 (N 320929657 (L 0x11f09961360) (nl 320929658 0x21f05961360 0x11f05961360)) (N 321586566 (L 0x21f058e1360) (nl 321586595 0x111c155c2c64 0x11a9c563860))) (N 321610869 (N 321610864 (L 0x11a9a5c3460) (nl 321610868 0x194b8c50f260 0x11a9d14b860)) (N 321610925 (nl 321610897 0x2c2b8478a670 0x111c455c2c64) (nl 321610926 0x1011c455c2c64 0x11acc563860)))) (N 321614348 (N 321613391 (N 321612549 (L 0x11b899c3260) (nl 321612550 0xf11b899c3260 0x11f0594b460)) (N 321613507 (nl 321613478 0x11a9d14b860 0x111c253c2c64) (nl 321613508 0x11aac363860 0x1432353c2c64))) (N 321616030 (N 321615160 (L 0x11aaa9c3460) (nl 321615189 0x11ca69c3460 0x311b84dc2660)) (N 321616872 (nl 321616031 0x11a9a5c3460 0x14c2a87c3225) (nl 321637896 0x142a355c2c64 0x11aad153860)))))) (N 322320672 (N 321737946 (N 321664809 (N 321662285 (N 321641261 (L 0x491a69963860) (nl 321662256 0x142a35563864 0x11cad0d3860)) (N 321664779 (L 0x191a9b09b260) (nl 321664808 0x491c698e3860 0x491a698e3860))) (N 321689197 (N 321686645 (L 0x142a394e3864) (nl 321686674 0x111c253c2c64 0x11aac363860)) (N 321690039 (nl 321689198 0x11a9a5c3460 0x14c2a87c3225) (nl 321713586 0x142a355c2c64 0x491a69963860)))) (N 322318205 (N 321763206 (N 321737975 (L 0x491c698e3860) (nl 321762364 0x491a698e3860 0x91a9b10b864)) (N 322318147 (nl 322318145 0x142a35563864 0x311aac363860) (nl 322318176 0x12a9d14b860 0x112c155c2c64))) (N 322319828 (N 322318988 (L 0x12acc563860) (nl 322319827 0x12b899c3160 0x14f04d63160)) (N 322320668 (nl 322319829 0xf12b899c3160 0x12f0594b460) (nl 322320670 0x194b8e10f160 0x12a9d14b860))))) (N 322322412 (N 322320759 (N 322320729 (N 322320673 (L 0x11a9d14b860) (nl 322320701 0x442a355c2c64 0x111c453c2c64)) (N 322320730 (L 0x1011c453c2c64) (nl 322320731 0x11acc363860 0x441a555c2c64))) (N 322321571 (N 322320788 (L 0x111c253c2c64) (nl 322320789 0x11aac363860 0x1432353c2c64)) (N 322321630 (nl 322321629 0x11aca9c3460 0x11aaa9c3460) (nl 322322411 0x14c2399c3125 0x21ac69c3460)))) (N 322345119 (N 322322470 (N 322322441 (L 0x11a559c2c60) (nl 322322442 0x11ca69c3460 0x14c4359c3125)) (N 322344216 (nl 322322471 0x311a94dc2c60 0x1432359c2c61) (nl 322345061 0x18f04d33460 0x11b8c333860))) (N 322346018 (N 322345177 (L 0x11acd153860) (nl 322345178 0x11aad153860 0x143237133861)) (N 322346859 (nl 322346830 0x191a9a91b460 0x191c9691b460) (nl 322346860 0x191a9691b460 0x143235963861))))))) (N 323077688 (N 322394796 (N 322370407 (N 322369507 (N 322369450 (N 322369446 (L 0x28f04cb3460) (nl 322369449 0x14f0c29ac60 0xf11b8c333860)) (N 322369451 (L 0x11f0d0b2960) (nl 322369479 0x141a9e09ac64 0x11ccd0d3860))) (N 322369538 (N 322369508 (L 0x21acd0d3860) (nl 322369537 0x11a5b0b3860 0x11cad0d3860)) (N 322369567 (nl 322369566 0x1043237133861 0x491a594e3260) (nl 322370378 0x14323e0b2c61 0x191c9a89b460)))) (N 322393840 (N 322371219 (N 322370408 (L 0x191a9a89b460) (nl 322371218 0x1432398e3861 0x1a1c9689b460)) (N 322393835 (nl 322371220 0x191c9689b460 0x1434358e3861) (nl 322393839 0x391a9c582c64 0x191a9e163160))) (N 322393897 (N 322393868 (L 0xd4a2353a2370) (nl 322393896 0x111c453c2c64 0x1011c453c2c64)) (N 322393955 (nl 322393926 0x11acc363860 0x111c253c2c64) (nl 322393956 0x11aac363860 0x1432353c2c64))))) (N 322421709 (N 322396478 (N 322395609 (N 322394797 (L 0x11aaa9c3460) (nl 322395608 0x14c2399c3125 0x11ca69c3460)) (N 322395637 (L 0x14c4359c3125) (nl 322395638 0x491a565a2660 0x1432359c2c61))) (N 322419185 (N 322396479 (L 0x11a9a5c3460) (nl 322397320 0x14a2a87c3425 0x142a355c2c64)) (N 322420026 (nl 322419997 0x314b8871b860 0x314d8471b860) (nl 322420867 0x314b8471b860 0x311a9b11b860)))) (N 322470487 (N 322445227 (N 322444385 (L 0x142a35563864) (nl 322444386 0x324d8469b860 0x314d8469b860)) (N 322445257 (nl 322445256 0x311c9b09b860 0x311a9b09b860) (nl 322469645 0x142a394e3864 0x91a9b10b864))) (N 323076731 (N 323052458 (L 0x142a35563864) (nl 323054140 0x194b8e10e360 0x1d1a9711a270)) (N 323076847 (nl 323076818 0x11f0d0b2a60 0x194d8e08e360) (nl 323076848 0x194b8e08e360 0x14323e0b2c61)))))) (N 323810170 (N 323784098 (N 323102889 (N 323101236 (N 323078500 (L 0x1d1a9b09a270) (nl 323101120 0x1d1c9709a270 0x11b8c3c2660)) (N 323101237 (L 0x11aad1c2a60) (nl 323102077 0x1432371c2661 0x191a9b1c2360))) (N 323104601 (N 323102918 (L 0x191c971c2360) (nl 323103759 0x191a971c2360 0x191a9b1c2360)) (N 323784011 (nl 323152537 0x142a355c2c64 0x4d1a594e2270) (nl 323784012 0x21f0d0b1a60 0x11f0b099660)))) (N 323808488 (N 323784940 (N 323784099 (L 0x1a4d8e08d360) (nl 323784100 0x194d8e08d360 0x14343e0b1c61)) (N 323808400 (nl 323785780 0x1d1c9b099270 0x1e1c97099270) (nl 323808401 0xf11b8c3c2660 0x11f0d145660))) (N 323808518 (N 323808489 (L 0x11cad1c1a60) (nl 323808517 0x10432371c2661 0x191a9b1c1360)) (N 323809358 (nl 323809329 0x14323e1a1a49 0x191c9b1c1360) (nl 323810169 0x191a9b1c1360 0x1a1c971c1360))))) (N 339974945 (N 339901653 (N 323811041 (N 323811011 (L 0x191c971c1360) (nl 323811040 0x191c9b1c1360 0x191a9b1c1360)) (N 323859789 (nl 323835429 0x142a395c1c64 0x4d1a59561270) (nl 323884207 0x4d1c594e1270 0x511a59511c70))) (N 339974855 (N 339974828 (L 0x1638e10f160) (nl 339974853 0x11ace163160 0x19c23c933860)) (N 339974940 (nl 339974911 0x12aae163160 0x14a6e163160) (nl 339974944 0x194b8c917860 0x11a9e163160)))) (N 339975781 (N 339975002 (N 339974973 (L 0x443235986c70) (nl 339975001 0x111c471c24e2 0x1011c471c24e2)) (N 339975060 (nl 339975031 0x11ace163160 0x291c25992c70) (nl 339975061 0x11a9e163160 0x2c3235986c70))) (N 339975786 (N 339975783 (L 0x194b8c517860) (nl 339975785 0x12a9e163160 0x11a9e163160)) (N 339975814 (nl 339975812 0x2c3294792c70 0x112c471c2562) (nl 339975841 0x111c471c24e2 0x12ace163160)))))))) (N 341416445 (N 340707511 (N 340001883 (N 339977496 (N 339976685 (N 339976624 (N 339975843 (L 0x1011c471c24e2) (nl 339975844 0x11ace163160 0x2c1a55592c70)) (N 339976626 (L 0x12b899c3160) (nl 339976684 0x11b899c3160 0x11aca9c3460))) (N 339977465 (N 339977463 (L 0x14c2c8dc30a3) (nl 339977464 0x14f04d63160 0xf12b899c3160)) (N 339977467 (nl 339977466 0x12f05963160 0xf11b899c3160) (nl 339977468 0x11f05963160 0x2c1a94d92c70)))) (N 340000201 (N 339977525 (N 339977497 (L 0x11cc69c3460) (nl 339977524 0x14c4c4dc30a3 0x21ac69c3460)) (N 340000170 (nl 339977526 0x11a571c2560 0x141a569c2568) (nl 340000172 0x194b8c50f860 0x12a9e163160))) (N 340001071 (N 340000230 (L 0x112c471c2562) (nl 340001013 0x12ace163160 0x12b899c3160)) (N 340001853 (nl 340001852 0x12a9a9c3460 0x14f04d63160) (nl 340001854 0xf12b899c3160 0x12f05963160))))) (N 340682341 (N 340026301 (N 340026241 (N 340001912 (L 0x12c969c3460) (nl 340025460 0x192ac478ac60 0x19638871b860)) (N 340026243 (L 0x1c704d33160) (nl 340026272 0x12f05553460 0x19658471b860))) (N 340050632 (N 340050630 (L 0x19638471b860) (nl 340050631 0x2c704cb3160 0x22f054d3460)) (N 340050661 (nl 340050660 0x19670469ac60 0x1a658469b860) (nl 340682225 0x19658469b860 0x1538c9c2360)))) (N 340684744 (N 340683066 (N 340682342 (L 0x14b2d1c2360) (nl 340683064 0x2c2a359a2970 0x1638c5c2360)) (N 340683125 (nl 340683124 0x14b8c5c2360 0x1534d1c2360) (nl 340683965 0x141ac71c22e2 0x11acb1c2360))) (N 340684777 (N 340684748 (L 0x18f059a2360) (nl 340684749 0x157069a2360 0x141b859c22e2)) (N 340684806 (nl 340684805 0x11cc71c2360 0x21ac71c2360) (nl 340707453 0x11ac71c2360 0x1638c5c2360)))))) (N 341390406 (N 341389593 (N 340733524 (N 340709135 (N 340708352 (L 0x14b4d1c2360) (nl 340709133 0x12acb1c21e0 0x18f059a2360)) (N 340709164 (L 0x14f069a2360) (nl 340709193 0x12cc71c21e0 0x12ac71c21e0))) (N 340757913 (N 340757911 (L 0x12f059621e0) (nl 340757912 0x347054d2360 0x22f058e21e0)) (N 341389505 (nl 341389415 0x12f058e21e0 0x14f0c961360) (nl 341389506 0xf1538c9c2360 0x1570d151360)))) (N 341390346 (N 341389623 (N 341389594 (L 0x14d2d1c1360) (nl 341389622 0x11c2a359a2970 0x11a9b1c1360)) (N 341390344 (nl 341390343 0x5c1a5d1c194c 0x14f0c561360) (nl 341390345 0xf1638c5c2360 0x14f0d151360))) (N 341390376 (N 341390347 (L 0xf14b8c5c2360) (nl 341390348 0x1570d151360 0x442a3e191558)) (N 341390404 (nl 341390377 0x1554d1c1360 0x1041ac71c22e2) (nl 341390405 0x2534d1c1360 0x11acb1c1360))))) (N 341392086 (N 341391246 (N 341391189 (N 341391184 (L 0x141b4e1a12ca) (nl 341391188 0x18f099a1360 0x1570a9a1360)) (N 341391217 (L 0x141b899c12e2) (nl 341391245 0x11ccb1c1360 0x21acb1c1360))) (N 341392029 (N 341392025 (L 0x11acb1c1360) (nl 341392028 0x28f059a1360 0x257069a1360)) (N 341392057 (nl 341392030 0x11f05961360 0x141d859c12e2) (nl 341392058 0x21cc71c1360 0x11cc71c1360)))) (N 341415575 (N 341414734 (N 341414732 (L 0x21ac71c1360) (nl 341414733 0x14f0c561360 0xf1638c5c2360)) (N 341414792 (nl 341414763 0x1670d149360 0x14d4d1c1360) (nl 341415573 0x12acb1c11e0 0x18f099a1360))) (N 341416414 (N 341415604 (L 0x14f0a9a1360) (nl 341415633 0x12ccb1c11e0 0x12acb1c11e0)) (N 341416416 (nl 341416415 0x28f059a1360 0x24f069a1360) (nl 341416444 0x12f059611e0 0x22cc71c11e0))))))) (N 342126338 (N 342103632 (N 342097685 (N 341465193 (N 341440804 (N 341439964 (L 0x12cc71c11e0) (nl 341440803 0x12f099611e0 0x34705551360)) (N 341440805 (L 0x22f059611e0) (nl 341465192 0x12f059611e0 0x2c704cb11e0))) (N 342097624 (N 342096874 (L 0x22f058e11e0) (nl 342096903 0x111c159c2c62 0x11aac963860)) (N 342097629 (nl 342097628 0x194b8c517260 0x11a9d153860) (nl 342097657 0x2c33847924f0 0x111c455c2c61)))) (N 342100267 (N 342099309 (N 342097686 (L 0x1011c455c2c61) (nl 342098469 0x11acc563860 0x11b899c3260)) (N 342100151 (nl 342099310 0xf11b899c3260 0x11f05953460) (nl 342100238 0x11a9d153860 0x291c27192670))) (N 342101920 (N 342100268 (L 0x11aac363860) (nl 342101108 0x2c32371924f0 0x11aaa9c3460)) (N 342102790 (nl 342101949 0x11ca69c3460 0x311b84d924e0) (nl 342102791 0x11a9a5c3460 0x1433893c3223))))) (N 342124569 (N 342123695 (N 342122044 (N 342122013 (L 0x2c2a365a2670) (nl 342122015 0x194b8c50f260 0x12a9d14b860)) (N 342122073 (L 0x112c455c2c62) (nl 342122856 0x12acc563860 0x12b895c3260))) (N 342124536 (N 342123696 (L 0x14f04d63260) (nl 342123697 0xf12b895c3260 0x12f0594b460)) (N 342124540 (nl 342124538 0x194b8e10f260 0x12a9d14b860) (nl 342124541 0x11a9d14b860 0x142f0d149623)))) (N 342125439 (N 342124599 (N 342124597 (L 0x111c453c2c62) (nl 342124598 0x1011c453c2c62 0x11acc363860)) (N 342124656 (nl 342124627 0x2c1a5718a670 0x291c1718a670) (nl 342124657 0x11aac363860 0x2c2a3718a670))) (N 342126279 (N 342125497 (L 0x11aca9c3460) (nl 342125498 0x11aaa9c3460 0x14c2a8bc3223)) (N 342126309 (nl 342126280 0x21ac69c3460 0x11a559c2c60) (nl 342126310 0x11ca69c3460 0x14c4a4bc3223)))))) (N 342175087 (N 342173317 (N 342149046 (N 342148929 (N 342126339 (L 0x311b84dc2660) (nl 342148084 0x142a359c2c62 0x18f04d33460)) (N 342148987 (L 0x11b8c333860) (nl 342149045 0x11acd153860 0x11aad153860))) (N 342150727 (N 342149886 (L 0x142a37133862) (nl 342150698 0x191a9a91b460 0x191c9691b460)) (N 342172473 (nl 342150728 0x191a9691b460 0x142a35963862) (nl 342173314 0x28f04cb3460 0x14f0c29ac60)))) (N 342173406 (N 342173347 (N 342173318 (L 0xf11b8c333860) (nl 342173319 0x11f0d0b2a60 0x2c1b1e09a668)) (N 342173376 (nl 342173375 0x11ccd0d3860 0x21acd0d3860) (nl 342173405 0x11a5b0b3860 0x11cad0d3860))) (N 342174246 (N 342173434 (L 0x1042a37133862) (nl 342173435 0x191a9b09b260 0x142a3e0b2c62)) (N 342174276 (nl 342174275 0x191c9a89b460 0x191a9a89b460) (nl 342175086 0x142a398e3862 0x1a1c9689b460))))) (N 342199477 (N 342197765 (N 342197707 (N 342175088 (L 0x191c9689b460) (nl 342197703 0x142c358e3862 0x511a9c582c64)) (N 342197736 (nl 342197708 0x191a9e163260 0xbca2353a2370) (nl 342197764 0x111c453c2c62 0x1011c453c2c62))) (N 342197824 (N 342197794 (L 0x11acc363860) (nl 342197823 0x291c27186670 0x11aac363860)) (N 342198665 (nl 342198664 0x2c3237186670 0x11aaa9c3460) (nl 342199476 0x14c2a8bc3223 0x11ca69c3460)))) (N 342223865 (N 342200346 (N 342199505 (L 0x14c4a4bc3223) (nl 342199506 0x311b84b8a660 0x142a359c2c62)) (N 342201188 (nl 342200347 0x11a9a5c3460 0x1433893c3223) (nl 342223053 0x2c2a365a2670 0x314b8871b260))) (N 342225577 (N 342223894 (L 0x314d8471b260) (nl 342224735 0x314b8471b260 0x491a69963860)) (N 342248254 (nl 342248253 0x2c2a35563270 0x324d8469b260) (nl 342249095 0x314d8469b260 0x491c698e3860)))))))))) (N 383927344 (N 362708856 (N 343613226 (N 342905045 (N 342857950 (N 342831880 (N 342831821 (N 342274355 (N 342249125 (L 0x491a698e3860) (nl 342273513 0x2c2a394e3270 0x211a9b10b270)) (N 342831817 (L 0x2c2a35563270) (nl 342831819 0x194b8e10f160 0x12a9d14b860))) (N 342831850 (N 342831822 (L 0x11a9d14b860) (nl 342831848 0x731e1a3160 0x112c453c2c62)) (N 342831878 (nl 342831877 0x111c453c2c62 0x12acc363860) (nl 342831879 0x1011c453c2c62 0x11acc363860)))) (N 342856208 (N 342832721 (N 342832718 (L 0x14a25e1a2523) (nl 342832720 0x12a9a9c3460 0x11aca9c3460)) (N 342833561 (nl 342833560 0x14c2c8bc3123 0x21ac69c3460) (nl 342833562 0x11a559c2c60 0x141a559c2c62))) (N 342856268 (N 342856210 (L 0x12b8c333860) (nl 342856266 0x11b8c333860 0x12a9d153860)) (N 342857109 (nl 342856269 0x11acd153860 0x141a57133862) (nl 342857949 0x11a59963860 0x21a55963860))))) (N 342880657 (N 342880599 (N 342880596 (N 342857951 (L 0x11a55963860) (nl 342880595 0x141a55963862 0x14f0c29ac60)) (N 342880597 (L 0xf12b8c333860) (nl 342880598 0x12f0d0b2960 0xf11b8c333860))) (N 342880628 (N 342880600 (L 0x11f0d0b2960) (nl 342880626 0x442a3c4b2c70 0x12c9d0d3860)) (N 342880655 (nl 342880629 0x11ccd0d3860 0x1041a57133862) (nl 342880656 0x192acb08f160 0x21acd0d3860)))) (N 342904984 (N 342881497 (N 342880658 (L 0x11a5b0b3860) (nl 342881469 0x141a5e0b2c62 0x11c598e3860)) (N 342881499 (nl 342881498 0x21a598e3860 0x11a598e3860) (nl 342882338 0x141a598e3862 0x21a558e3860))) (N 342904989 (N 342904986 (L 0x391a9c582c70) (nl 342904988 0x192a9e163160 0x191a9e163160)) (N 342905017 (nl 342905015 0x738e187460 0x112c453c2c62) (nl 342905044 0x111c453c2c62 0x12acc363860)))))) (N 342932016 (N 342906757 (N 342905887 (N 342905075 (N 342905046 (L 0x1011c453c2c62) (nl 342905047 0x11acc363860 0x14a25e1a2523)) (N 342905104 (L 0x1c43e185560) (nl 342905105 0x11aac363860 0x732e1a3460))) (N 342905946 (N 342905888 (L 0x11aca9c3460) (nl 342905945 0x14c2c8bc3123 0x11aaa9c3460)) (N 342906728 (nl 342906727 0x14a2a8bc3423 0x21ac69c3460) (nl 342906729 0x11a559c2c60 0x141a559c2c62)))) (N 342930276 (N 342906787 (N 342906758 (L 0x11ca69c3460) (nl 342906786 0x14a4a4bc3423 0x491a565a2660)) (N 342907628 (nl 342907627 0x142a359c2c62 0x11a9a5c3460) (nl 342908469 0x14a2a87c3429 0x73847c3460))) (N 342931117 (N 342930334 (L 0x11a59963860) (nl 342931116 0x314b8871b860 0x21a55963860)) (N 342931175 (nl 342931146 0x11a55963860 0x314d8471b860) (nl 342931176 0x314b8471b860 0x142a35963862))))) (N 343587881 (N 342956405 (N 342955535 (N 342932858 (L 0x311a9b11b860) (nl 342955534 0x14a2a4717868 0x324d8469b860)) (N 342955536 (L 0x314d8469b860) (nl 342956376 0x142c358e3862 0x311c9b09b860))) (N 343565231 (N 342956406 (L 0x311a9b09b860) (nl 343563549 0x14a2a8697868 0x11a5e132c60)) (N 343587878 (nl 343587876 0x51a55962862 0x18f0d09a660) (nl 343587880 0x12f0d0aaa60 0x11f0d0b2a60)))) (N 343612267 (N 343587938 (N 343587909 (L 0x141b8e09a661) (nl 343587937 0x11c5e0b2c60 0x21a5e0b2c60)) (N 343588779 (nl 343587939 0x11a5e0b2c60 0x141a5e0b2c62) (nl 343589619 0x51a598e2862 0x61a558e2862))) (N 343612328 (N 343612269 (L 0x12b8c3c2660) (nl 343612327 0x11b8c3c2660 0x11acd1c2a60)) (N 343612386 (nl 343612385 0x141a571c2662 0x11aad1c2a60) (nl 343613168 0x142a371c2662 0x11a599c2c60))))))) (N 344345708 (N 344319548 (N 344295157 (N 343614908 (N 343614038 (N 343614008 (L 0x191a9b1c2360) (nl 343614009 0x21a559c2c60 0x11a559c2c60)) (N 343614067 (L 0x191c971c2360) (nl 343614068 0x191a971c2360 0x142a359c2c62))) (N 343640139 (N 343615750 (L 0x191a9b1c2360) (nl 343638456 0x442a355a2a70 0x354b8471a270)) (N 343663686 (nl 343662816 0x2c2a35562670 0x354d8469a270) (nl 343663687 0x4d1a594e2864 0x2c2a394e2670)))) (N 344295190 (N 344295160 (N 344295158 (L 0x28f0d099660) (nl 344295159 0x22f0d0a9a60 0x19670b08d360)) (N 344295162 (nl 344295161 0x21f0d0b1a60 0x11f0b099660) (nl 344295189 0x141d8e099661 0x21c5e0b1c60))) (N 344296031 (N 344295191 (L 0x11c5e0b1c60) (nl 344295218 0x141c5e0b1c62 0x21a5e0b1c60)) (N 344319546 (nl 344296059 0x51c598e1862 0x61a598e1862) (nl 344319547 0x14f0c361360 0xf12b8c3c2660))))) (N 344320420 (N 344319607 (N 344319551 (N 344319549 (L 0x12f0d145660) (nl 344319550 0xf11b8c3c2660 0x11f0d145660)) (N 344319579 (L 0x1342a355a2a70) (nl 344319580 0x11ccd1c1a60 0x1041a571c2662))) (N 344319637 (N 344319608 (L 0x21acd1c1a60) (nl 344319609 0x11a5b1c1660 0x141a5e1a1a4a)) (N 344319666 (nl 344319638 0x11cad1c1a60 0x1042a371c2662) (nl 344319667 0x191a9b1c1360 0x142a3e1a1a4a)))) (N 344321318 (N 344320478 (N 344320448 (L 0x11c599c1c60) (nl 344320449 0x21a599c1c60 0x11a599c1c60)) (N 344320508 (nl 344320507 0x191c9b1c1360 0x191a9b1c1360) (nl 344321289 0x142a399c1c62 0x21a559c1c60))) (N 344322160 (N 344321319 (L 0x1a1c971c1360) (nl 344321320 0x191c971c1360 0x142c359c1c62)) (N 344322190 (nl 344322189 0x191c9b1c1360 0x191a9b1c1360) (nl 344344896 0x442a395a1a70 0x354b88719270)))))) (N 361926724 (N 361900771 (N 361193490 (N 344370096 (N 344346578 (L 0x354d84719270) (nl 344346579 0x4d1a59561864 0x2c2a39561670)) (N 344370938 (L 0x364d84699270) (nl 344370939 0x4d1c594e1864 0x2c2c394e1670))) (N 361218660 (N 361194273 (L 0x14b2d1c2344) (nl 361195897 0x14b4d1c2342 0x14f069a2342)) (N 361269060 (nl 361220284 0x14b4d1c2342 0x14f069a2342) (nl 361900742 0x347054d22c2 0x14d2d1c1344)))) (N 361902337 (N 361901497 (N 361901492 (L 0x11a9b1c1344) (nl 361901496 0x14f0c561344 0x14f0d151342)) (N 361901553 (nl 361901525 0x442a3e191558 0x14d4d1c1342) (nl 361901554 0x24b4d1c1342 0x11acb1c12c2))) (N 361925881 (N 361903177 (L 0x14f0a9a1342) (nl 361903178 0x24f069a1342 0x11f059612c2)) (N 361925912 (nl 361925883 0x14f0c561344 0x1670d1492c2) (nl 361925941 0x14d4d1c1342 0x12acb1c11c2))))) (N 362635805 (N 362611416 (N 361927565 (N 361927563 (L 0x14f0a9a1342) (nl 361927564 0x28f059a1342 0x24f069a1342)) (N 361976341 (nl 361951952 0x12f059611c2 0x347055512c2) (nl 362608777 0x2c704cb11c1 0x11a9d153844))) (N 362633164 (N 362613939 (L 0x11aac363844) (nl 362614781 0x11a9a5c3444 0x5c1a555a3854)) (N 362635689 (nl 362634844 0x12a9d14b844 0x14f04d63242) (nl 362635747 0x11a9d14b844 0x11acc363844)))) (N 362661876 (N 362637458 (N 362635806 (L 0x11aac363844) (nl 362636646 0x442a355c3454 0x11aaa9c3444)) (N 362637488 (nl 362637487 0x11ca69c3444 0x311b84bc2642) (nl 362660194 0x141a969a3846 0x11aad153844))) (N 362684583 (N 362684467 (L 0x191a9691b450) (nl 362684554 0x11f0d0b2a42 0x11cad0d3844)) (N 362685424 (nl 362684584 0x191a9b09b250 0x141a9e0d3446) (nl 362686236 0x191a9a89b450 0x191c9689b450)))))))) (N 382462260 (N 364125216 (N 363391807 (N 363343029 (N 362711495 (N 362709813 (N 362708972 (L 0x191a9e163244) (nl 362708973 0x11aac363844 0x2c2a371c324a)) (N 362710625 (L 0x11aaa9c3444) (nl 362710654 0x11ca69c3444 0x311b84b8a650))) (N 363342968 (N 362712337 (L 0x11a9a5c3444) (nl 362760273 0x2c2a355c3454 0x491a594e3844)) (N 363343026 (nl 363342970 0x12a9d14b844 0x11a9d14b844) (nl 363343028 0x12acc363842 0x11acc363844)))) (N 363391744 (N 363344710 (N 363343869 (L 0x141ac718b845) (nl 363344709 0x11aca9c3442 0x21ac69c3442)) (N 363367417 (nl 363344711 0x11a559c2c42 0x141ac63a3846) (nl 363369099 0x11acd153842 0x11a55963842))) (N 363391749 (N 363391746 (L 0x14f0c29ac44) (nl 363391748 0x12f0d0b2942 0x11f0d0b2944)) (N 363391805 (nl 363391777 0x141b1e0b3446 0x11ccd0d3842) (nl 363391806 0x21acd0d3842 0x11a5b0b3842))))) (N 363417906 (N 363416196 (N 363416135 (N 363392647 (L 0x141ace0cb445) (nl 363393487 0x11a598e3842 0x21a558e3842)) (N 363416137 (L 0x192a9e163144) (nl 363416195 0x191a9e163144 0x11acc363844))) (N 363417036 (N 363416253 (L 0x141ac7187846) (nl 363416254 0x11aac363844 0x2c2a371c314c)) (N 363417876 (nl 363417094 0x11aca9c3442 0x11aaa9c3444) (nl 363417877 0x21ac69c3442 0x11a559c2c42)))) (N 363466684 (N 363418776 (N 363417935 (L 0x11ca69c3444) (nl 363417936 0x491a565a2650 0x141a969a3846)) (N 363442324 (nl 363419618 0x11a9a5c3444 0x2c2a355c3454) (nl 363444007 0x314b8471b844 0x142a3556384c))) (N 364099029 (N 363467554 (L 0x314d8469b844) (nl 363467555 0x491a594e3250 0x142a394e384c)) (N 364123476 (nl 364099087 0x11f0d0b2a42 0x11a5e0b2c42) (nl 364123534 0x11acd1c2a42 0x11aad1c2a44)))))) (N 364856045 (N 364830699 (N 364806306 (N 364149605 (N 364125217 (L 0x191a969c2348) (nl 364126899 0x142a359c2c4a 0x142a355c2c4c)) (N 364173965 (L 0x511a55542658) (nl 364174835 0x511c554c2658 0x491a598aac50))) (N 364806311 (N 364806309 (L 0x28f0d099642) (nl 364806310 0x21f0d0b1a42 0x11f0b099641)) (N 364806367 (nl 364806339 0x141e8e0b1945 0x11c5e0b1c42) (nl 364830695 0x21a5e0b1c42 0x14f0c361344)))) (N 364830816 (N 364830756 (N 364830700 (L 0x11f0d145644) (nl 364830728 0x141b1e1a1646 0x11ccd1c1a42)) (N 364830786 (nl 364830757 0x21acd1c1a42 0x11a5b1c1642) (nl 364830815 0x11cad1c1a44 0x191a9b1c1344))) (N 364832468 (N 364831656 (L 0x141a9e1a1a46) (nl 364831657 0x191a9a9c1348 0x142a399c1c4a)) (N 364833338 (nl 364832469 0x191c969c1348 0x142c359c1c4a) (nl 364833339 0x491a595a1a50 0x142a395c1c4c))))) (N 382412702 (N 382411891 (N 364881245 (N 364856857 (L 0x511a59541658) (nl 364857727 0x511c55541658 0x491a59929c50)) (N 364882087 (L 0x521c554c1658) (nl 382411890 0x491c598a9c50 0xf14b2d1c2344))) (N 382412645 (N 382412641 (L 0x491c5d1c1514) (nl 382412644 0x311e8e115514 0xf14b8c5c2344)) (N 382412673 (nl 382412646 0x14f0d151186 0x442c3e191538) (nl 382412674 0xf14b4d1c2342 0x14d4d1c1186)))) (N 382437060 (N 382414326 (N 382413485 (L 0x24b4d1c1186) (nl 382413486 0xf14f069a2342 0x14f0a9a1186)) (N 382437031 (nl 382437030 0x24f069a1186 0x19c70c30d30c) (nl 382437032 0xf1638c5c22c2 0x1670d149185))) (N 382437872 (N 382437061 (L 0xf14b4d1c2342) (nl 382437871 0x14d4d1c1186 0x18f099a1186)) (N 382438712 (nl 382437873 0xf14f069a2342 0x14f0a9a1186) (nl 382438713 0x28f059a1186 0x24f069a1186))))))) (N 383222615 (N 383147796 (N 383145993 (N 383125059 (N 383119926 (N 382463101 (L 0x1c708d311a1) (nl 383119925 0x34705551185 0xf11a9d153844)) (N 383122536 (L 0x11a9d153806) (nl 383122565 0x54d2d1c3026 0x491a5c56380c))) (N 383144311 (N 383125088 (L 0xf21a965c3444) (nl 383125089 0x491a595a3814 0x5c1a595a3834)) (N 383144313 (nl 383144312 0x791a9e163206 0xf12a9d14b844) (nl 383145152 0x312a3e16320a 0xa91a98dc3218)))) (N 383146896 (N 383146838 (N 383146834 (L 0x14f04d63203) (nl 383146837 0x194b8e10f206 0xf11a9d14b844)) (N 383146867 (nl 383146839 0x492a3c533818 0x2c1b8e18a2ac) (nl 383146895 0x5554d1c3026 0x6534d1c3026))) (N 383146954 (N 383146925 (L 0x11acc363806) (nl 383146926 0x54d2d1c3026 0x1342a355c3454)) (N 383147766 (nl 383146955 0x491a5c533818 0x141a9e1a2a26) (nl 383147795 0xf21aa69c3444 0x11a9a9c3406))))) (N 383195703 (N 383171343 (N 383148608 (N 383148606 (L 0x141a9a9a3826) (nl 383148607 0xf11aaa9c3444 0x11c969c3406)) (N 383171227 (L 0x141c969a3826) (nl 383171314 0x11b8c333806 0xf21aad0d3844))) (N 383172996 (N 383171344 (L 0x11a9d153806) (nl 383172184 0x141a9e153426 0x191a9a91b430)) (N 383195616 (nl 383195615 0x191c9691b430 0xf11b8c333844) (nl 383195702 0x11f0d0aaa05 0xf11aad153844)))) (N 383220093 (N 383197384 (N 383195704 (L 0x11c9d0d3806) (nl 383196544 0x141c9e0d3426 0x191c9a89b430)) (N 383220005 (nl 383220004 0x1a1c9689b430 0x1091a9e163244) (nl 383220092 0x191a9e163206 0x54d2d1c3026))) (N 383220933 (N 383220121 (L 0x11c2a371c324a) (nl 383220122 0x611a9e163206 0x141a9e1a2a26)) (N 383221773 (nl 383220962 0xf21aa69c3444 0x11a9a9c3406) (nl 383221774 0xf11aaa9c3444 0x11c969c3406)))))) (N 383878509 (N 383854148 (N 383854115 (N 383247033 (N 383222644 (L 0xf21a965c3444) (nl 383222645 0x491a595a3814 0x2c2a395c3434)) (N 383271393 (L 0x491a59563824) (nl 383295811 0x491c594e3824 0x511a59513838))) (N 383854118 (N 383854116 (L 0x1094b8e10f144) (nl 383854117 0xf12a9d14b844 0x192b8e10f10c)) (N 383854120 (nl 383854119 0xf11a9d14b844 0x54f0d14b026) (nl 383854146 0x2c2b8e18a1ac 0x54d4d1c3026)))) (N 383855017 (N 383854176 (N 383854149 (L 0x5554d1c3026) (nl 383854175 0x1041ac718b845 0x311a5c56380c)) (N 383854178 (nl 383854177 0x6534d1c3026 0x11acc363806) (nl 383854989 0x141ace1a2925 0xf21ac69c3442))) (N 383855858 (N 383855018 (L 0xf11cc69c3442) (nl 383855019 0x11a9a9c3406 0x141aca3a3826)) (N 383878506 (nl 383878504 0x21a969c3406 0xf14f0c29ac44) (nl 383878508 0x192b8e10f10c 0x11b8c333806))))) (N 383902926 (N 383902893 (N 383878566 (N 383878537 (L 0x141b1e133426) (nl 383878565 0xf21acd0d3842 0xf11ccd0d3842)) (N 383879407 (nl 383878567 0x11a9d153806 0x141ace14b425) (nl 383880247 0x11a59963822 0x21a55963822))) (N 383902896 (N 383902894 (L 0x198f0d09a18c) (nl 383902895 0xf12b8c333842 0x12f0d0b2903)) (N 383902898 (nl 383902897 0xf11b8c333844 0x11f0d0b2905) (nl 383902925 0x141d1e0b3426 0xf11acd153842)))) (N 383927284 (N 383903767 (N 383902927 (L 0x11c9d0d3806) (nl 383902954 0x141cce0cb425 0x21a9d0d3806)) (N 383927282 (nl 383903795 0x11c598e3822 0x21a598e3822) (nl 383927283 0x54f0c363026 0x1092a9e163144))) (N 383927287 (N 383927285 (L 0x792a3d12b814) (nl 383927286 0x1091a9e163144 0x5570d147026)) (N 383927316 (nl 383927315 0x2c331e1a21ac 0x5554d1c3026) (nl 383927343 0x1041ac7187846 0x6534d1c3026))))))))) (N 424950483 (N 404389657 (N 385317455 (N 384585847 (N 383929054 (N 383928156 (N 383927374 (N 383927345 (L 0x11acc363806) (nl 383927373 0x141ace1a2925 0x54d2d1c3026)) (N 383927402 (L 0x11c2a371c314c) (nl 383927403 0x51a9b1c3026 0x2c2a3e1a2534))) (N 383928214 (N 383928184 (L 0xf21ac69c3442) (nl 383928185 0xf11cc69c3442 0x11a9a9c3406)) (N 383928244 (nl 383928243 0xf21aa69c3444 0x11a9a9c3406) (nl 383929025 0x141a9a9a3826 0x21a969c3406)))) (N 383953444 (N 383929896 (N 383929055 (L 0xf11aaa9c3444) (nl 383929056 0x11c969c3406 0x141c969a3826)) (N 383929926 (nl 383929925 0xf21a965c3444 0x51a9b1c3026) (nl 383952632 0x2c2a395c3434 0x314b8871b824))) (N 383977832 (N 383954314 (L 0x314d8471b824) (nl 383954315 0x491a59563230 0x142a3956382c)) (N 383978675 (nl 383978674 0x324d8469b824 0x491c594e3230) (nl 384585789 0x142c394e382c 0x11b8e11a621))))) (N 384634654 (N 384610235 (N 384610178 (N 384610174 (L 0x11a5e132c22) (nl 384610177 0x18f0d09a603 0xf11f0d131a42)) (N 384610179 (L 0x11f0d0aaa05) (nl 384610207 0x141e8e0b2925 0x11c5e0b2c22))) (N 384634568 (N 384634563 (L 0x21a5e0b2c22) (nl 384634567 0xf14f0c361344 0x11b8c3c2606)) (N 384634624 (nl 384634596 0x141b1e1a2626 0xf21acd1c1a42) (nl 384634625 0xf11ccd1c1a42 0x11a9d1c2a06)))) (N 384637206 (N 384635524 (N 384634683 (L 0xf21aad1c1a44) (nl 384634684 0x11a9d1c2a06 0x141a9e1a2a26)) (N 384636336 (nl 384635525 0x191a9a9c2328 0x142a399c2c2a) (nl 384636337 0x191c969c2328 0x142c359c2c2a))) (N 384660725 (N 384637207 (L 0x491a595a2a30) (nl 384659913 0x142a395c2c2c 0x511a59542638)) (N 384685113 (nl 384661595 0x511c55542638 0x491a5992ac30) (nl 384685955 0x521c554c2638 0x491c598aac30)))))) (N 403658944 (N 385342776 (N 385341849 (N 385341844 (N 385317458 (L 0x28f0d099603) (nl 385317487 0x21f0d0a9a05 0x21c5e0b1c22)) (N 385341847 (L 0xf14b1d1c2344) (nl 385341848 0xf11b8c3c2644 0x11f0d145606))) (N 385341905 (N 385341876 (L 0x141d1e1a1626) (nl 385341877 0xf11acd1c2a42 0x11c9d1c1a06)) (N 385341935 (nl 385341934 0x21a9d1c1a06 0xf11aad1c2a44) (nl 385341936 0x11c9d1c1a06 0x141c9e1a1a26)))) (N 385368847 (N 385344458 (N 385342777 (L 0x191c9a9c1328) (nl 385343616 0x142c399c1c2a 0x1a1c969c1328)) (N 385367165 (nl 385344459 0x491c595a1a30 0x142c395c1c2c) (nl 385368005 0x511c59541638 0x521c55541638))) (N 403657987 (N 403636237 (L 0x491c59929c30) (nl 403655460 0x11a9a5c3460 0x194b8c50f260)) (N 403658103 (nl 403658074 0x11a9d14b860 0x111c253a2a70) (nl 403658104 0x11aac363860 0x1432353a2a70))))) (N 403782571 (N 403731241 (N 403682492 (N 403659756 (L 0x11aaa9c3460) (nl 403659785 0x11ca69c3460 0x311b84dc2660)) (N 403706852 (L 0x11aad153860) (nl 403706881 0x11cad0d3860 0x191a9b09b260))) (N 403733794 (N 403731270 (L 0x111c253a2a70) (nl 403733793 0x11aac363860 0x11a9a5c3460)) (N 403758182 (nl 403734635 0x1433187c342c 0x2c2a365c2668) (nl 403782542 0x491a69963860 0x491c698e3860)))) (N 404365297 (N 404365264 (N 403806960 (L 0x491a698e3860) (nl 403807802 0x211aab143264 0x14338530f864)) (N 404365268 (nl 404365266 0x194b8e10f160 0x12a9d14b860) (nl 404365269 0x11a9d14b860 0x442a355c2c64))) (N 404365327 (N 404365325 (L 0x111c453a2970) (nl 404365326 0x1011c453a2970 0x11acc363860)) (N 404367007 (nl 404366167 0x441a555c2c64 0x11aca9c3460) (nl 404367008 0x21ac69c3460 0x11a559c2c60))))))) (N 405853114 (N 404463781 (N 404438492 (N 404414075 (N 404414045 (N 404389715 (L 0x11b8c333860) (nl 404414042 0x11acd153860 0x14f0c29ac60)) (N 404414046 (L 0xf11b8c333860) (nl 404414047 0x11f0d0b2960 0x141a9e09ac64))) (N 404438431 (N 404414103 (L 0x11ccd0d3860) (nl 404414104 0x21acd0d3860 0x11a5b0b3860)) (N 404438436 (nl 404438435 0x214b8e1821e4 0x191a9e163160) (nl 404438464 0x2c32971c21e4 0x111c453a2970)))) (N 404440204 (N 404438551 (N 404438493 (L 0x1011c453a2970) (nl 404438522 0x11acc363860 0x291c171c2564)) (N 404439392 (nl 404438552 0x11aac363860 0x2c2a371c2564) (nl 404439393 0x11aaa9c3460 0x14c238bc312c))) (N 404440234 (N 404440205 (L 0x11ca69c3460) (nl 404440233 0x14c434bc312c 0x491a565a2660)) (N 404441075 (nl 404441074 0x143235986c70 0x11a9a5c3460) (nl 404441916 0x142b887c312c 0x5c8a34da2670))))) (N 405145833 (N 404488982 (N 404465463 (N 404464593 (L 0x314b8871b860) (nl 404464622 0x314d8471b860 0x314b8471b860)) (N 404466305 (L 0x311a9b11b860) (nl 404488981 0x142a35553868 0x324d8469b860))) (N 404489853 (N 404489823 (L 0x314d8469b860) (nl 404489852 0x311c9b09b860 0x311a9b09b860)) (N 405145716 (nl 405121327 0x142a394d3868 0x11f0d0b2a60) (nl 405145832 0x11b8c3c2660 0x11aad1c2a60)))) (N 405828607 (N 405147514 (N 405146673 (L 0x143237186670) (nl 405147485 0x191a9b1c2360 0x191c971c2360)) (N 405149197 (nl 405148355 0x191a971c2360 0x191a9b1c2360) (nl 405197133 0x142a355a2a70 0x4d1a594e2270))) (N 405852997 (N 405828608 (L 0x21f0d0b1a60) (nl 405852996 0x11f0b099660 0xf11b8c3c2660)) (N 405853085 (nl 405853084 0x11f0d145660 0x11cad1c1a60) (nl 405853113 0x1043237186670 0x191a9b1c1360)))))) (N 407318976 (N 406560395 (N 405855636 (N 405854765 (N 405853925 (L 0x142a3e1a1554) (nl 405853954 0x191c9b1c1360 0x191a9b1c1360)) (N 405854766 (L 0x1a1c971c1360) (nl 405855607 0x191c971c1360 0x191c9b1c1360))) (N 405904385 (N 405855637 (L 0x191a9b1c1360) (nl 405880025 0x142a395a1a70 0x4d1a59561270)) (N 406560365 (nl 406560278 0x4d1c594e1270 0x1d1a9e163064) (nl 406560394 0x291c253c2c64 0x11aac363860)))) (N 406587306 (N 406562076 (N 406561235 (L 0x2c32353c2c64) (nl 406562047 0x11aaa9c3460 0x11ca69c3460)) (N 406562918 (nl 406562917 0x351b84b8b04c 0x11a9a5c3460) (nl 406563759 0x1433887c30ac 0x2c2a355c2c64))) (N 406611695 (N 406588148 (L 0x491a59963160) (nl 406611666 0x142a35553868 0x491c598e3160)) (N 406636084 (nl 406611696 0x491a598e3160 0x142a394d3868) (nl 406636926 0x211a9b10b864 0x2c2a35563864))))) (N 424925251 (N 424877314 (N 424876413 (N 408026228 (L 0x4d1a598e2170) (nl 408050646 0x4d1c598e1170 0x511a59511c70)) (N 424876444 (nl 424876415 0x194b8e10f160 0x12a9d14b860) (nl 424876473 0x112c453a2970 0x12acc363860))) (N 424925191 (N 424900804 (L 0x12a9a9c3460) (nl 424900862 0x12b8c333860 0x12a9d153860)) (N 424925193 (nl 424925192 0x14f0c29ac60 0xf12b8c333860) (nl 424925222 0x12f0d0b2960 0x12c9d0d3860)))) (N 424949640 (N 424949584 (N 424949580 (L 0x192acb08f160) (nl 424949582 0x214b8e1821e2 0x192a9e163160)) (N 424949611 (nl 424949585 0x191a9e163160 0x731e1a3160) (nl 424949613 0x112c453a2970 0x111c453a2970))) (N 424949643 (N 424949641 (L 0x12acc363860) (nl 424949642 0x1011c453a2970 0x11acc363860)) (N 424949700 (nl 424949671 0x2ca25e1a2523 0x1c43e185560) (nl 424949701 0x11aac363860 0xaaae1a3160)))))))) (N 428537377 (N 426364262 (N 425656981 (N 424975712 (N 424951325 (N 424950542 (N 424950484 (L 0x11aca9c3460) (nl 424950541 0x141b48bc342a 0x11aaa9c3460)) (N 424951323 (L 0x14a238bc342a) (nl 424951324 0x21ac69c3460 0x11a559c2c60))) (N 424951382 (N 424951353 (L 0x2c1a569c2568) (nl 424951354 0x11ca69c3460 0x14a434bc342a)) (N 424974872 (nl 424951383 0x491a565a2660 0x143235986c70) (nl 424974930 0x11a59963860 0x314b8871b860)))) (N 425000132 (N 424975771 (N 424975713 (L 0x21a55963860) (nl 424975742 0x11a55963860 0x314d8471b860)) (N 425000130 (nl 424975772 0x314b8471b860 0x143235947868) (nl 425000131 0x324d8469b860 0x314d8469b860))) (N 425656863 (N 425632472 (L 0x1434358c7868) (nl 425632474 0x18f0d09a660 0x12f0d0aaa60)) (N 425656923 (nl 425656865 0x12b8c3c2660 0x11b8c3c2660) (nl 425656924 0x11acd1c2a60 0x2c1ac71c22e2))))) (N 426339755 (N 425658634 (N 425657822 (N 425656982 (L 0x11aad1c2a60) (nl 425657764 0x143237186670 0x11a599c2c60)) (N 425658604 (L 0x191a9b1c2360) (nl 425658605 0x21a559c2c60 0x11a559c2c60))) (N 425683052 (N 425658663 (L 0x191c971c2360) (nl 425658664 0x191a971c2360 0x142a359a2970)) (N 426339753 (nl 425707412 0x354b8471a270 0x354d8469a270) (nl 426339754 0x28f0d099660 0x22f0d0a9a60)))) (N 426364175 (N 426364144 (N 426364142 (L 0x19670b08d360) (nl 426364143 0x14f0c361360 0xf12b8c3c2660)) (N 426364146 (nl 426364145 0x12f0d145660 0xf11b8c3c2660) (nl 426364147 0x11f0d145660 0x1342a355a2a70))) (N 426364204 (N 426364176 (L 0x11ccd1c1a60) (nl 426364203 0x11c1ac71c22e2 0x21acd1c1a60)) (N 426364233 (nl 426364205 0x11a5b1c1660 0x141a5e1a1652) (nl 426364234 0x11cad1c1a60 0x1043237186670)))))) (N 427072385 (N 426390304 (N 426365103 (N 426365044 (N 426364263 (L 0x191a9b1c1360) (nl 426365016 0x142a3e1a1652 0x11c599c1c60)) (N 426365045 (L 0x21a599c1c60) (nl 426365074 0x11a599c1c60 0x191c9b1c1360))) (N 426365914 (N 426365104 (L 0x191a9b1c1360) (nl 426365885 0x142a399a1970 0x21a559c1c60)) (N 426365916 (nl 426365915 0x1a1c971c1360 0x191c971c1360) (nl 426389492 0x142c359a1970 0x354b88719270)))) (N 427071485 (N 427071427 (N 426414692 (L 0x354d84719270) (nl 427071425 0x364d84699270 0x1d2a9e163062)) (N 427071456 (nl 427071428 0x1d1a9e163062 0x731e1a30e0) (nl 427071484 0x291c453c2c62 0x1191c453c2c62))) (N 427071543 (N 427071486 (L 0x11acc363860) (nl 427071514 0x44a2547a2570 0x1943e1a14e0)) (N 427072326 (nl 427071544 0x11aac363860 0xb2ae1a30e0) (nl 427072384 0x11aca9c3460 0x11aaa9c3460))))) (N 427098455 (N 427074066 (N 427073196 (N 427073166 (L 0x14a238bc342a) (nl 427073167 0x21ac69c3460 0x11a559c2c60)) (N 427073225 (nl 427073197 0x11ca69c3460 0x14a434bc342a) (nl 427073226 0x4d1a565a304c 0x143235986c70))) (N 427096773 (N 427074067 (L 0x11a9a5c3460) (nl 427074908 0x14a2a87a30b8 0xaa355c3460)) (N 427097614 (nl 427097585 0x354b8871b070 0x354d8471b070) (nl 427097615 0x354b8471b070 0x143235947868)))) (N 427122845 (N 427121974 (N 427099297 (L 0x491a59963160) (nl 427121973 0x142a35553868 0x364d8469b070)) (N 427122815 (nl 427121975 0x354d8469b070 0x1434358c7868) (nl 427122844 0x491c598e3160 0x491a598e3160))) (N 427804895 (N 427147233 (L 0x142a394d3868) (nl 427148075 0x91a9a523870 0x142a35563870)) (N 427830125 (nl 427829255 0x354b8471a270 0x354d8469a270) (nl 427855356 0x351a9b09a270 0x142a35562c70))))))) (N 468093782 (N 447586057 (N 446875382 (N 446850902 (N 446168072 (N 428561795 (L 0x351c9b099270) (nl 428561796 0x91a9a521c70 0x142a39561c70)) (N 446168130 (L 0x11a9d1c2a44) (nl 446169812 0x11aad1c2a44 0x191a971c2344))) (N 446875296 (N 446875291 (L 0x28f0d099544) (nl 446875295 0x14f0c361344 0x11f0d145644)) (N 446875352 (nl 446875324 0x141b1e1a134c 0x11c9d1c1a44) (nl 446875353 0x21a9d1c1a44 0x11a5b1c1544)))) (N 447582692 (N 446876252 (N 446875411 (L 0x11cad1c1a44) (nl 446875412 0x191a9b1c1344 0x142a3e1a1652)) (N 447582576 (nl 446877064 0x191a9b1c1344 0x191c971c1344) (nl 447582634 0x51b8c3c304c 0x11acc363844))) (N 447584345 (N 447582693 (L 0x11aac363844) (nl 447583533 0x14323718784c 0x11aaa9c3444)) (N 447584375 (nl 447584374 0x11ca69c3444 0x1d1a971c3046) (nl 447585215 0x142a359a3852 0x11a9a5c3444))))) (N 467386445 (N 447659224 (N 447633123 (N 447608763 (L 0x142a355a3854) (nl 447610446 0x211a96923846 0x142a35553458)) (N 447633993 (L 0x211c968a3846) (nl 447633994 0x491a598e3150 0x142a394d3458))) (N 449072944 (N 448341274 (L 0x142a35563858) (nl 449048526 0x5c2a8696258 0x5c4a8695258)) (N 467386443 (nl 467386440 0x219298741645 0xf14b1d1c2344) (nl 467386444 0xf11b8c3c2644 0x11f0d14530c)))) (N 467387372 (N 467386501 (N 467386472 (L 0x141d1e1a132c) (nl 467386473 0xf11a9d1c2a44 0x11c5d1c1514)) (N 467386531 (nl 467386530 0x21a5d1c1514 0xf11aad1c2a44) (nl 467386532 0x214d8e1811a6 0x142c3e1a1632))) (N 468093724 (N 467388212 (L 0x191c9b1c1324) (nl 468093721 0x1a1c971c1324 0x54f0c363026)) (N 468093726 (nl 468093725 0xf51b8c3c304c 0x51f0d14702c) (nl 468093754 0x185b1e1a3086 0x51ccd1c3034)))))) (N 488604875 (N 468096364 (N 468094653 (N 468093813 (N 468093783 (L 0x61acd1c3034) (nl 468093812 0x191acc363806 0x51cad1c3034)) (N 468093841 (L 0x104323718784c) (nl 468093842 0x1d1a9b1c3026 0x14323e1a28ac))) (N 468095493 (N 468094682 (L 0xf21aa69c3444) (nl 468094683 0x191a9a9c3406 0x142a399a3832)) (N 468095495 (nl 468095494 0xf11aaa9c3444 0x191c969c3406) (nl 468096335 0x142c359a3832 0xf21a965c3444)))) (N 468145113 (N 468119883 (N 468096365 (L 0x1d1a9b1c3026) (nl 468119071 0x142a395a3834 0x211a9a923826)) (N 468120754 (nl 468120753 0x211c96923826 0x491a59963130) (nl 468144271 0x142a39553438 0x221c968a3826))) (N 468169532 (N 468145114 (L 0x491c598e3130) (nl 468169531 0x142c394d3438 0x91a9a523838)) (N 468852394 (nl 468828034 0x142a39563838 0x5c2a8716238) (nl 468876812 0x5c4a8696238 0x219298742625))))) (N 488631061 (N 488606643 (N 488604961 (N 488604903 (L 0x731e1a30e0) (nl 488604931 0x1945e1a14e0 0x2925e1a14e0)) (N 488605831 (nl 488604991 0x1943e1a14e0 0xb2ae1a30e0) (nl 488605832 0x11aaa9c3460 0x14323a9c3429))) (N 488607513 (N 488606644 (L 0x11ca69c3460) (nl 488606673 0x1434369c3429 0x143235986c70)) (N 488630220 (nl 488608355 0x11a9a5c3460 0xaa355c3460) (nl 488631032 0x91aaa913868 0x91ca6913868)))) (N 488656292 (N 488655420 (N 488631902 (L 0x1c235917860) (nl 488632744 0x491a59963160 0x142a35553868)) (N 488656262 (nl 488655421 0xf91aaa913868 0x111c24ab3858) (nl 488656291 0x491c598e3160 0x491a598e3160))) (N 489388803 (N 488680680 (L 0x142a394d3868) (nl 489363572 0x91a9a523870 0x4d1a598e2862)) (N 490095243 (nl 490070824 0x142a35562c70 0x4d1c598e1862) (nl 510606391 0x142a39561c70 0x391a9a54134c))))))))))

set_option maxRecDepth 200000 in
private def m1MetaTree : MTree := MTree.n 279908289 1 (MTree.n 258715117 1 (MTree.n 238204781 10 (MTree.n 197963772 10 (MTree.n 180281747 18 (MTree.n 179574495 18 (ml 179550947 18) (ml 180257387 18)) (MTree.n 197256520 10 (ml 197232972 10) (ml 197939412 10))) (MTree.n 218401754 10 (MTree.n 217694502 10 (ml 217670954 10) (ml 218377394 10)) (MTree.n 238203969 10 (ml 238180421 10) (MTree.e)))) (MTree.n 257984289 1 (MTree.n 256644576 1 (MTree.n 238887673 10 (ml 238886861 10) (ml 238911221 10)) (MTree.n 257278690 1 (ml 256668124 1) (ml 257302238 1))) (MTree.n 258667181 1 (MTree.n 258008649 1 (ml 258007837 1) (ml 258644474 1)) (MTree.n 258714277 1 (ml 258691569 1) (MTree.e))))) (MTree.n 278494597 1 (MTree.n 259421529 1 (MTree.n 259374433 1 (MTree.n 259350914 1 (ml 258715929 1) (ml 259373621 1)) (MTree.n 259398009 1 (ml 259397169 1) (ml 259398821 1))) (MTree.n 277179244 1 (MTree.n 259423209 1 (ml 259422369 1) (ml 277154884 1)) (MTree.n 277813358 1 (ml 277788998 1) (MTree.e)))) (MTree.n 279201877 1 (MTree.n 279177489 1 (MTree.n 278518957 1 (ml 278495409 1) (ml 279154782 1)) (MTree.n 279201037 1 (ml 279178301 1) (MTree.e))) (MTree.n 279227077 1 (MTree.n 279225397 1 (ml 279202689 1) (ml 279226237 1)) (MTree.n 279884741 1 (ml 279862034 1) (MTree.e)))))) (MTree.n 405173586 18 (MTree.n 343638457 18 (MTree.n 305494902 26 (MTree.n 304739684 26 (MTree.n 279909969 1 (ml 279909129 1) (ml 279933517 1)) (MTree.n 304788462 26 (ml 304763232 26) (ml 305470484 26))) (MTree.n 323835430 18 (MTree.n 323152538 18 (ml 323128990 18) (ml 323177768 18)) (MTree.n 323884208 18 (ml 323859790 18) (MTree.e)))) (MTree.n 363442325 9 (MTree.n 362736726 9 (MTree.n 344344897 18 (ml 343662817 18) (ml 344345709 18)) (MTree.n 362785504 9 (ml 362760274 9) (MTree.e))) (MTree.n 383295812 9 (MTree.n 383247034 9 (ml 363466685 9) (ml 383271394 9)) (MTree.n 383953445 9 (ml 383952633 9) (MTree.e))))) (MTree.n 446218561 17 (MTree.n 426389493 18 (MTree.n 407344207 26 (MTree.n 405880026 18 (ml 405197134 18) (ml 405904386 18)) (MTree.n 425683053 18 (ml 408050647 26) (ml 425707413 18))) (MTree.n 428537378 26 (MTree.n 427806578 26 (ml 426390305 18) (ml 427830126 26)) (MTree.n 446194201 17 (ml 446169813 17) (MTree.e)))) (MTree.n 467411761 17 (MTree.n 446901453 17 (MTree.n 446877065 17 (ml 446876253 17) (ml 446900641 17)) (MTree.n 467387373 17 (ml 446925841 17) (MTree.e))) (MTree.n 490070825 90 (MTree.n 489340025 90 (ml 467412601 17) (ml 489363573 90)) (MTree.n 510581973 89 (ml 509874721 89) (MTree.e))))))

set_option maxRecDepth 200000 in
private def wTreeM1 : WTree := N 2799082894 (N 2587151174 (N 2382047817 (N 1979637722 (N 1802817475 (N 1795744956 (N 1795509479 (N 1795509473 (nl 1795509472 0x142a35562c64 0x2c2a35552570) (N 1795509475 (L 0x2c2a35552670) (nl 1795509476 0x742a35552570 0x142a35562a64))) (N 1795744952 (nl 1795744950 0x2c2a35562370 0x142a394e2c64) (N 1795744953 (L 0x2c2a394d2570) (nl 1795744955 0x2c2a394d2670 0x742a394d2570)))) (N 1802573875 (N 1802573870 (nl 1795744959 0x142a394e2a64 0x2c2a394e2370) (N 1802573872 (L 0x142a39561c64) (nl 1802573873 0x2c2a39551570 0x2c2a39551670))) (N 1802817470 (N 1802573876 (L 0x742a39551570) (nl 1802573879 0x142a39561a64 0x2c2a39561370)) (N 1802817472 (L 0x142c394e1c64) (nl 1802817473 0x2c2c394d1570 0x2c2c394d1670))))) (N 1972565203 (N 1972329723 (N 1802817479 (nl 1802817476 0x742c394d1570 0x142c394e1a64) (N 1972329721 (L 0x2c2c394e1370) (nl 1972329722 0x2c2a35562c64 0x142a35552570))) (N 1972329729 (N 1972329727 (L 0x142a35552670) (nl 1972329728 0x742a35562964 0x2c2a35562a64)) (N 1972565201 (L 0x142a35562370) (nl 1972565202 0x2c2a394e2c64 0x142a394d2570)))) (N 1979394122 (N 1972565208 (nl 1972565207 0x142a394d2670 0x742a394e2964) (N 1972565209 (L 0x2c2a394e2a64) (nl 1979394121 0x142a394e2370 0x2c2a39561c64))) (N 1979394128 (N 1979394123 (L 0x142a39551570) (nl 1979394127 0x142a39551670 0x742a39561964)) (N 1979394129 (L 0x2c2a39561a64) (nl 1979637721 0x142a39561370 0x2c2c394e1c64)))))) (N 2183773949 (N 2176945021 (N 2176709541 (N 1979637727 (nl 1979637723 0x142c394d1570 0x142c394d1670) (N 1979637728 (L 0x742c394e1964) (nl 1979637729 0x2c2c394e1a64 0x142c394e1370))) (N 2176709547 (N 2176709542 (L 0x2c1a9711ac64) (nl 2176709543 0x142a35552570 0x142a35552670)) (N 2176709548 (L 0x8c2a35562964) (nl 2176709549 0xa41a55552968 0x142a35562370)))) (N 2176945029 (N 2176945023 (nl 2176945022 0x2c1a9b09ac64 0x142a394d2570) (N 2176945027 (L 0x142a394d2670) (nl 2176945028 0x8c2a394e2964 0xa41a594d2968))) (N 2183773943 (N 2183773941 (L 0x142a394e2370) (nl 2183773942 0x2c1a9b119c64 0x142a39551570)) (N 2183773947 (L 0x142a39551670) (nl 2183773948 0x8c2a39561964 0xa41a59551968))))) (N 2381804218 (N 2184017548 (N 2184017542 (nl 2184017541 0x142a39561370 0x2c1c9b099c64) (N 2184017543 (L 0x142c394d1570) (nl 2184017547 0x142c394d1670 0x8c2c394e1964))) (N 2381804212 (N 2184017549 (L 0xa41c594d1968) (nl 2381804211 0x142c394e1370 0x142a3594a4f0)) (N 2381804213 (L 0x142a3594a570) (nl 2381804217 0x142a3594a670 0x741a9691a968)))) (N 2382039697 (N 2382039691 (nl 2381804219 0x741a9691aa68 0x143235362370) (N 2382039692 (L 0x142a398ca4f0) (nl 2382039693 0x142a398ca570 0x142a398ca670))) (N 2382047811 (N 2382039698 (L 0x741a9a89a968) (nl 2382039699 0x741a9a89aa68 0x1432392e2370)) (N 2382047812 (L 0x142c358ca4f0) (nl 2382047813 0x142c358ca570 0x142c358ca670))))))) (N 2573022388 (N 2566445764 (N 2388876732 (N 2388868613 (N 2382047819 (nl 2382047818 0x741c9689a968 0x741c9689aa68) (N 2388868611 (L 0x1434352e2370) (nl 2388868612 0x142a399494f0 0x142a39949570))) (N 2388868618 (nl 2388868617 0x142a39949670 0x741a9a919968) (N 2388868619 (L 0x741a9a919a68) (nl 2388876731 0x143239361370 0x142c359494f0)))) (N 2389112211 (N 2388876737 (nl 2388876733 0x142c35949570 0x142c35949670) (N 2388876738 (L 0x741c96919968) (nl 2388876739 0x741c96919a68 0x143435361370))) (N 2389112217 (N 2389112212 (L 0x142c398c94f0) (nl 2389112213 0x142c398c9570 0x142c398c9670)) (N 2389112218 (L 0x741c9a899968) (nl 2389112219 0x741c9a899a68 0x1434392e1370))))) (N 2566681249 (N 2566445769 (N 2566445766 (nl 2566445765 0x742a35563258 0x142a35563252) (N 2566445767 (L 0x142a35563254) (nl 2566445768 0x2c2a35563252 0x2c2a35563254))) (N 2566681246 (N 2566681244 (L 0x5c1a5594b454) (nl 2566681245 0x742a394e3258 0x142a394e3252)) (N 2566681247 (L 0x142a394e3254) (nl 2566681248 0x2c2a394e3252 0x2c2a394e3254)))) (N 2572786908 (N 2572786905 (nl 2572786904 0x5c1a598cb454 0x741a9711b258) (N 2572786906 (L 0x142a35563252) (nl 2572786907 0x142a35563254 0x442a35563252))) (N 2573022385 (N 2572786909 (L 0x5c1a55553452) (nl 2573022384 0x442a35563254 0x741a9b09b258)) (N 2573022386 (L 0x142a394e3252) (nl 2573022387 0x142a394e3254 0x442a394e3252)))))) (N 2586444746 (N 2580078377 (N 2579842897 (N 2579842894 (nl 2573022389 0x5c1a594d3452 0x442a394e3254) (N 2579842895 (L 0x14c23591b0d1) (nl 2579842896 0x142a35963152 0x142a35963154))) (N 2580078374 (N 2579842898 (L 0x2c1a9691b452) (nl 2579842899 0x2c1a9691b454 0x441a94d53454)) (N 2580078375 (L 0x14c23989b0d1) (nl 2580078376 0x142a398e3152 0x142a398e3154)))) (N 2580086496 (N 2580078379 (nl 2580078378 0x2c1a9a89b452 0x2c1a9a89b454) (N 2580086494 (L 0x441a98cd3454) (nl 2580086495 0x14c43589b0d1 0x142c358e3152))) (N 2580086499 (N 2580086497 (L 0x142c358e3154) (nl 2580086498 0x2c1c9689b452 0x2c1c9689b454)) (N 2586444744 (L 0x441c94cd3454) (nl 2586444745 0x742a355a2a58 0x8c2a355a2a58))))) (N 2586915695 (N 2586671815 (N 2586444748 (nl 2586444747 0xa41a555a2a58 0x2c2a355a2a52) (N 2586444749 (L 0x2c2a355a2a54) (nl 2586671814 0x442a355a2a54 0x2c2a359a2951))) (N 2586671818 (N 2586671816 (L 0x141a969a2352) (nl 2586671817 0x141a969a2354 0x2c2a359a2952)) (N 2586671819 (L 0x2c2a359a2954) (nl 2586915694 0x441a94da2a54 0x651a9711a258)))) (N 2587142774 (N 2586915697 (nl 2586915696 0x7d1a94d62258 0x951a55562258) (N 2586915698 (L 0x1d1a9691a452) (nl 2586915699 0x1d1a9691a454 0x351a94d62254))) (N 2587142777 (N 2587142775 (L 0x741a9d09aa58) (nl 2587142776 0x141a9d0d2352 0x141a9d0d2354)) (N 2587142778 (L 0x2c1a9d09aa52) (nl 2587142779 0x2c1a9d09aa54 0x442a3c4b2c54)))))))) (N 2778133587 (N 2593988215 (N 2593736217 (N 2587159298 (N 2587151179 (N 2587151176 (nl 2587151175 0x651a9b09a258 0x7d1a98ce2258) (N 2587151177 (L 0x951a594e2258) (nl 2587151178 0x1d1a9a89a452 0x1d1a9a89a454))) (N 2587159295 (nl 2587159294 0x351a98ce2254 0x651c9709a258) (N 2587159296 (L 0x7d1c94ce2258) (nl 2587159297 0x951c554e2258 0x1d1c9689a452)))) (N 2593509147 (N 2593509144 (nl 2587159299 0x1d1c9689a454 0x351c94ce2254) (N 2593509145 (L 0x742a395a1a58) (nl 2593509146 0x8c2a395a1a58 0xa41a595a1a58))) (N 2593736214 (N 2593509148 (L 0x2c2a395a1a52) (nl 2593509149 0x2c2a395a1a54 0x442a395a1a54)) (N 2593736215 (L 0x2c2a399a1951) (nl 2593736216 0x141a9a9a1352 0x141a9a9a1354))))) (N 2593971696 (N 2593744336 (N 2593736219 (nl 2593736218 0x2c2a399a1952 0x2c2a399a1954) (N 2593744334 (L 0x441a98da1a54) (nl 2593744335 0x2c2c359a1951 0x141c969a1352))) (N 2593744339 (N 2593744337 (L 0x141c969a1354) (nl 2593744338 0x2c2c359a1952 0x2c2c359a1954)) (N 2593971694 (L 0x441c94da1a54) (nl 2593971695 0x741a9d119a58 0x141a9d151352)))) (N 2593980095 (N 2593971698 (nl 2593971697 0x141a9d151354 0x2c1a9d119a52) (N 2593971699 (L 0x2c1a9d119a54) (nl 2593980094 0x442a3c531c54 0x651a9b119258))) (N 2593980098 (N 2593980096 (L 0x7d1a98d61258) (nl 2593980097 0x951a59561258 0x1d1a9a919452)) (N 2593980099 (L 0x1d1a9a919454) (nl 2593988214 0x351a98d61254 0x651c97119258)))))) (N 2594232099 (N 2594223694 (N 2594215294 (N 2593988217 (nl 2593988216 0x7d1c94d61258 0x951c55561258) (N 2593988218 (L 0x1d1c96919452) (nl 2593988219 0x1d1c96919454 0x351c94d61254))) (N 2594215297 (N 2594215295 (L 0x741c9d099a58) (nl 2594215296 0x141c9d0d1352 0x141c9d0d1354)) (N 2594215298 (L 0x2c1c9d099a52) (nl 2594215299 0x2c1c9d099a54 0x442c3c4b1c54)))) (N 2594223699 (N 2594223696 (nl 2594223695 0x651c9b099258 0x7d1c98ce1258) (N 2594223697 (L 0x951c594e1258) (nl 2594223698 0x1d1c9a899452 0x1d1c9a899454))) (N 2594232096 (N 2594232094 (L 0x351c98ce1254) (nl 2594232095 0x661c97099258 0x7e1c94ce1258)) (N 2594232097 (L 0x961c554e1258) (nl 2594232098 0x1e1c96899452 0x1e1c96899454))))) (N 2771792448 (N 2771548848 (N 2771548845 (nl 2771548844 0x361c94ce1254 0x742a39563238) (N 2771548846 (L 0x142a39563232) (nl 2771548847 0x142a39563234 0x2c2a39563232))) (N 2771792445 (N 2771548849 (L 0x2c2a39563234) (nl 2771792444 0x5c1a5994b434 0x742c394e3238)) (N 2771792446 (L 0x142c394e3232) (nl 2771792447 0x142c394e3234 0x2c2c394e3232)))) (N 2777889987 (N 2777889984 (nl 2771792449 0x2c2c394e3234 0x5c1c598cb434) (N 2777889985 (L 0x741a9b11b238) (nl 2777889986 0x142a39563232 0x142a39563234))) (N 2778133584 (N 2777889988 (L 0x442a39563232) (nl 2777889989 0x5c1a59553432 0x442a39563234)) (N 2778133585 (L 0x741c9b09b238) (nl 2778133586 0x142c394e3232 0x142c394e3234))))))) (N 2792010378 (N 2791547824 (N 2784954095 (N 2784945976 (N 2778133589 (nl 2778133588 0x442c394e3232 0x5c1c594d3432) (N 2784945974 (L 0x442c394e3234) (nl 2784945975 0x14c23991b0b1 0x142a39963132))) (N 2784945978 (nl 2784945977 0x142a39963134 0x2c1a9a91b432) (N 2784945979 (L 0x2c1a9a91b434) (nl 2784954094 0x441a98d53434 0x14c43591b0b1)))) (N 2785189574 (N 2784954097 (nl 2784954096 0x142c35963132 0x142c35963134) (N 2784954098 (L 0x2c1c9691b432) (nl 2784954099 0x2c1c9691b434 0x441c94d53434))) (N 2785189577 (N 2785189575 (L 0x14c43989b0b1) (nl 2785189576 0x142c398e3132 0x142c398e3134)) (N 2785189578 (L 0x2c1c9a89b432) (nl 2785189579 0x2c1c9a89b434 0x441c98cd3434))))) (N 2791774899 (N 2791547829 (N 2791547826 (nl 2791547825 0x742a395a2a38 0x8c2a395a2a38) (N 2791547827 (L 0xa41a595a2a38) (nl 2791547828 0x2c2a395a2a32 0x2c2a395a2a34))) (N 2791774896 (N 2791774894 (L 0x442a395a2a34) (nl 2791774895 0x2c2a399a2931 0x141a9a9a2332)) (N 2791774897 (L 0x141a9a9a2334) (nl 2791774898 0x2c2a399a2932 0x2c2a399a2934)))) (N 2791783018 (N 2791783015 (nl 2791783014 0x441a98da2a34 0x2c2c359a2931) (N 2791783016 (L 0x141c969a2332) (nl 2791783017 0x141c969a2334 0x2c2c359a2932))) (N 2792010375 (N 2791783019 (L 0x2c2c359a2934) (nl 2792010374 0x441c94da2a34 0x741a9d11aa38)) (N 2792010376 (L 0x141a9d152332) (nl 2792010377 0x141a9d152334 0x2c1a9d11aa32)))))) (N 2792262376 (N 2792026897 (N 2792018777 (N 2792018774 (nl 2792010379 0x2c1a9d11aa34 0x442a3c532c34) (N 2792018775 (L 0x651a9b11a238) (nl 2792018776 0x7d1a98d62238 0x951a59562238))) (N 2792026894 (N 2792018778 (L 0x1d1a9a91a432) (nl 2792018779 0x1d1a9a91a434 0x351a98d62234)) (N 2792026895 (L 0x651c9711a238) (nl 2792026896 0x7d1c94d62238 0x951c55562238)))) (N 2792253976 (N 2792026899 (nl 2792026898 0x1d1c9691a432 0x1d1c9691a434) (N 2792253974 (L 0x351c94d62234) (nl 2792253975 0x741c9d09aa38 0x141c9d0d2332))) (N 2792253979 (N 2792253977 (L 0x141c9d0d2334) (nl 2792253978 0x2c1c9d09aa32 0x2c1c9d09aa34)) (N 2792262374 (L 0x442c3c4b2c34) (nl 2792262375 0x651c9b09a238 0x7d1c98ce2238))))) (N 2798620345 (N 2792270775 (N 2792262378 (nl 2792262377 0x951c594e2238 0x1d1c9a89a432) (N 2792262379 (L 0x1d1c9a89a434) (nl 2792270774 0x351c98ce2234 0x661c9709a238))) (N 2792270778 (N 2792270776 (L 0x7e1c94ce2238) (nl 2792270777 0x961c554e2238 0x1e1c9689a432)) (N 2792270779 (L 0x1e1c9689a434) (nl 2798620344 0x361c94ce2234 0x742c395a1a38)))) (N 2798847414 (N 2798620347 (nl 2798620346 0x8c2c395a1a38 0xa41c595a1a38) (N 2798620348 (L 0x2c2c395a1a32) (nl 2798620349 0x2c2c395a1a34 0x442c395a1a34))) (N 2798847417 (N 2798847415 (L 0x2c2c399a1931) (nl 2798847416 0x141c9a9a1332 0x141c9a9a1334)) (N 2798847418 (L 0x2c2c399a1932) (nl 2798847419 0x2c2c399a1934 0x441c98da1a34))))))))) (N 4051735860 (N 3238842085 (N 3054704841 (N 2799335177 (N 2799091298 (N 2799082899 (N 2799082896 (nl 2799082895 0x741c9d119a38 0x141c9d151332) (N 2799082897 (L 0x141c9d151334) (nl 2799082898 0x2c1c9d119a32 0x2c1c9d119a34))) (N 2799091295 (nl 2799091294 0x442c3c531c34 0x651c9b119238) (N 2799091296 (L 0x7d1c98d61238) (nl 2799091297 0x951c59561238 0x1d1c9a919432)))) (N 2799099697 (N 2799099694 (nl 2799091299 0x1d1c9a919434 0x351c98d61234) (N 2799099695 (L 0x661c97119238) (nl 2799099696 0x7e1c94d61238 0x961c55561238))) (N 2799335174 (N 2799099698 (L 0x1e1c96919432) (nl 2799099699 0x1e1c96919434 0x361c94d61234)) (N 2799335175 (L 0x661c9b099238) (nl 2799335176 0x7e1c98ce1238 0x961c594e1238))))) (N 3047632323 (N 3047396843 (N 2799335179 (nl 2799335178 0x1e1c9a899432 0x1e1c9a899434) (N 3047396840 (L 0x361c98ce1234) (nl 3047396841 0x142a35552c68 0x2c2a35552c68))) (N 3047396848 (N 3047396844 (L 0x5c1a5594ac68) (nl 3047396846 0x142a35562a68 0x142a35562a68)) (N 3047632320 (L 0x2c2a35562a68) (nl 3047632321 0x142a394d2c68 0x2c2a394d2c68)))) (N 3047884621 (N 3047632326 (nl 3047632324 0x5c1a598cac68 0x142a394e2a68) (N 3047632328 (L 0x142a394e2a68) (nl 3047884620 0x2c2a394e2a68 0x14338530ec64))) (N 3047884626 (N 3047884623 (L 0x2c338530ec64) (nl 3047884624 0x5cc2a4b0ec64 0x742a35562c64)) (N 3047884628 (L 0xbc2a35562370) (nl 3054704840 0x742a35562a64 0x142c394d1c68)))))) (N 3231525389 (N 3231289900 (N 3054949020 (N 3054704844 (nl 3054704843 0x2c2c394d1c68 0x5c1c598c9c68) (N 3054704846 (L 0x142c394e1a68) (nl 3054704848 0x142c394e1a68 0x2c2c394e1a68))) (N 3054949024 (N 3054949021 (L 0x14338930dc64) (nl 3054949023 0x2c338930dc64 0x5cc2a8b0dc64)) (N 3054949026 (L 0x742a39561c64) (nl 3054949028 0xbc2a39561370 0x742a39561a64)))) (N 3231289909 (N 3231289903 (nl 3231289902 0x142a35552c68 0x2c2a35552570) (N 3231289905 (L 0x2c2a35552670) (nl 3231289906 0x142a35552c68 0x142a35552c68))) (N 3231525383 (N 3231525380 (L 0x2c2a35552670) (nl 3231525382 0x142a394d2c68 0x2c2a394d2570)) (N 3231525385 (L 0x2c2a394d2670) (nl 3231525386 0x142a394d2c68 0x142a394d2c68))))) (N 3238354306 (N 3231777686 (N 3231777682 (nl 3231777680 0x2c2a394d2670 0x14338530ec64) (N 3231777683 (L 0x44338530ec64) (nl 3231777685 0x5cc2c4b0ec62 0x8c2a35562c64))) (N 3238354302 (N 3231777689 (L 0x14338530ec64) (nl 3238354300 0x742a35562370 0x142a39551c68)) (N 3238354303 (L 0x2c2a39551570) (nl 3238354305 0x2c2a39551670 0x142a39551c68)))) (N 3238597905 (N 3238597900 (nl 3238354309 0x142a39551c68 0x2c2a39551670) (N 3238597902 (L 0x142c394d1c68) (nl 3238597903 0x2c2c394d1570 0x2c2c394d1670))) (N 3238842080 (N 3238597906 (L 0x142c394d1c68) (nl 3238597909 0x142c394d1c68 0x2c2c394d1670)) (N 3238842082 (L 0x14338930dc64) (nl 3238842083 0x44338930dc64 0x5cc2c8b0dc62))))))) (N 3627855048 (N 3443457090 (N 3436628172 (N 3436384573 (N 3238842089 (nl 3238842086 0x8c2a39561c64 0x14338930dc64) (N 3436384570 (L 0x742a39561370) (nl 3436384572 0x143235946c68 0x2c3235946570))) (N 3436384576 (nl 3436384575 0x2c3235946670 0x143235946c68) (N 3436384579 (L 0x143235946c68) (nl 3436628170 0x2c3235946670 0x1434358c6c68)))) (N 3443448970 (N 3436628175 (nl 3436628173 0x2c34358c6570 0x2c34358c6670) (N 3436628176 (L 0x1434358c6c68) (nl 3436628179 0x1434358c6c68 0x2c34358c6670))) (N 3443448975 (N 3443448972 (L 0x143239945c68) (nl 3443448973 0x2c3239945570 0x2c3239945670)) (N 3443448976 (L 0x143239945c68) (nl 3443448979 0x143239945c68 0x2c3239945670))))) (N 3627367269 (N 3443457099 (N 3443457093 (nl 3443457092 0x143435945c68 0x2c3435945570) (N 3443457095 (L 0x2c3435945670) (nl 3443457096 0x143435945c68 0x143435945c68))) (N 3627367263 (N 3627367261 (L 0x2c3435945670) (nl 3627367262 0x2c2a35553458 0x142a3555384a)) (N 3627367267 (L 0x142a3555384c) (nl 3627367268 0x142a3555384a 0x142a3555384c)))) (N 3627602748 (N 3627602742 (nl 3627602741 0x142a3555384c 0x2c2a394d3458) (N 3627602743 (L 0x142a394d384a) (nl 3627602747 0x142a394d384c 0x142a394d384a))) (N 3627855042 (N 3627602749 (L 0x142a394d384c) (nl 3627855041 0x142a394d384c 0x2c338530f454)) (N 3627855043 (L 0x44338530f454) (nl 3627855047 0x5cc2c4b0f452 0x742a35563252)))))) (N 3832713943 (N 3634666857 (N 3634423257 (N 3634423251 (nl 3627855049 0x742a35563254 0x8c2a35563254) (N 3634423252 (L 0x2c3235947458) (nl 3634423253 0x14323594784a 0x14323594784c))) (N 3634666851 (N 3634423258 (L 0x14323594784a) (nl 3634423259 0x14323594784c 0x14323594784c)) (N 3634666852 (L 0x2c34358c7458) (nl 3634666853 0x1434358c784a 0x1434358c784c)))) (N 3832470343 (N 3634666859 (nl 3634666858 0x1434358c784a 0x1434358c784c) (N 3832470341 (L 0x1434358c784c) (nl 3832470342 0x2c2a39553438 0x142a3955382a))) (N 3832470349 (N 3832470347 (L 0x142a3955382c) (nl 3832470348 0x142a3955382a 0x142a3955382c)) (N 3832713941 (L 0x142a3955382c) (nl 3832713942 0x2c2c394d3438 0x142c394d382a))))) (N 3839526332 (N 3832958122 (N 3832713948 (nl 3832713947 0x142c394d382c 0x142c394d382a) (N 3832713949 (L 0x142c394d382c) (nl 3832958121 0x142c394d382c 0x2c338930f434))) (N 3832958128 (N 3832958123 (L 0x44338930f434) (nl 3832958127 0x5cc2c8b0f432 0x742a39563232)) (N 3832958129 (L 0x742a39563234) (nl 3839526331 0x8c2a39563234 0x2c3239947438)))) (N 3839534451 (N 3839526337 (nl 3839526333 0x14323994782a 0x14323994782c) (N 3839526338 (L 0x14323994782a) (nl 3839526339 0x14323994782c 0x14323994782c))) (N 3839534457 (N 3839534452 (L 0x2c3435947438) (nl 3839534453 0x14343594782a 0x14343594782c)) (N 3839534458 (L 0x14343594782a) (nl 3839534459 0x14343594782c 0x14343594782c)))))))) (N 4461942015 (N 4257074132 (N 4059043865 (N 4051971346 (N 4051735869 (N 4051735863 (nl 4051735862 0x142a35552c68 0x8c1a9711a8e4) (N 4051735865 (L 0x5c1a5594ac68) (nl 4051735866 0x142a35552968 0x142a35552a68))) (N 4051971342 (nl 4051971340 0x441a9711aa64 0x142a394d2c68) (N 4051971343 (L 0x8c1a9b09a8e4) (nl 4051971345 0x5c1a598cac68 0x142a394d2968)))) (N 4058800265 (N 4058800260 (nl 4051971349 0x142a394d2a68 0x441a9b09aa64) (N 4058800262 (L 0x142a39551c68) (nl 4058800263 0x8c1a9b1198e4 0x5c1a59949c68))) (N 4059043860 (N 4058800266 (L 0x142a39551968) (nl 4058800269 0x142a39551a68 0x441a9b119a64)) (N 4059043862 (L 0x142c394d1c68) (nl 4059043863 0x8c1c9b0998e4 0x5c1c598c9c68))))) (N 4080506473 (N 4073442073 (N 4059043869 (nl 4059043866 0x142c394d1968 0x142c394d1a68) (N 4073442070 (L 0x441c9b099a64) (nl 4073442071 0x142a35562c70 0x742a35562a68))) (N 4073442078 (N 4073442074 (L 0x5cc2c4d0ec61) (nl 4073442076 0x142a35562a70 0x142a35562a70)) (N 4080506470 (L 0x2c2a35562a68) (nl 4080506471 0x142a39561c70 0x742a39561a68)))) (N 4256830532 (N 4080506476 (nl 4080506474 0x5cc2c8d0dc61 0x142a39561a70) (N 4080506478 (L 0x142a39561a70) (nl 4256830530 0x2c2a39561a68 0x143235946c68))) (N 4256830536 (N 4256830533 (L 0x441b14d32c68) (nl 4256830535 0x5c1a55562c64 0x143235352968)) (N 4256830539 (L 0x143235946a68) (nl 4257074130 0x441b14d32a68 0x1434358c6c68)))))) (N 4278065788 (N 4263903050 (N 4263894930 (N 4257074135 (nl 4257074133 0x441d14cb2c68 0x5c1c554e2c64) (N 4257074136 (L 0x1434352d2968) (nl 4257074139 0x1434358c6a68 0x441d14cb2a68))) (N 4263894935 (N 4263894932 (L 0x143239945c68) (nl 4263894933 0x441b18d31c68 0x5c1a59561c64)) (N 4263894936 (L 0x143239351968) (nl 4263894939 0x143239945a68 0x441b18d31a68)))) (N 4263903059 (N 4263903053 (nl 4263903052 0x143435945c68 0x441d14d31c68) (N 4263903055 (L 0x5c1c55561c64) (nl 4263903056 0x143435351968 0x143435945a68))) (N 4278065783 (N 4278065780 (L 0x441d14d31a68) (nl 4278065781 0x142a35562c70 0x2c2a35552c68)) (N 4278065784 (L 0x5c1a5594ac68) (nl 4278065786 0x142a35562a70 0x142a35562a70))))) (N 4285373786 (N 4278301266 (N 4278301261 (nl 4278301260 0x2c2a35562a68 0x142a394e2c70) (N 4278301263 (L 0x2c2a394d2c68) (nl 4278301264 0x5c1a598cac68 0x142a394e2a70))) (N 4285373781 (N 4278301268 (L 0x142a394e2a70) (nl 4285373780 0x2c2a394e2a68 0x142c394e1c70)) (N 4285373783 (L 0x2c2c394d1c68) (nl 4285373784 0x5c1c598c9c68 0x142c394e1a70)))) (N 4461698135 (N 4461698130 (nl 4285373788 0x142c394e1a70 0x2c2c394e1a68) (N 4461698132 (L 0x142a359a2958) (nl 4461698133 0x2c1a969c234a 0x2c1a969c234c))) (N 4461942010 (N 4461698136 (L 0x1432353a2a52) (nl 4461698139 0x142a359a2954 0x2c1a971c2346)) (N 4461942012 (L 0x151234b32c58) (nl 4461942013 0x354b8471a258 0x4d1a55562258))))))) (N 4673873736 (N 4469006410 (N 4468762532 (N 4462185613 (N 4461942019 (nl 4461942016 0x7d4b8471a258 0x951a55562258) (N 4462185610 (L 0xad4b8471a254) (nl 4462185612 0x151434ab2c58 0x354d8469a258))) (N 4462185616 (nl 4462185615 0x4d1c554e2258 0x7d4d8469a258) (N 4462185619 (L 0x951c554e2258) (nl 4468762530 0xad4d8469a254 0x142a399a1958)))) (N 4468770650 (N 4468762535 (nl 4468762533 0x2c1a9a9c134a 0x2c1a9a9c134c) (N 4468762536 (L 0x1432393a1a52) (nl 4468762539 0x142a399a1954 0x2c1a9b1c1346))) (N 4468770655 (N 4468770652 (L 0x142c359a1958) (nl 4468770653 0x2c1c969c134a 0x2c1c969c134c)) (N 4468770656 (L 0x1434353a1a52) (nl 4468770659 0x142c359a1954 0x2c1c971c1346))))) (N 4469014539 (N 4469006419 (N 4469006413 (nl 4469006412 0x151238b31c58 0x354b88719258) (N 4469006415 (L 0x4d1a59561258) (nl 4469006416 0x7d4b88719258 0x951a59561258))) (N 4469014533 (N 4469014530 (L 0xad4b88719254) (nl 4469014532 0x151434b31c58 0x354d84719258)) (N 4469014535 (L 0x4d1c55561258) (nl 4469014536 0x7d4d84719258 0x951c55561258)))) (N 4469258416 (N 4469258412 (nl 4469258410 0xad4d84719254 0x161434ab1c58) (N 4469258413 (L 0x364d84699258) (nl 4469258415 0x4e1c554e1258 0x7e4d84699258))) (N 4673873732 (N 4469258419 (L 0x961c554e1258) (nl 4673873730 0xae4d84699254 0x142c399a1938)) (N 4673873733 (L 0x2c1c9a9c132a) (nl 4673873735 0x2c1c9a9c132c 0x1434393a1a32)))))) (N 4893635733 (N 4674126015 (N 4674117615 (N 4674117610 (nl 4673873739 0x142c399a1934 0x2c1c9b1c1326) (N 4674117612 (L 0x151438b31c38) (nl 4674117613 0x354d88719238 0x4d1c59561238))) (N 4674126010 (N 4674117616 (L 0x7d4d88719238) (nl 4674117619 0x951c59561238 0xad4d88719234)) (N 4674126012 (L 0x161434b31c38) (nl 4674126013 0x364d84719238 0x4e1c55561238)))) (N 4893400253 (N 4674126019 (nl 4674126016 0x7e4d84719238 0x961c55561238) (N 4893400250 (L 0xae4d84719234) (nl 4893400251 0x142a35552c68 0x2c2a35552c68))) (N 4893400258 (N 4893400254 (L 0x5c1a55962c62) (nl 4893400256 0x142a355528e8 0x142a35552a68)) (N 4893635730 (L 0x2c2a35552a68) (nl 4893635731 0x142a394d2c68 0x2c2a394d2c68))))) (N 5098747211 (N 4900708251 (N 4893635736 (nl 4893635734 0x5c1a598e2c62 0x142a394d28e8) (N 4893635738 (L 0x142a394d2a68) (nl 4900708250 0x2c2a394d2a68 0x142c394d1c68))) (N 4900708256 (N 4900708253 (L 0x2c2c394d1c68) (nl 4900708254 0x5c1c598e1c62 0x142c394d18e8)) (N 4900708258 (L 0x142c394d1a68) (nl 5098747210 0x2c2c394d1a68 0x5c2a8696258)))) (N 5105819730 (N 5098747214 (nl 5098747213 0x1dc2a8696258 0x4d1a598e2158) (N 5098747216 (L 0x5c2a8696251) (nl 5098747218 0x951a598e2158 0xc51a598e2158))) (N 5105819734 (N 5105819731 (L 0x5c4a8695258) (nl 5105819733 0x1dc4a8695258 0x4d1c598e1158)) (N 5105819736 (L 0x5c4a8695251) (nl 5105819738 0x951c598e1158 0xc51c598e1158)))))))))

private def chkM1 (k0 k1 k2 k3 k4 k5 key m : ℕ) : Bool :=
  let u0 := stateU k0; let u1 := stateU k1; let u2 := stateU k2
  let u3 := stateU k3; let u4 := stateU k4; let u5 := stateU k5
  let w0 := cntBit6 u0 u1 u2 u3 u4 u5 0; let w1 := cntBit6 u0 u1 u2 u3 u4 u5 1
  let w2 := cntBit6 u0 u1 u2 u3 u4 u5 2; let w3 := cntBit6 u0 u1 u2 u3 u4 u5 3
  let w4 := cntBit6 u0 u1 u2 u3 u4 u5 4; let w5 := cntBit6 u0 u1 u2 u3 u4 u5 5
  let w6 := cntBit6 u0 u1 u2 u3 u4 u5 6
  let qp := qPairs6 w0 + qPairs6 w1 + qPairs6 w2 + qPairs6 w3 + qPairs6 w4 + qPairs3 w5 + qPairs3 w6
  let isQ := m / 64
  let c0 := (m % 64) / 8
  let i0 := m % 8
  let ui0 := match i0 with | 0 => u0 | 1 => u1 | 2 => u2 | 3 => u3 | 4 => u4 | _ => u5
  let wc0 := cntBit6 u0 u1 u2 u3 u4 u5 c0
  Nat.beq w5 3 && Nat.beq w6 3 && Nat.blt c0 5 && Nat.blt i0 6 && bitAt ui0 c0 &&
  (if Nat.beq isQ 0 then (Nat.beq wc0 1 || Nat.beq wc0 2) else (Nat.beq wc0 3 && Nat.ble 20 qp)) &&
  allRange 0 5 fun c1 =>
    if Nat.beq c1 c0 then true else
    allRange (c1 + 1) 5 fun c2 =>
      if Nat.beq c2 c0 then true else
      checkSched6 k0 k1 k2 k3 k4 k5 (wTreeM1.get (key * 10 + pair10 c1 c2)) (bonM1 u0 u1 u2 u3 u4 u5 i0 c1 c2)

private def chkOne (t : WTree) (k0 k1 k2 k3 k4 k5 : ℕ) : Bool :=
  if !isValid6N4 k0 k1 k2 k3 k4 k5 then true
  else
    let key := idx6 k0 k1 k2 k3 k4 k5
    if isSpecKey key then true
    else
      let m := m1MetaTree.find key
      if Nat.beq m 0 then
        let u0 := stateU k0; let u1 := stateU k1; let u2 := stateU k2
        let u3 := stateU k3; let u4 := stateU k4; let u5 := stateU k5
        checkSched6 k0 k1 k2 k3 k4 k5 (t.get key) (detZeroBon u0 u1 u2 u3 u4 u5)
      else
        chkM1 k0 k1 k2 k3 k4 k5 key (m - 1)

private def chkRange (t : WTree) (k0lo k0hi : ℕ) : Bool :=
  allRange k0lo k0hi fun k0 =>
  allRange k0 29 fun k1 =>
  allRange k1 29 fun k2 =>
  allRange k2 29 fun k3 =>
  allRange k3 29 fun k4 =>
  allRange k4 29 fun k5 =>
    chkOne t k0 k1 k2 k3 k4 k5

set_option maxHeartbeats 8000000 in
private lemma chk_c0 : chkRange wTree0 8 9 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
private lemma chk_c1 : chkRange wTree1 9 11 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
private lemma chk_c2 : chkRange wTree2 11 14 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
private lemma chk_c3 : chkRange wTree3 14 29 = true := by decide +kernel

private def m2_0_wit (p : ℕ) : ℕ :=
  match p with
  | 0 => 0x738c3c3160
  | 1 => 0x738c3c3160
  | 2 => 0x738c3c3160
  | 3 => 0x738c3c3160
  | 4 => 0x60738c38b860
  | 5 => 0x30aaac5c3460
  | 6 => 0x3b8d1c3160
  | 7 => 0x30b2ac5c3460
  | 8 => 0x3b8d1c3160
  | 9 => 0x3b8d1c3160
  | _ => 0

private def m2_0_k0 : ℕ := 237446953 / 29 ^ 5
private def m2_0_k1 : ℕ := (237446953 / 29 ^ 4) % 29
private def m2_0_k2 : ℕ := (237446953 / 29 ^ 3) % 29
private def m2_0_k3 : ℕ := (237446953 / 29 ^ 2) % 29
private def m2_0_k4 : ℕ := (237446953 / 29) % 29
private def m2_0_k5 : ℕ := 237446953 % 29

private lemma chk_m2_0 : ∀ c1 c2 : Fin 5, c1 < c2 →
    checkSched6 m2_0_k0 m2_0_k1 m2_0_k2 m2_0_k3 m2_0_k4 m2_0_k5 (m2_0_wit (pair10 c1.1 c2.1))
      (bonM1 (stateU m2_0_k0) (stateU m2_0_k1) (stateU m2_0_k2) (stateU m2_0_k3) (stateU m2_0_k4) (stateU m2_0_k5) 5 c1.1 c2.1) = true := by
  decide +kernel

private lemma m2_0_props :
    cntBit6 (stateU m2_0_k0) (stateU m2_0_k1) (stateU m2_0_k2) (stateU m2_0_k3) (stateU m2_0_k4) (stateU m2_0_k5) 5 = 1 ∧
    bitAt (stateU m2_0_k5) 5 = true := by
  decide
private def m2_1_wit (p : ℕ) : ℕ :=
  match p with
  | 0 => 0xaaad1c3160
  | 1 => 0x6b2d1c3160
  | 2 => 0x732d1c3160
  | 3 => 0x6b2d1c3160
  | 4 => 0xaaad1c3160
  | 5 => 0xb2ad1c3160
  | 6 => 0xaaad1c3160
  | 7 => 0x18b2ad18b860
  | 8 => 0x3b8d1c3160
  | 9 => 0x3b8d1c3160
  | _ => 0

private def m2_1_k0 : ℕ := 237447069 / 29 ^ 5
private def m2_1_k1 : ℕ := (237447069 / 29 ^ 4) % 29
private def m2_1_k2 : ℕ := (237447069 / 29 ^ 3) % 29
private def m2_1_k3 : ℕ := (237447069 / 29 ^ 2) % 29
private def m2_1_k4 : ℕ := (237447069 / 29) % 29
private def m2_1_k5 : ℕ := 237447069 % 29

private lemma chk_m2_1 : ∀ c1 c2 : Fin 5, c1 < c2 →
    checkSched6 m2_1_k0 m2_1_k1 m2_1_k2 m2_1_k3 m2_1_k4 m2_1_k5 (m2_1_wit (pair10 c1.1 c2.1))
      (bonM1 (stateU m2_1_k0) (stateU m2_1_k1) (stateU m2_1_k2) (stateU m2_1_k3) (stateU m2_1_k4) (stateU m2_1_k5) 5 c1.1 c2.1) = true := by
  decide +kernel

private lemma m2_1_props :
    cntBit6 (stateU m2_1_k0) (stateU m2_1_k1) (stateU m2_1_k2) (stateU m2_1_k3) (stateU m2_1_k4) (stateU m2_1_k5) 5 = 1 ∧
    bitAt (stateU m2_1_k5) 5 = true := by
  decide

private def m3_0_wit (p : ℕ) : ℕ :=
  match p with
  | 0 => 0xaa35563460
  | 1 => 0x6a3632b860
  | 2 => 0x723632b860
  | 3 => 0x86b24723868
  | 4 => 0xaa3534b460
  | 5 => 0xb23534b460
  | 6 => 0x8aa35543868
  | 7 => 0x18b23534b460
  | 8 => 0x83b1530b868
  | 9 => 0x48aa64733460
  | _ => 0

private def m3_0_k0 : ℕ := 488681522 / 29 ^ 5
private def m3_0_k1 : ℕ := (488681522 / 29 ^ 4) % 29
private def m3_0_k2 : ℕ := (488681522 / 29 ^ 3) % 29
private def m3_0_k3 : ℕ := (488681522 / 29 ^ 2) % 29
private def m3_0_k4 : ℕ := (488681522 / 29) % 29
private def m3_0_k5 : ℕ := 488681522 % 29

private lemma chk_m3_0 : ∀ c1 c2 : Fin 5, c1 < c2 →
    checkSched6 m3_0_k0 m3_0_k1 m3_0_k2 m3_0_k3 m3_0_k4 m3_0_k5 (m3_0_wit (pair10 c1.1 c2.1))
      (bonPair2 (stateU m3_0_k0) (stateU m3_0_k1) (stateU m3_0_k2) (stateU m3_0_k3) (stateU m3_0_k4) (stateU m3_0_k5) 2 5 c1.1 c2.1) = true := by
  decide +kernel

private lemma m3_0_props :
    cntBit6 (stateU m3_0_k0) (stateU m3_0_k1) (stateU m3_0_k2) (stateU m3_0_k3) (stateU m3_0_k4) (stateU m3_0_k5) 5 = 2 ∧
    cntBit6 (stateU m3_0_k0) (stateU m3_0_k1) (stateU m3_0_k2) (stateU m3_0_k3) (stateU m3_0_k4) (stateU m3_0_k5) 6 = 3 ∧
    bitAt (stateU m3_0_k2) 5 = true ∧ bitAt (stateU m3_0_k5) 5 = true := by
  decide
private def m3_1_wit (p : ℕ) : ℕ :=
  match p with
  | 0 => 0x311a99361360
  | 1 => 0x311a99561360
  | 2 => 0x311a9b161360
  | 3 => 0x51a99561270
  | 4 => 0x791a99561360
  | 5 => 0x311a9a361360
  | 6 => 0x651a99561270
  | 7 => 0x311a9a561360
  | 8 => 0x211a9a541a68
  | 9 => 0x491a58d31c60
  | _ => 0

private def m3_1_k0 : ℕ := 490095242 / 29 ^ 5
private def m3_1_k1 : ℕ := (490095242 / 29 ^ 4) % 29
private def m3_1_k2 : ℕ := (490095242 / 29 ^ 3) % 29
private def m3_1_k3 : ℕ := (490095242 / 29 ^ 2) % 29
private def m3_1_k4 : ℕ := (490095242 / 29) % 29
private def m3_1_k5 : ℕ := 490095242 % 29

private lemma chk_m3_1 : ∀ c1 c2 : Fin 5, c1 < c2 →
    checkSched6 m3_1_k0 m3_1_k1 m3_1_k2 m3_1_k3 m3_1_k4 m3_1_k5 (m3_1_wit (pair10 c1.1 c2.1))
      (bonPair2 (stateU m3_1_k0) (stateU m3_1_k1) (stateU m3_1_k2) (stateU m3_1_k3) (stateU m3_1_k4) (stateU m3_1_k5) 2 3 c1.1 c2.1) = true := by
  decide +kernel

private lemma m3_1_props :
    cntBit6 (stateU m3_1_k0) (stateU m3_1_k1) (stateU m3_1_k2) (stateU m3_1_k3) (stateU m3_1_k4) (stateU m3_1_k5) 5 = 2 ∧
    cntBit6 (stateU m3_1_k0) (stateU m3_1_k1) (stateU m3_1_k2) (stateU m3_1_k3) (stateU m3_1_k4) (stateU m3_1_k5) 6 = 3 ∧
    bitAt (stateU m3_1_k2) 5 = true ∧ bitAt (stateU m3_1_k3) 5 = true := by
  decide

private def m4CbWit (cb : ℕ) : ℕ :=
  match cb with
  | 0 => 0x6b295c30e0
  | 1 => 0xaaaa5a30e0
  | 2 => 0x18aaaa5a30e0
  | 3 => 0x30aa9b18b160
  | 4 => 0x3b195c3460
  | _ => 0

private def m4P10Wit (p : ℕ) : ℕ :=
  match p with
  | 0 => 0xb2ab1a30e0
  | 1 => 0x6b295c30e0
  | 2 => 0x73295c30e0
  | 3 => 0x6b295c30e0
  | 4 => 0xaaaa5a30e0
  | 5 => 0xb2aa5a30e0
  | 6 => 0xaaaa5a30e0
  | 7 => 0x18b2aa5a30e0
  | 8 => 0x3b195c3460
  | 9 => 0x3b295c3460
  | _ => 0

private def m4k0 : ℕ := 488607514 / 29 ^ 5
private def m4k1 : ℕ := (488607514 / 29 ^ 4) % 29
private def m4k2 : ℕ := (488607514 / 29 ^ 3) % 29
private def m4k3 : ℕ := (488607514 / 29 ^ 2) % 29
private def m4k4 : ℕ := (488607514 / 29) % 29
private def m4k5 : ℕ := 488607514 % 29

private lemma chk_m4_cb : ∀ cb : Fin 5,
    checkSched6 m4k0 m4k1 m4k2 m4k3 m4k4 m4k5 (m4CbWit cb.1)
      (bonPair2 (stateU m4k0) (stateU m4k1) (stateU m4k2) (stateU m4k3) (stateU m4k4) (stateU m4k5) 3 5 6 cb.1) = true := by
  decide +kernel

private lemma chk_m4_pair : ∀ c1 c2 : Fin 5, c1 < c2 →
    checkSched6 m4k0 m4k1 m4k2 m4k3 m4k4 m4k5 (m4P10Wit (pair10 c1.1 c2.1))
      (bonPair2 (stateU m4k0) (stateU m4k1) (stateU m4k2) (stateU m4k3) (stateU m4k4) (stateU m4k5) 3 5 c1.1 c2.1) = true := by
  decide +kernel

private lemma m4_props :
    cntBit6 (stateU m4k0) (stateU m4k1) (stateU m4k2) (stateU m4k3) (stateU m4k4) (stateU m4k5) 5 = 2 ∧
    cntBit6 (stateU m4k0) (stateU m4k1) (stateU m4k2) (stateU m4k3) (stateU m4k4) (stateU m4k5) 6 = 2 ∧
    bitAt (stateU m4k3) 5 = true ∧ bitAt (stateU m4k5) 5 = true := by
  decide

private def m8_31_wit (j : ℕ) : ℕ :=
  match j with
  | 0 => 0x142a35562c70
  | 1 => 0x142a35562c70
  | 2 => 0x142a37162570
  | 3 => 0x142b84762570
  | _ => 0

private def m8_22_wit (idx : ℕ) : ℕ :=
  match idx with
  | 0 => 0x142a35562c70
  | 1 => 0x5c8a34d2a670
  | 2 => 0x142a3552ac70
  | 3 => 0xa48a34d2a670
  | 4 => 0x142a35562970
  | 5 => 0x2c2a35562968
  | 6 => 0x142a3712ac70
  | 7 => 0x142a3532ac70
  | 8 => 0x142a3552ac70
  | 9 => 0x142a3632ac70
  | 10 => 0x142a3652ac70
  | 11 => 0x2c2a3652ac68
  | 12 => 0x142b8472ac70
  | 13 => 0x142a9550ec70
  | 14 => 0x142aa550ec70
  | 15 => 0x5cc234716670
  | 16 => 0x142b8472a970
  | 17 => 0x2c2b8472a968
  | 18 => 0x142a37162570
  | 19 => 0x5c8a3592a370
  | 20 => 0x5c8a35932370
  | 21 => 0x142a36362570
  | 22 => 0x142a36562570
  | 23 => 0x142a3472ac70
  | 24 => 0x142b84762570
  | 25 => 0x5c8aa4732370
  | 26 => 0x5c8ac4732370
  | 27 => 0x142b84746570
  | 28 => 0x142b8474a570
  | 29 => 0x142a3472ac70
  | 30 => 0x142b8710e570
  | 31 => 0x2c2b8710e564
  | 32 => 0x442b8710e564
  | 33 => 0x142b8630e570
  | 34 => 0x142b8650e570
  | 35 => 0x2c2b8650e568
  | _ => 0

private def m8k0 : ℕ := 408758769 / 29 ^ 5
private def m8k1 : ℕ := (408758769 / 29 ^ 4) % 29
private def m8k2 : ℕ := (408758769 / 29 ^ 3) % 29
private def m8k3 : ℕ := (408758769 / 29 ^ 2) % 29
private def m8k4 : ℕ := (408758769 / 29) % 29
private def m8k5 : ℕ := 408758769 % 29

private lemma chk_m8_31 : ∀ j : Fin 4,
    checkSched6 m8k0 m8k1 m8k2 m8k3 m8k4 m8k5 (m8_31_wit j.1)
      (bonM1 (stateU m8k0) (stateU m8k1) (stateU m8k2) (stateU m8k3) (stateU m8k4) (stateU m8k5) (j.1 + 1) 0 1) = true := by
  decide +kernel

private lemma chk_m8_22 : ∀ a b : Fin 4, a < b → ∀ c1 c2 : Fin 4, c1 < c2 →
    checkSched6 m8k0 m8k1 m8k2 m8k3 m8k4 m8k5 (m8_22_wit (pair6 a.1 b.1 * 6 + pair6 c1.1 c2.1))
      (bonPair2 (stateU m8k0) (stateU m8k1) (stateU m8k2) (stateU m8k3) (stateU m8k4) (stateU m8k5) (a.1 + 1) (b.1 + 1) c1.1 c2.1) = true := by
  decide +kernel

private lemma m8_props :
    cntBit6 (stateU m8k0) (stateU m8k1) (stateU m8k2) (stateU m8k3) (stateU m8k4) (stateU m8k5) 0 = 0 ∧
    cntBit6 (stateU m8k0) (stateU m8k1) (stateU m8k2) (stateU m8k3) (stateU m8k4) (stateU m8k5) 1 = 0 ∧
    cntBit6 (stateU m8k0) (stateU m8k1) (stateU m8k2) (stateU m8k3) (stateU m8k4) (stateU m8k5) 4 = 4 ∧
    cntBit6 (stateU m8k0) (stateU m8k1) (stateU m8k2) (stateU m8k3) (stateU m8k4) (stateU m8k5) 5 = 3 ∧
    cntBit6 (stateU m8k0) (stateU m8k1) (stateU m8k2) (stateU m8k3) (stateU m8k4) (stateU m8k5) 6 = 3 ∧
    bitAt (stateU m8k1) 4 = true ∧ bitAt (stateU m8k2) 4 = true ∧
    bitAt (stateU m8k3) 4 = true ∧ bitAt (stateU m8k4) 4 = true := by
  decide

private lemma idx6_inj (a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 : ℕ)
    (_ha0 : a0 < 29) (ha1 : a1 < 29) (ha2 : a2 < 29) (ha3 : a3 < 29) (ha4 : a4 < 29) (ha5 : a5 < 29)
    (_hb0 : b0 < 29) (hb1 : b1 < 29) (hb2 : b2 < 29) (hb3 : b3 < 29) (hb4 : b4 < 29) (hb5 : b5 < 29)
    (heq : idx6 a0 a1 a2 a3 a4 a5 = idx6 b0 b1 b2 b3 b4 b5) :
    a0 = b0 ∧ a1 = b1 ∧ a2 = b2 ∧ a3 = b3 ∧ a4 = b4 ∧ a5 = b5 := by
  unfold idx6 at heq; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

private lemma stateDeg_mono (a b : ℕ) (hab : a ≤ b) (hb : b < 29) : stateDeg a ≤ stateDeg b := by
  have h : ∀ x y : Fin 29, x.1 ≤ y.1 → stateDeg x.1 ≤ stateDeg y.1 := by decide
  exact h ⟨a, by omega⟩ ⟨b, hb⟩ hab

private lemma stateDeg_le2 (a : ℕ) (ha : a < 29) : stateDeg a ≤ 2 := by
  have h : ∀ x : Fin 29, stateDeg x.1 ≤ 2 := by decide
  exact h ⟨a, ha⟩

private lemma stateDeg_eq2_iff (a : ℕ) (ha : a < 29) : stateDeg a = 2 ↔ 8 ≤ a := by
  have h : ∀ x : Fin 29, stateDeg x.1 = 2 ↔ 8 ≤ x.1 := by decide
  exact h ⟨a, ha⟩

private lemma chk_range_imp (t : WTree) (lo hi : ℕ) (h : chkRange t lo hi = true)
    (k0 k1 k2 k3 k4 k5 : ℕ) (hlo : lo ≤ k0) (hhi : k0 < hi)
    (h01 : k0 ≤ k1) (h12 : k1 ≤ k2) (h23 : k2 ≤ k3) (h34 : k3 ≤ k4) (h45 : k4 ≤ k5) (h5 : k5 < 29)
    (hval : isValid6N4 k0 k1 k2 k3 k4 k5 = true)
    (hnotSpec : isSpecKey (idx6 k0 k1 k2 k3 k4 k5) = false) :
    (∃ w : ℕ, checkSched6 k0 k1 k2 k3 k4 k5 w
      (detZeroBon (stateU k0) (stateU k1) (stateU k2) (stateU k3) (stateU k4) (stateU k5)) = true) ∨
    (∃ m : ℕ, chkM1 k0 k1 k2 k3 k4 k5 (idx6 k0 k1 k2 k3 k4 k5) m = true) := by
  have h0 := allRange_spec lo hi _ h k0 hlo hhi
  have h1 := allRange_spec k0 29 _ h0 k1 h01 (by omega)
  have h2 := allRange_spec k1 29 _ h1 k2 h12 (by omega)
  have h3 := allRange_spec k2 29 _ h2 k3 h23 (by omega)
  have h4 := allRange_spec k3 29 _ h3 k4 h34 (by omega)
  have h5' := allRange_spec k4 29 _ h4 k5 h45 h5
  unfold chkOne at h5'
  simp only [hval, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hnotSpec] at h5'
  by_cases hm0 : Nat.beq (m1MetaTree.find (idx6 k0 k1 k2 k3 k4 k5)) 0 = true
  · rw [if_pos hm0] at h5'; exact Or.inl ⟨_, h5'⟩
  · rw [if_neg hm0] at h5'; exact Or.inr ⟨_, h5'⟩

private lemma chk_all (k0 k1 k2 k3 k4 k5 : ℕ)
    (h01 : k0 ≤ k1) (h12 : k1 ≤ k2) (h23 : k2 ≤ k3) (h34 : k3 ≤ k4) (h45 : k4 ≤ k5) (h5 : k5 < 29)
    (hval : isValid6N4 k0 k1 k2 k3 k4 k5 = true)
    (hnotSpec : isSpecKey (idx6 k0 k1 k2 k3 k4 k5) = false) :
    (∃ w : ℕ, checkSched6 k0 k1 k2 k3 k4 k5 w
      (detZeroBon (stateU k0) (stateU k1) (stateU k2) (stateU k3) (stateU k4) (stateU k5)) = true) ∨
    (∃ m : ℕ, chkM1 k0 k1 k2 k3 k4 k5 (idx6 k0 k1 k2 k3 k4 k5) m = true) := by
  have hsum : stateDeg k0 + stateDeg k1 + stateDeg k2 + stateDeg k3 + stateDeg k4 + stateDeg k5 = 12 := by
    unfold isValid6N4 at hval
    by_cases he : Nat.beq (stateDeg k0 + stateDeg k1 + stateDeg k2 + stateDeg k3 + stateDeg k4 + stateDeg k5) 12 = true
    · exact (nat_beq_eq_true _ _).mp he
    · simp [he] at hval
  have hm01 := stateDeg_mono k0 k1 h01 (by omega); have hm12 := stateDeg_mono k1 k2 h12 (by omega)
  have hm23 := stateDeg_mono k2 k3 h23 (by omega); have hm34 := stateDeg_mono k3 k4 h34 (by omega)
  have hm45 := stateDeg_mono k4 k5 h45 h5
  have hl5 := stateDeg_le2 k5 h5
  have hd0 : stateDeg k0 = 2 := by omega
  have hk0_ge8 : 8 ≤ k0 := (stateDeg_eq2_iff k0 (by omega)).mp hd0
  by_cases h0 : k0 < 9
  · exact chk_range_imp wTree0 8 9 chk_c0 k0 k1 k2 k3 k4 k5 hk0_ge8 h0 h01 h12 h23 h34 h45 h5 hval hnotSpec
  · by_cases h1 : k0 < 11
    · exact chk_range_imp wTree1 9 11 chk_c1 k0 k1 k2 k3 k4 k5 (by omega) h1 h01 h12 h23 h34 h45 h5 hval hnotSpec
    · by_cases h2 : k0 < 14
      · exact chk_range_imp wTree2 11 14 chk_c2 k0 k1 k2 k3 k4 k5 (by omega) h2 h01 h12 h23 h34 h45 h5 hval hnotSpec
      · exact chk_range_imp wTree3 14 29 chk_c3 k0 k1 k2 k3 k4 k5 (by omega) (by omega) h01 h12 h23 h34 h45 h5 hval hnotSpec

private lemma hit_of_two_Q_nbrs (L L3 : Finset (Finset (Fin 13))) (hL3 : L3 = L.filter fun b => 3 ≤ b.card)
    (h3 : ∀ b ∈ L3, b.card = 3)
    (S : Fin 7 → Finset (Fin 13)) (σ : Fin 7 → Fin 7)
    (P Q : Finset (Fin 13)) (hPQ_disj : Disjoint P Q) (hPQ_union : P ∪ Q = univ) (hQ7 : Q.card = 7)
    (v : Fin 13) (A : ↑L3) (hvA : v ∈ A.1) (hAP1 : (A.1 ∩ P).card ≤ 1)
    (cz : Fin 7) (hScz6 : (S (σ cz)).card = 6) (hwz : (S (σ cz) ∩ P).card = 0) :
    1 ≤ (univ.filter fun u => u ∈ S (σ cz) ∧ ∃ B ∈ L.filter (fun b => 3 ≤ b.card), v ∈ B ∧ u ∈ B).card := by
  have hAQ_ge2 : 2 ≤ (A.1 ∩ Q).card := by
    have hsplit : (A.1 ∩ P).card + (A.1 ∩ Q).card = 3 := by
      rw [← card_union_of_disjoint (hPQ_disj.mono inter_subset_right inter_subset_right),
          ← inter_union_distrib_left, hPQ_union, inter_univ, h3 A.1 A.2]
    omega
  have hSzQ6 : (S (σ cz) ∩ Q).card = 6 := by
    have hsplit : (S (σ cz) ∩ P).card + (S (σ cz) ∩ Q).card = 6 := by
      rw [← card_union_of_disjoint (hPQ_disj.mono inter_subset_right inter_subset_right),
          ← inter_union_distrib_left, hPQ_union, inter_univ, hScz6]
    omega
  have hinter_pos : 0 < ((A.1 ∩ Q) ∩ (S (σ cz) ∩ Q)).card := by
    have hun_le : ((A.1 ∩ Q) ∪ (S (σ cz) ∩ Q)).card ≤ 7 :=
      (card_le_card (union_subset inter_subset_right inter_subset_right)).trans (le_of_eq hQ7)
    have hcu := card_union_add_card_inter (A.1 ∩ Q) (S (σ cz) ∩ Q)
    omega
  obtain ⟨q, hq⟩ := card_pos.mp hinter_pos
  obtain ⟨hqAQ, hqSzQ⟩ := mem_inter.mp hq
  exact hit_ge_one_of_common_triple L (S (σ cz)) v q A.1 (hL3 ▸ A.2) hvA (mem_inter.mp hqAQ).1 (mem_inter.mp hqSzQ).1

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
  exact hit_of_two_Q_nbrs L L3 hL3 h3 S σ P Q hPQ_disj hPQ_union hQ7 v A hvA hAP1 cz hScz6 hwz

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

set_option maxHeartbeats 1600000 in
theorem h2_solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1.H2 := by
  intro L L3 d3 P hsize hlin hcov hb3 hMcore h12 hmax4 hd4 hP6 hn3_four hcol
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
  have h3_L3 : ∀ b ∈ L3, b.card = 3 := fun b hb => by
    have hge := (mem_filter.mp hb).2; have hle := hb3 b (mem_filter.mp hb).1; omega
  have hsum_d3 : ∑ v : Fin 13, d3 v = 36 := by
    have h1 : ∑ v : Fin 13, d3 v = ∑ b ∈ L3, b.card := by
      calc ∑ v : Fin 13, (L3.filter fun b => v ∈ b).card
          = ∑ v : Fin 13, ∑ b ∈ L3, if v ∈ b then 1 else 0 := sum_congr rfl fun v _ => by rw [sum_boole, Nat.cast_id]
        _ = ∑ b ∈ L3, ∑ v : Fin 13, if v ∈ b then 1 else 0 := sum_comm
        _ = ∑ b ∈ L3, b.card := sum_congr rfl fun b _ => by rw [sum_boole, Nat.cast_id]; simp
    rw [h1, sum_congr rfl h3_L3, sum_const, smul_eq_mul, h12]
  have hsumP_eq12 : ∑ v ∈ P, d3 v = 12 := by
    have hsplit : ∑ v ∈ P, d3 v + ∑ v ∈ Q, d3 v = 36 := by
      rw [← sum_union hPQ_disj, hPQ_union]; exact hsum_d3
    have hsumQ : ∑ v ∈ Q, d3 v = 24 := by
      let Q3 := univ.filter fun v : Fin 13 => d3 v = 3
      let Q4 := univ.filter fun v : Fin 13 => d3 v = 4
      have hQ34_disj : Disjoint Q3 Q4 := disjoint_left.mpr fun v h1 h2 => by
        have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
      have hQ34_union : Q3 ∪ Q4 = Q := by
        ext v; simp only [Q3, Q4, Q, mem_union, mem_filter, mem_univ, true_and]
        have := hd4 v; omega
      have hQ4c : Q4.card = 3 := by
        have h := card_union_of_disjoint hQ34_disj; rw [hQ34_union, hQ7] at h
        change Q3.card = 4 at hn3_four; omega
      have h3s : ∑ v ∈ Q3, d3 v = Q3.card * 3 := by
        rw [sum_congr rfl fun v hv => (mem_filter.mp hv).2, sum_const, smul_eq_mul]
      have h4s : ∑ v ∈ Q4, d3 v = Q4.card * 4 := by
        rw [sum_congr rfl fun v hv => (mem_filter.mp hv).2, sum_const, smul_eq_mul]
      rw [← hQ34_union, sum_union hQ34_disj, h3s, h4s, hQ4c]
      change Q3.card = 4 at hn3_four; omega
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
  let rawK : Fin 6 → ℕ := fun i => (hstate_v (rawV i) (eP i).2).choose
  obtain ⟨π, hπ_inj, hπ_mono⟩ := sort_fin_perm 6 rawK
  let slotV : Fin 6 → Fin 13 := fun i => rawV (π i)
  let ks : Fin 6 → ℕ := fun i => rawK (π i)
  have hks_lt : ∀ i : Fin 6, ks i < 29 := fun i => (hstate_v (rawV (π i)) (eP (π i)).2).choose_spec.1
  have hd_eq : ∀ i : Fin 6, ((L.filter fun b => 3 ≤ b.card).filter fun b => slotV i ∈ b).card = stateDeg (ks i) :=
    fun i => ((hstate_v (rawV (π i)) (eP (π i)).2).choose_spec.2.1).symm
  have hu_bit : ∀ i : Fin 6, ∀ c : Fin 7, bitAt (stateU (ks i)) c.1 = decide (slotV i ∈ S (σ c)) :=
    fun i c => (hstate_v (rawV (π i)) (eP (π i)).2).choose_spec.2.2 c
  have hslot_inj : Function.Injective slotV := fun i j hij =>
    hπ_inj (eP.injective (Subtype.ext hij))
  have hslot_mem : ∀ v : Fin 13, ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 2 ↔ ∃ i : Fin 6, slotV i = v := by
    intro v; constructor
    · intro hdv
      have hvP : v ∈ P := mem_filter.mpr ⟨mem_univ _, hdv⟩
      have hπ_surj : Function.Surjective π := Finite.injective_iff_surjective.mp hπ_inj
      obtain ⟨i, hi⟩ := hπ_surj (eP.symm ⟨v, hvP⟩)
      exact ⟨i, by dsimp only [slotV, rawV]; rw [hi, Equiv.apply_symm_apply]⟩
    · rintro ⟨i, rfl⟩; exact (mem_filter.mp (eP (π i)).2).2
  have hsum_deg : stateDeg (ks 0) + stateDeg (ks 1) + stateDeg (ks 2) +
      stateDeg (ks 3) + stateDeg (ks 4) + stateDeg (ks 5) = 12 := by
    have hbij : ∑ i : Fin 6, stateDeg (ks i) = ∑ v ∈ P, d3 v := by
      refine sum_bij (fun i _ => slotV i) ?_ ?_ ?_ ?_
      · intro i _; exact (eP (π i)).2
      · intro i _ j _ h; exact hslot_inj h
      · intro v hvP; obtain ⟨i, hi⟩ := (hslot_mem v).mp (mem_filter.mp hvP).2; exact ⟨i, mem_univ _, hi⟩
      · intro i _; exact (hd_eq i).symm
    rw [Fin.sum_univ_six] at hbij; exact hbij.trans hsumP_eq12
  have hcnt_w : ∀ c : Fin 7, cntBit6 (stateU (ks 0)) (stateU (ks 1)) (stateU (ks 2))
      (stateU (ks 3)) (stateU (ks 4)) (stateU (ks 5)) c.1 = (S (σ c) ∩ P).card := by
    intro c
    have hbij : (univ.filter fun i : Fin 6 => bitAt (stateU (ks i)) c.1 = true).card = (S (σ c) ∩ P).card := by
      refine card_bij (fun i _ => slotV i) ?_ ?_ ?_
      · intro i hi
        have hb : bitAt (stateU (ks i)) c.1 = true := (mem_filter.mp hi).2
        rw [hu_bit i c] at hb
        exact mem_inter.mpr ⟨of_decide_eq_true hb, (eP (π i)).2⟩
      · intro i _ j _ h; exact hslot_inj h
      · intro v hv
        obtain ⟨hvS, hvP⟩ := mem_inter.mp hv
        obtain ⟨i, rfl⟩ := (hslot_mem v).mp (mem_filter.mp hvP).2
        exact ⟨i, mem_filter.mpr ⟨mem_univ _, (hu_bit i c).trans (decide_eq_true hvS)⟩, rfl⟩
    rw [← hbij, card_eq_sum_ones, sum_filter, Fin.sum_univ_six]
    unfold cntBit6; rfl
  have hcnt_both : ∀ c d : Fin 7, cntBoth6 (stateU (ks 0)) (stateU (ks 1)) (stateU (ks 2))
      (stateU (ks 3)) (stateU (ks 4)) (stateU (ks 5)) c.1 d.1 = (S (σ c) ∩ S (σ d) ∩ P).card := by
    intro c d
    have hbij : (univ.filter fun i : Fin 6 => (bitAt (stateU (ks i)) c.1 && bitAt (stateU (ks i)) d.1) = true).card =
        (S (σ c) ∩ S (σ d) ∩ P).card := by
      refine card_bij (fun i _ => slotV i) ?_ ?_ ?_
      · intro i hi
        have hb := (Bool.and_eq_true _ _).mp (mem_filter.mp hi).2
        exact mem_inter.mpr ⟨mem_inter.mpr ⟨of_decide_eq_true ((hu_bit i c).symm.trans hb.1),
          of_decide_eq_true ((hu_bit i d).symm.trans hb.2)⟩, (eP (π i)).2⟩
      · intro i _ j _ h; exact hslot_inj h
      · intro v hv
        obtain ⟨hcd, hvP⟩ := mem_inter.mp hv
        obtain ⟨hvc, hvd⟩ := mem_inter.mp hcd
        obtain ⟨i, rfl⟩ := (hslot_mem v).mp (mem_filter.mp hvP).2
        refine ⟨i, mem_filter.mpr ⟨mem_univ _, (Bool.and_eq_true _ _).mpr
          ⟨(hu_bit i c).trans (decide_eq_true hvc), (hu_bit i d).trans (decide_eq_true hvd)⟩⟩, rfl⟩
    rw [← hbij, card_eq_sum_ones, sum_filter, Fin.sum_univ_six]
    unfold cntBoth6; rfl
  have hS_inter_56_full : (S (σ 5) ∩ S (σ 6)).card ≤ 1 := by
    have h5c : (S (σ 5)).card = 3 := by rw [hScard]; simp [(hσ_lt5 5).not.mpr (by decide)]
    have h6c : (S (σ 6)).card = 3 := by rw [hScard]; simp [(hσ_lt5 6).not.mpr (by decide)]
    obtain ⟨A5, hA5c, hA5eq⟩ := single_triple_of_card3 L3 h3_L3 c3 S hc3 hS (σ 5) h5c
    obtain ⟨A6, hA6c, hA6eq⟩ := single_triple_of_card3 L3 h3_L3 c3 S hc3 hS (σ 6) h6c
    have hne : A5.1 ≠ A6.1 := fun h => by
      have : A5 = A6 := Subtype.ext h
      exact absurd (hσ_inj (hA5c.symm.trans ((congrArg c3 this).trans hA6c))) (by decide)
    rw [hA5eq, hA6eq]; exact hlin A5.1 (mem_filter.mp A5.2).1 A6.1 (mem_filter.mp A6.2).1 hne
  have hS_inter_56 : (S (σ 5) ∩ S (σ 6) ∩ P).card ≤ 1 :=
    (card_le_card inter_subset_left).trans hS_inter_56_full
  have hS_inter_cd : ∀ c d : Fin 7, c.1 < 5 ∧ 5 ≤ d.1 → (S (σ c) ∩ S (σ d) ∩ P).card ≤ 2 := by
    intro c d ⟨hc, hd⟩
    have hdc : (S (σ d)).card = 3 := by rw [hScard]; simp [(hσ_lt5 d).not.mpr (by omega)]
    have hcc : (S (σ c)).card = 6 := by rw [hScard]; simp [(hσ_lt5 c).mpr hc]
    obtain ⟨Ad, hAdc, hAdeq⟩ := single_triple_of_card3 L3 h3_L3 c3 S hc3 hS (σ d) hdc
    have hne : c3 Ad ≠ σ c := by rw [hAdc]; intro h; have := hσ_inj h; omega
    have hle := S_inter_single_le L L3 (filter_subset _ _) hlin c3 S hS (σ c) Ad hne
    have hcard2 : (L3.attach.filter fun A => c3 A = σ c).card = 2 := by
      have := col_class_card L3 h3_L3 c3 S hc3 hS (σ c); omega
    calc (S (σ c) ∩ S (σ d) ∩ P).card
        ≤ (S (σ c) ∩ S (σ d)).card := card_le_card inter_subset_left
      _ = (S (σ c) ∩ Ad.1).card := by rw [hAdeq]
      _ ≤ 2 := hle.trans (le_of_eq hcard2)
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
        have hxAB : x ∈ A.1 ∪ B.1 := hEq ▸ (hS (σ c) x).mpr ⟨C, hCc, hx⟩
        rcases mem_union.mp hxAB with hxA | hxB
        · left; by_contra hne; exact hc3 C A hne ⟨x, mem_inter.mpr ⟨hx, hxA⟩⟩ (hCc.trans hAc.symm)
        · right; by_contra hne; exact hc3 C B hne ⟨x, mem_inter.mpr ⟨hx, hxB⟩⟩ (hCc.trans hBc.symm)
      · rintro (rfl | rfl); exact hAc; exact hBc
    rw [hfilt, sum_pair hAB]
    have hSP : (S (σ c) ∩ P).card = (A.1 ∩ P).card + (B.1 ∩ P).card := by
      rw [hEq, union_inter_distrib_right, card_union_of_disjoint (hdisj.mono inter_subset_left inter_subset_left)]
    have hAQ : (A.1 ∩ P).card + (A.1 ∩ Q).card = 3 := by
      rw [← card_union_of_disjoint (hPQ_disj.mono inter_subset_right inter_subset_right),
          ← inter_union_distrib_left, hPQ_union, inter_univ, h3_L3 A.1 A.2]
    have hBQ : (B.1 ∩ P).card + (B.1 ∩ Q).card = 3 := by
      rw [← card_union_of_disjoint (hPQ_disj.mono inter_subset_right inter_subset_right),
          ← inter_union_distrib_left, hPQ_union, inter_univ, h3_L3 B.1 B.2]
    rw [hSP]
    have ha : (A.1 ∩ Q).card = 3 - (A.1 ∩ P).card := by omega
    have hb : (B.1 ∩ Q).card = 3 - (B.1 ∩ P).card := by omega
    rw [ha, hb]
    have h2 : ∀ a b : Fin 4, qPairs6 (a.1 + b.1) ≤ (3 - a.1) * (3 - a.1 - 1) / 2 + (3 - b.1) * (3 - b.1 - 1) / 2 := by decide
    exact h2 ⟨(A.1 ∩ P).card, by omega⟩ ⟨(B.1 ∩ P).card, by omega⟩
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
  have hqp_part : ∑ c : Fin 7, ∑ A ∈ L3.attach.filter (fun A => c3 A = σ c), (A.1 ∩ Q).card * ((A.1 ∩ Q).card - 1) / 2 =
      ∑ t ∈ L3, (t ∩ Q).card * ((t ∩ Q).card - 1) / 2 := by
    rw [← sum_biUnion]
    · refine sum_bij (fun A _ => A.1) ?_ ?_ ?_ ?_
      · intro A _; exact A.2
      · intro A _ B _ h; exact Subtype.ext h
      · intro b hb; refine ⟨⟨b, hb⟩, mem_biUnion.mpr ⟨σinv (c3 ⟨b, hb⟩), mem_univ _, mem_filter.mpr ⟨mem_attach _ _, (hσinv _).symm⟩⟩, rfl⟩
      · intro A _; rfl
    · intro c1 _ c2 _ hne
      exact disjoint_left.mpr fun A h1 h2 => hne (hσ_inj ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2))
  have hqp_total : qPairs6 (S (σ 0) ∩ P).card + qPairs6 (S (σ 1) ∩ P).card + qPairs6 (S (σ 2) ∩ P).card +
      qPairs6 (S (σ 3) ∩ P).card + qPairs6 (S (σ 4) ∩ P).card + qPairs3 (S (σ 5) ∩ P).card +
      qPairs3 (S (σ 6) ∩ P).card ≤ ∑ t ∈ L3, (t ∩ Q).card * ((t ∩ Q).card - 1) / 2 := by
    rw [← hqp_part, Fin.sum_univ_seven]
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
  have hqpb_le21 : ∑ t ∈ L3, (t ∩ Q).card * ((t ∩ Q).card - 1) / 2 ≤ 21 := by
    have hqpb := q_pairs_bound L hlin Q; rw [hQ7] at hqpb
    change 2 * ∑ t ∈ L3, (t ∩ Q).card * ((t ∩ Q).card - 1) / 2 ≤ 7 * (7 - 1) at hqpb; omega
  have hval : isValid6N4 (ks 0) (ks 1) (ks 2) (ks 3) (ks 4) (ks 5) = true := by
    unfold isValid6N4; dsimp only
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
    have h56b : Nat.ble (S (σ 5) ∩ S (σ 6) ∩ P).card 1 = true := (nat_ble_eq_true _ _).mpr hS_inter_56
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
    by_cases hcond : ((Nat.blt c.1 5 && Nat.beq (cntBit6 (stateU (ks 0)) (stateU (ks 1)) (stateU (ks 2)) (stateU (ks 3)) (stateU (ks 4)) (stateU (ks 5)) c.1) 0 &&
        slotHasW1 (stateU (ks 0)) (stateU (ks 1)) (stateU (ks 2)) (stateU (ks 3)) (stateU (ks 4)) (stateU (ks 5)) (stateU (ks i))) ||
        (Nat.blt c.1 3 && Nat.beq (cntBit6 (stateU (ks 0)) (stateU (ks 1)) (stateU (ks 2)) (stateU (ks 3)) (stateU (ks 4)) (stateU (ks 5)) 0) 0 &&
        Nat.beq (cntBit6 (stateU (ks 0)) (stateU (ks 1)) (stateU (ks 2)) (stateU (ks 3)) (stateU (ks 4)) (stateU (ks 5)) 1) 0 &&
        Nat.beq (cntBit6 (stateU (ks 0)) (stateU (ks 1)) (stateU (ks 2)) (stateU (ks 3)) (stateU (ks 4)) (stateU (ks 5)) 2) 0 &&
        Nat.beq (cntBit6 (stateU (ks 0)) (stateU (ks 1)) (stateU (ks 2)) (stateU (ks 3)) (stateU (ks 4)) (stateU (ks 5)) 3) 2 &&
        bitAt (stateU (ks i)) 3)) = true
    · rw [if_pos hcond]
      rcases (Bool.or_eq_true _ _).mp hcond with hdet1 | hm7
      · simp only [Bool.and_eq_true, nat_blt_eq_true, nat_beq_eq_true, hcnt_w c] at hdet1
        obtain ⟨⟨hclt5, hwz⟩, hsw1⟩ := hdet1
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
      · -- Deterministic Fano Mode 7: w[0]=w[1]=w[2]=0, w[3]=2, slot i in S_3, c < 3
        simp only [Bool.and_eq_true, nat_blt_eq_true, nat_beq_eq_true,
          hval_w0, hval_w1, hval_w2, hval_w3] at hm7
        obtain ⟨⟨⟨⟨⟨hclt3, hw0⟩, hw1⟩, hw2⟩, hw3⟩, hbi3⟩ := hm7
        have hS3_6 : (S (σ 3)).card = 6 := by rw [hScard]; simp [(hσ_lt5 3).mpr (by decide)]
        obtain ⟨A, B, hAB, hAc, hBc, hdisj, hEq⟩ := two_triples_of_card6 L3 h3_L3 c3 S hc3 hS (σ 3) hS3_6
        have hSP3 : (S (σ 3) ∩ P).card = (A.1 ∩ P).card + (B.1 ∩ P).card := by
          rw [hEq, union_inter_distrib_right, card_union_of_disjoint (hdisj.mono inter_subset_left inter_subset_left)]
        have hFano6 := hFano_w0 hw0
        have hqt_le6 : (L3.attach.filter fun C => c3 C = σ 3 ∧ C.1 ⊆ Q).card = 0 := by
          have h0 := hqt_col6 0 (by decide); have h1 := hqt_col6 1 (by decide); have h2 := hqt_col6 2 (by decide)
          rw [hw0] at h0; rw [hw1] at h1; rw [hw2] at h2
          have hq0 : qTri6 0 = 2 := by decide
          rw [hq0] at h0 h1 h2
          rw [← hqt_total, Fin.sum_univ_seven] at hFano6; omega
        have hAP_pos : 0 < (A.1 ∩ P).card := by
          by_contra h0
          have hAQ : A.1 ⊆ Q := hsub_of_inter0 A.1 (by omega)
          have hpos : 0 < (L3.attach.filter fun C => c3 C = σ 3 ∧ C.1 ⊆ Q).card :=
            card_pos.mpr ⟨A, mem_filter.mpr ⟨mem_attach _ _, hAc, hAQ⟩⟩
          omega
        have hBP_pos : 0 < (B.1 ∩ P).card := by
          by_contra h0
          have hBQ : B.1 ⊆ Q := hsub_of_inter0 B.1 (by omega)
          have hpos : 0 < (L3.attach.filter fun C => c3 C = σ 3 ∧ C.1 ⊆ Q).card :=
            card_pos.mpr ⟨B, mem_filter.mpr ⟨mem_attach _ _, hBc, hBQ⟩⟩
          omega
        have hvS3 : slotV i ∈ A.1 ∪ B.1 := hEq ▸ of_decide_eq_true ((hu_bit i 3).symm.trans hbi3)
        have hScz6 : (S (σ c)).card = 6 := by rw [hScard]; simp [(hσ_lt5 c).mpr (by omega)]
        have hwz : (S (σ c) ∩ P).card = 0 := by
          have hc012 : c.1 = 0 ∨ c.1 = 1 ∨ c.1 = 2 := by omega
          rcases hc012 with hc0 | hc1 | hc2
          · have : c = 0 := Fin.ext hc0; rwa [this]
          · have : c = 1 := Fin.ext hc1; rwa [this]
          · have : c = 2 := Fin.ext hc2; rwa [this]
        rcases mem_union.mp hvS3 with hvA | hvB
        · exact hit_of_two_Q_nbrs L L3 rfl h3_L3 S σ P Q hPQ_disj hPQ_union hQ7 (slotV i) A hvA (by omega) c hScz6 hwz
        · exact hit_of_two_Q_nbrs L L3 rfl h3_L3 S σ P Q hPQ_disj hPQ_union hQ7 (slotV i) B hvB (by omega) c hScz6 hwz
    · rw [if_neg hcond]; exact Nat.zero_le _
  have hm2_close : ∀ (i0 : Fin 6) (witFn : ℕ → ℕ),
      (S (σ 5) ∩ P).card = 1 → bitAt (stateU (ks i0)) 5 = true →
      (∀ c1 c2 : Fin 5, c1 < c2 → checkSched6 (ks 0) (ks 1) (ks 2) (ks 3) (ks 4) (ks 5)
        (witFn (pair10 c1.1 c2.1))
        (bonM1 (stateU (ks 0)) (stateU (ks 1)) (stateU (ks 2)) (stateU (ks 3)) (stateU (ks 4)) (stateU (ks 5)) i0.1 c1.1 c2.1) = true) →
      False := by
    intro i0 witFn hw5 hb5 hchk_fn
    have h5c : (S (σ 5)).card = 3 := by rw [hScard]; simp [(hσ_lt5 5).not.mpr (by decide)]
    obtain ⟨A5, _, hA5eq⟩ := single_triple_of_card3 L3 h3_L3 c3 S hc3 hS (σ 5) h5c
    have hvi0 : slotV i0 ∈ A5.1 := hA5eq ▸ of_decide_eq_true ((hu_bit i0 5).symm.trans hb5)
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
      (bonM1 (stateU (ks 0)) (stateU (ks 1)) (stateU (ks 2)) (stateU (ks 3)) (stateU (ks 4)) (stateU (ks 5)) i0.1 c1.1 c2.1)
      ?_ (witFn (pair10 c1.1 c2.1)) (hchk_fn c1 c2 h12lt)
    intro i c hnotS
    unfold bonM1
    by_cases hb : (Nat.beq i.1 i0.1 && (Nat.beq c.1 c1.1 || Nat.beq c.1 c2.1)) = true
    · rw [if_pos hb]
      simp only [Bool.and_eq_true, Bool.or_eq_true, nat_beq_eq_true] at hb
      have hi : i = i0 := Fin.ext hb.1
      have hqc : q ∈ S (σ c) := by
        rcases hb.2 with hc | hc
        · have : c = ⟨c1.1, by omega⟩ := Fin.ext hc; rw [this]; exact hqc1
        · have : c = ⟨c2.1, by omega⟩ := Fin.ext hc; rw [this]; exact hqc2
      rw [hi]; exact hit_ge_one_of_common_triple L (S (σ c)) (slotV i0) q A5.1 A5.2 hvi0 (hA5eq ▸ hq5) hqc
    · rw [if_neg hb]; exact hdet_bon i c hnotS
  have hm3_close : ∀ (i0 i1 : Fin 6) (witFn : ℕ → ℕ),
      (S (σ 5) ∩ P).card = 2 → (S (σ 6) ∩ P).card = 3 →
      bitAt (stateU (ks i0)) 5 = true → bitAt (stateU (ks i1)) 5 = true →
      (∀ c1 c2 : Fin 5, c1 < c2 → checkSched6 (ks 0) (ks 1) (ks 2) (ks 3) (ks 4) (ks 5)
        (witFn (pair10 c1.1 c2.1))
        (bonPair2 (stateU (ks 0)) (stateU (ks 1)) (stateU (ks 2)) (stateU (ks 3)) (stateU (ks 4)) (stateU (ks 5)) i0.1 i1.1 c1.1 c2.1) = true) →
      False := by
    intro i0 i1 witFn hw5 hw6 hb0 hb1 hchk_fn
    have h5c : (S (σ 5)).card = 3 := by rw [hScard]; simp [(hσ_lt5 5).not.mpr (by decide)]
    obtain ⟨A5, _, hA5eq⟩ := single_triple_of_card3 L3 h3_L3 c3 S hc3 hS (σ 5) h5c
    have hvi0 : slotV i0 ∈ A5.1 := hA5eq ▸ of_decide_eq_true ((hu_bit i0 5).symm.trans hb0)
    have hvi1 : slotV i1 ∈ A5.1 := hA5eq ▸ of_decide_eq_true ((hu_bit i1 5).symm.trans hb1)
    have hQ1 : (S (σ 5) ∩ Q).card = 1 := by
      have := card_union_of_disjoint (s := S (σ 5) ∩ P) (t := S (σ 5) ∩ Q)
        (hPQ_disj.mono inter_subset_right inter_subset_right)
      rw [← inter_union_distrib_left, hPQ_union, inter_univ, h5c] at this; omega
    obtain ⟨q, hq5Q⟩ := card_pos.mp (by omega : 0 < (S (σ 5) ∩ Q).card)
    obtain ⟨hq5, hqQ⟩ := mem_inter.mp hq5Q
    have hS6_subP : S (σ 6) ⊆ P := by
      have h6c : (S (σ 6)).card = 3 := by rw [hScard]; simp [(hσ_lt5 6).not.mpr (by decide)]
      have hEq : S (σ 6) ∩ P = S (σ 6) := eq_of_subset_of_card_le inter_subset_left (by omega)
      exact hEq ▸ inter_subset_right
    have hqnot6 : q ∉ S (σ 6) := fun h => disjoint_right.mp hPQ_disj hqQ (hS6_subP h)
    obtain ⟨c1, c2, h12lt, _, _, hqc1, hqc2⟩ := q_two_big_colors_of_not_small L3 c3 S hc3 hS σ hσ_inj
      q (mem_filter.mp hqQ).2 5 (Or.inl rfl) (Or.inr hqnot6)
    refine close_of_checkSched6 L hsize hlin hcov hb3 hMcore c3 S hc3 hS hScard σ hσ_inj hσ_lt5
      slotV ks hslot_mem hslot_inj hd_eq hu_bit
      (bonPair2 (stateU (ks 0)) (stateU (ks 1)) (stateU (ks 2)) (stateU (ks 3)) (stateU (ks 4)) (stateU (ks 5)) i0.1 i1.1 c1.1 c2.1)
      ?_ (witFn (pair10 c1.1 c2.1)) (hchk_fn c1 c2 h12lt)
    intro i c hnotS
    unfold bonPair2
    by_cases hb : ((Nat.beq i.1 i0.1 || Nat.beq i.1 i1.1) && (Nat.beq c.1 c1.1 || Nat.beq c.1 c2.1)) = true
    · rw [if_pos hb]
      simp only [Bool.and_eq_true, Bool.or_eq_true, nat_beq_eq_true] at hb
      have hvi : slotV i ∈ A5.1 := by
        rcases hb.1 with hi | hi
        · have : i = i0 := Fin.ext hi; rw [this]; exact hvi0
        · have : i = i1 := Fin.ext hi; rw [this]; exact hvi1
      have hqc : q ∈ S (σ c) := by
        rcases hb.2 with hc | hc
        · have : c = ⟨c1.1, by omega⟩ := Fin.ext hc; rw [this]; exact hqc1
        · have : c = ⟨c2.1, by omega⟩ := Fin.ext hc; rw [this]; exact hqc2
      exact hit_ge_one_of_common_triple L (S (σ c)) (slotV i) q A5.1 A5.2 hvi (hA5eq ▸ hq5) hqc
    · rw [if_neg hb]; exact hdet_bon i c hnotS
  by_cases hspec : isSpecKey (idx6 (ks 0) (ks 1) (ks 2) (ks 3) (ks 4) (ks 5)) = true
  · unfold isSpecKey at hspec
    simp only [Bool.or_eq_true, nat_beq_eq_true] at hspec
    rcases hspec with ((((heq | heq) | heq) | heq) | heq) | heq
    · -- M2 #0
      obtain ⟨hk0, hk1, hk2, hk3, hk4, hk5⟩ := idx6_inj _ _ _ _ _ _ m2_0_k0 m2_0_k1 m2_0_k2 m2_0_k3 m2_0_k4 m2_0_k5
        (hks_lt 0) (hks_lt 1) (hks_lt 2) (hks_lt 3) (hks_lt 4) (hks_lt 5)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (heq.trans (by decide))
      exact hm2_close 5 m2_0_wit (by rw [← hval_w5, hk0, hk1, hk2, hk3, hk4, hk5]; exact m2_0_props.1)
        (by rw [hk5]; exact m2_0_props.2) (fun c1 c2 h => by rw [hk0, hk1, hk2, hk3, hk4, hk5]; exact chk_m2_0 c1 c2 h)
    · -- M2 #1
      obtain ⟨hk0, hk1, hk2, hk3, hk4, hk5⟩ := idx6_inj _ _ _ _ _ _ m2_1_k0 m2_1_k1 m2_1_k2 m2_1_k3 m2_1_k4 m2_1_k5
        (hks_lt 0) (hks_lt 1) (hks_lt 2) (hks_lt 3) (hks_lt 4) (hks_lt 5)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (heq.trans (by decide))
      exact hm2_close 5 m2_1_wit (by rw [← hval_w5, hk0, hk1, hk2, hk3, hk4, hk5]; exact m2_1_props.1)
        (by rw [hk5]; exact m2_1_props.2) (fun c1 c2 h => by rw [hk0, hk1, hk2, hk3, hk4, hk5]; exact chk_m2_1 c1 c2 h)
    · -- M3 #0
      obtain ⟨hk0, hk1, hk2, hk3, hk4, hk5⟩ := idx6_inj _ _ _ _ _ _ m3_0_k0 m3_0_k1 m3_0_k2 m3_0_k3 m3_0_k4 m3_0_k5
        (hks_lt 0) (hks_lt 1) (hks_lt 2) (hks_lt 3) (hks_lt 4) (hks_lt 5)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (heq.trans (by decide))
      exact hm3_close 2 5 m3_0_wit
        (by rw [← hval_w5, hk0, hk1, hk2, hk3, hk4, hk5]; exact m3_0_props.1)
        (by rw [← hval_w6, hk0, hk1, hk2, hk3, hk4, hk5]; exact m3_0_props.2.1)
        (by rw [hk2]; exact m3_0_props.2.2.1)
        (by rw [hk5]; exact m3_0_props.2.2.2)
        (fun c1 c2 h => by rw [hk0, hk1, hk2, hk3, hk4, hk5]; exact chk_m3_0 c1 c2 h)
    · -- M3 #1
      obtain ⟨hk0, hk1, hk2, hk3, hk4, hk5⟩ := idx6_inj _ _ _ _ _ _ m3_1_k0 m3_1_k1 m3_1_k2 m3_1_k3 m3_1_k4 m3_1_k5
        (hks_lt 0) (hks_lt 1) (hks_lt 2) (hks_lt 3) (hks_lt 4) (hks_lt 5)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (heq.trans (by decide))
      exact hm3_close 2 3 m3_1_wit
        (by rw [← hval_w5, hk0, hk1, hk2, hk3, hk4, hk5]; exact m3_1_props.1)
        (by rw [← hval_w6, hk0, hk1, hk2, hk3, hk4, hk5]; exact m3_1_props.2.1)
        (by rw [hk2]; exact m3_1_props.2.2.1)
        (by rw [hk3]; exact m3_1_props.2.2.2)
        (fun c1 c2 h => by rw [hk0, hk1, hk2, hk3, hk4, hk5]; exact chk_m3_1 c1 c2 h)
    · -- M4
      obtain ⟨hk0, hk1, hk2, hk3, hk4, hk5⟩ := idx6_inj _ _ _ _ _ _ m4k0 m4k1 m4k2 m4k3 m4k4 m4k5
        (hks_lt 0) (hks_lt 1) (hks_lt 2) (hks_lt 3) (hks_lt 4) (hks_lt 5)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (heq.trans (by decide))
      obtain ⟨hw5m, _, hb_i0, hb_i1⟩ := m4_props
      have hw5 : (S (σ 5) ∩ P).card = 2 := by rw [← hval_w5, hk0, hk1, hk2, hk3, hk4, hk5]; exact hw5m
      have h5c : (S (σ 5)).card = 3 := by rw [hScard]; simp [(hσ_lt5 5).not.mpr (by decide)]
      obtain ⟨A5, _, hA5eq⟩ := single_triple_of_card3 L3 h3_L3 c3 S hc3 hS (σ 5) h5c
      have hvi0 : slotV 3 ∈ A5.1 := hA5eq ▸ of_decide_eq_true ((hu_bit 3 5).symm.trans (by rw [hk3]; exact hb_i0))
      have hvi1 : slotV 5 ∈ A5.1 := hA5eq ▸ of_decide_eq_true ((hu_bit 5 5).symm.trans (by rw [hk5]; exact hb_i1))
      have hQ1 : (S (σ 5) ∩ Q).card = 1 := by
        have := card_union_of_disjoint (s := S (σ 5) ∩ P) (t := S (σ 5) ∩ Q)
          (hPQ_disj.mono inter_subset_right inter_subset_right)
        rw [← inter_union_distrib_left, hPQ_union, inter_univ, h5c] at this; omega
      obtain ⟨q, hq5Q⟩ := card_pos.mp (by omega : 0 < (S (σ 5) ∩ Q).card)
      obtain ⟨hq5, hqQ⟩ := mem_inter.mp hq5Q
      have hqA5 : q ∈ A5.1 := hA5eq ▸ hq5
      by_cases hq6 : q ∈ S (σ 6)
      · obtain ⟨cb, hqcb⟩ := q_one_big_color L3 c3 S hc3 hS σ hσ_inj q (mem_filter.mp hqQ).2
        have hchk : checkSched6 (ks 0) (ks 1) (ks 2) (ks 3) (ks 4) (ks 5) (m4CbWit cb.1)
            (bonPair2 (stateU (ks 0)) (stateU (ks 1)) (stateU (ks 2)) (stateU (ks 3)) (stateU (ks 4)) (stateU (ks 5)) 3 5 6 cb.1) = true := by
          rw [hk0, hk1, hk2, hk3, hk4, hk5]; exact chk_m4_cb cb
        refine close_of_checkSched6 L hsize hlin hcov hb3 hMcore c3 S hc3 hS hScard σ hσ_inj hσ_lt5
          slotV ks hslot_mem hslot_inj hd_eq hu_bit
          (bonPair2 (stateU (ks 0)) (stateU (ks 1)) (stateU (ks 2)) (stateU (ks 3)) (stateU (ks 4)) (stateU (ks 5)) 3 5 6 cb.1)
          ?_ (m4CbWit cb.1) hchk
        intro i c hnotS
        unfold bonPair2
        by_cases hb : ((Nat.beq i.1 3 || Nat.beq i.1 5) && (Nat.beq c.1 6 || Nat.beq c.1 cb.1)) = true
        · rw [if_pos hb]
          simp only [Bool.and_eq_true, Bool.or_eq_true, nat_beq_eq_true] at hb
          have hvi : slotV i ∈ A5.1 := by
            rcases hb.1 with hi | hi
            · have : i = 3 := Fin.ext hi; rw [this]; exact hvi0
            · have : i = 5 := Fin.ext hi; rw [this]; exact hvi1
          have hqc : q ∈ S (σ c) := by
            rcases hb.2 with hc | hc
            · have : c = 6 := Fin.ext hc; rw [this]; exact hq6
            · have : c = ⟨cb.1, by omega⟩ := Fin.ext hc; rw [this]; exact hqcb
          exact hit_ge_one_of_common_triple L (S (σ c)) (slotV i) q A5.1 A5.2 hvi hqA5 hqc
        · rw [if_neg hb]; exact hdet_bon i c hnotS
      · obtain ⟨c1, c2, h12lt, _, _, hqc1, hqc2⟩ := q_two_big_colors_of_not_small L3 c3 S hc3 hS σ hσ_inj
          q (mem_filter.mp hqQ).2 5 (Or.inl rfl) (Or.inr hq6)
        have hchk : checkSched6 (ks 0) (ks 1) (ks 2) (ks 3) (ks 4) (ks 5) (m4P10Wit (pair10 c1.1 c2.1))
            (bonPair2 (stateU (ks 0)) (stateU (ks 1)) (stateU (ks 2)) (stateU (ks 3)) (stateU (ks 4)) (stateU (ks 5)) 3 5 c1.1 c2.1) = true := by
          rw [hk0, hk1, hk2, hk3, hk4, hk5]; exact chk_m4_pair c1 c2 h12lt
        refine close_of_checkSched6 L hsize hlin hcov hb3 hMcore c3 S hc3 hS hScard σ hσ_inj hσ_lt5
          slotV ks hslot_mem hslot_inj hd_eq hu_bit
          (bonPair2 (stateU (ks 0)) (stateU (ks 1)) (stateU (ks 2)) (stateU (ks 3)) (stateU (ks 4)) (stateU (ks 5)) 3 5 c1.1 c2.1)
          ?_ (m4P10Wit (pair10 c1.1 c2.1)) hchk
        intro i c hnotS
        unfold bonPair2
        by_cases hb : ((Nat.beq i.1 3 || Nat.beq i.1 5) && (Nat.beq c.1 c1.1 || Nat.beq c.1 c2.1)) = true
        · rw [if_pos hb]
          simp only [Bool.and_eq_true, Bool.or_eq_true, nat_beq_eq_true] at hb
          have hvi : slotV i ∈ A5.1 := by
            rcases hb.1 with hi | hi
            · have : i = 3 := Fin.ext hi; rw [this]; exact hvi0
            · have : i = 5 := Fin.ext hi; rw [this]; exact hvi1
          have hqc : q ∈ S (σ c) := by
            rcases hb.2 with hc | hc
            · have : c = ⟨c1.1, by omega⟩ := Fin.ext hc; rw [this]; exact hqc1
            · have : c = ⟨c2.1, by omega⟩ := Fin.ext hc; rw [this]; exact hqc2
          exact hit_ge_one_of_common_triple L (S (σ c)) (slotV i) q A5.1 A5.2 hvi hqA5 hqc
        · rw [if_neg hb]; exact hdet_bon i c hnotS
    · -- M8: unique tuple ks = [19,26,26,27,27,28], w = (0,0,1,1,4,3,3), S_4 cap P = {slotV 1..4}
      obtain ⟨hk0, hk1, hk2, hk3, hk4, hk5⟩ := idx6_inj _ _ _ _ _ _ m8k0 m8k1 m8k2 m8k3 m8k4 m8k5
        (hks_lt 0) (hks_lt 1) (hks_lt 2) (hks_lt 3) (hks_lt 4) (hks_lt 5)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (heq.trans (by decide))
      obtain ⟨hw0m, hw1m, hw4m, hw5m, hw6m, hb1, hb2, hb3', hb4⟩ := m8_props
      have hw0 : (S (σ 0) ∩ P).card = 0 := by rw [← hval_w0, hk0, hk1, hk2, hk3, hk4, hk5]; exact hw0m
      have hw1 : (S (σ 1) ∩ P).card = 0 := by rw [← hval_w1, hk0, hk1, hk2, hk3, hk4, hk5]; exact hw1m
      have hw4 : (S (σ 4) ∩ P).card = 4 := by rw [← hval_w4, hk0, hk1, hk2, hk3, hk4, hk5]; exact hw4m
      have hw5 : (S (σ 5) ∩ P).card = 3 := by rw [← hval_w5, hk0, hk1, hk2, hk3, hk4, hk5]; exact hw5m
      have hw6 : (S (σ 6) ∩ P).card = 3 := by rw [← hval_w6, hk0, hk1, hk2, hk3, hk4, hk5]; exact hw6m
      have hS4_6 : (S (σ 4)).card = 6 := by rw [hScard]; simp [(hσ_lt5 4).mpr (by decide)]
      obtain ⟨A, B, _, _, _, hdisj, hEq⟩ := two_triples_of_card6 L3 h3_L3 c3 S hc3 hS (σ 4) hS4_6
      have hSP4 : (S (σ 4) ∩ P).card = (A.1 ∩ P).card + (B.1 ∩ P).card := by
        rw [hEq, union_inter_distrib_right, card_union_of_disjoint (hdisj.mono inter_subset_left inter_subset_left)]
      have hS4P_eq : S (σ 4) ∩ P = {slotV 1, slotV 2, slotV 3, slotV 4} := by
        have hsub : ({slotV 1, slotV 2, slotV 3, slotV 4} : Finset (Fin 13)) ⊆ S (σ 4) ∩ P := by
          intro x hx; simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl
          · exact mem_inter.mpr ⟨of_decide_eq_true ((hu_bit 1 4).symm.trans (by rw [hk1]; exact hb1)), (eP (π 1)).2⟩
          · exact mem_inter.mpr ⟨of_decide_eq_true ((hu_bit 2 4).symm.trans (by rw [hk2]; exact hb2)), (eP (π 2)).2⟩
          · exact mem_inter.mpr ⟨of_decide_eq_true ((hu_bit 3 4).symm.trans (by rw [hk3]; exact hb3')), (eP (π 3)).2⟩
          · exact mem_inter.mpr ⟨of_decide_eq_true ((hu_bit 4 4).symm.trans (by rw [hk4]; exact hb4)), (eP (π 4)).2⟩
        have h4 : ({slotV 1, slotV 2, slotV 3, slotV 4} : Finset (Fin 13)).card = 4 := by
          have h12 : slotV 1 ≠ slotV 2 := fun h => absurd (hslot_inj h) (by decide)
          have h13 : slotV 1 ≠ slotV 3 := fun h => absurd (hslot_inj h) (by decide)
          have h14 : slotV 1 ≠ slotV 4 := fun h => absurd (hslot_inj h) (by decide)
          have h23 : slotV 2 ≠ slotV 3 := fun h => absurd (hslot_inj h) (by decide)
          have h24 : slotV 2 ≠ slotV 4 := fun h => absurd (hslot_inj h) (by decide)
          have h34 : slotV 3 ≠ slotV 4 := fun h => absurd (hslot_inj h) (by decide)
          simp [card_insert_of_notMem, h12, h13, h14, h23, h24, h34]
        exact (eq_of_subset_of_card_le hsub (by omega)).symm
      have hclose_31 : ∀ T : ↑L3, T.1 ⊆ S (σ 4) → (T.1 ∩ P).card = 1 → False := by
        intro T hTsub hTP1
        obtain ⟨x, hxTP⟩ := card_pos.mp (by omega : 0 < (T.1 ∩ P).card)
        have hx4 : x ∈ S (σ 4) ∩ P := mem_inter.mpr ⟨hTsub (mem_inter.mp hxTP).1, (mem_inter.mp hxTP).2⟩
        rw [hS4P_eq] at hx4; simp only [mem_insert, mem_singleton] at hx4
        have hex_j : ∃ j : Fin 4, slotV ⟨j.1 + 1, by omega⟩ = x := by
          rcases hx4 with rfl | rfl | rfl | rfl
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
          · exact ⟨2, rfl⟩
          · exact ⟨3, rfl⟩
        obtain ⟨j, hjx⟩ := hex_j
        have hvT : slotV ⟨j.1 + 1, by omega⟩ ∈ T.1 := hjx ▸ (mem_inter.mp hxTP).1
        have hchk : checkSched6 (ks 0) (ks 1) (ks 2) (ks 3) (ks 4) (ks 5) (m8_31_wit j.1)
            (bonM1 (stateU (ks 0)) (stateU (ks 1)) (stateU (ks 2)) (stateU (ks 3)) (stateU (ks 4)) (stateU (ks 5)) (j.1 + 1) 0 1) = true := by
          rw [hk0, hk1, hk2, hk3, hk4, hk5]; exact chk_m8_31 j
        refine close_of_checkSched6 L hsize hlin hcov hb3 hMcore c3 S hc3 hS hScard σ hσ_inj hσ_lt5
          slotV ks hslot_mem hslot_inj hd_eq hu_bit
          (bonM1 (stateU (ks 0)) (stateU (ks 1)) (stateU (ks 2)) (stateU (ks 3)) (stateU (ks 4)) (stateU (ks 5)) (j.1 + 1) 0 1)
          ?_ (m8_31_wit j.1) hchk
        intro i c hnotS
        unfold bonM1
        by_cases hb : (Nat.beq i.1 (j.1 + 1) && (Nat.beq c.1 0 || Nat.beq c.1 1)) = true
        · rw [if_pos hb]
          simp only [Bool.and_eq_true, Bool.or_eq_true, nat_beq_eq_true] at hb
          have hi : i = ⟨j.1 + 1, by omega⟩ := Fin.ext hb.1
          rw [hi]
          rcases hb.2 with hc | hc
          · have hce : c = 0 := Fin.ext hc; subst hce
            exact hit_of_two_Q_nbrs L L3 rfl h3_L3 S σ P Q hPQ_disj hPQ_union hQ7 _ T hvT (le_of_eq hTP1) 0
              (by rw [hScard]; simp [(hσ_lt5 0).mpr (by decide)]) hw0
          · have hce : c = 1 := Fin.ext hc; subst hce
            exact hit_of_two_Q_nbrs L L3 rfl h3_L3 S σ P Q hPQ_disj hPQ_union hQ7 _ T hvT (le_of_eq hTP1) 1
              (by rw [hScard]; simp [(hσ_lt5 1).mpr (by decide)]) hw1
        · rw [if_neg hb]; exact hdet_bon i c hnotS
      have hAP_le3 : (A.1 ∩ P).card ≤ 3 := (card_le_card inter_subset_left).trans (le_of_eq (h3_L3 A.1 A.2))
      have hBP_le3 : (B.1 ∩ P).card ≤ 3 := (card_le_card inter_subset_left).trans (le_of_eq (h3_L3 B.1 B.2))
      by_cases hA1 : (A.1 ∩ P).card = 1
      · exact hclose_31 A (hEq ▸ subset_union_left) hA1
      · by_cases hB1 : (B.1 ∩ P).card = 1
        · exact hclose_31 B (hEq ▸ subset_union_right) hB1
        · have hA2 : (A.1 ∩ P).card = 2 := by omega
          have hAQ1 : (A.1 ∩ Q).card = 1 := by
            have := card_union_of_disjoint (s := A.1 ∩ P) (t := A.1 ∩ Q)
              (hPQ_disj.mono inter_subset_right inter_subset_right)
            rw [← inter_union_distrib_left, hPQ_union, inter_univ, h3_L3 A.1 A.2] at this; omega
          obtain ⟨q, hqAQ⟩ := card_pos.mp (by omega : 0 < (A.1 ∩ Q).card)
          obtain ⟨hqA, hqQ⟩ := mem_inter.mp hqAQ
          have hS5_subP : S (σ 5) ⊆ P := by
            have h5c : (S (σ 5)).card = 3 := by rw [hScard]; simp [(hσ_lt5 5).not.mpr (by decide)]
            have hEq5 : S (σ 5) ∩ P = S (σ 5) := eq_of_subset_of_card_le inter_subset_left (by omega)
            exact hEq5 ▸ inter_subset_right
          have hS6_subP : S (σ 6) ⊆ P := by
            have h6c : (S (σ 6)).card = 3 := by rw [hScard]; simp [(hσ_lt5 6).not.mpr (by decide)]
            have hEq6 : S (σ 6) ∩ P = S (σ 6) := eq_of_subset_of_card_le inter_subset_left (by omega)
            exact hEq6 ▸ inter_subset_right
          have hq_notP : q ∉ P := disjoint_right.mp hPQ_disj hqQ
          obtain ⟨c1, c2, h12lt, hc1ne, hc2ne, hqc1, hqc2⟩ := q_two_big_colors_of_not_small L3 c3 S hc3 hS σ hσ_inj
            q (mem_filter.mp hqQ).2 4 (Or.inr fun h => hq_notP (hS5_subP h)) (Or.inr fun h => hq_notP (hS6_subP h))
          let c1' : Fin 4 := ⟨c1.1, by omega⟩
          let c2' : Fin 4 := ⟨c2.1, by omega⟩
          have hc12' : c1' < c2' := h12lt
          obtain ⟨x, hxAP, y, hyAP, hxy⟩ := one_lt_card.mp (by omega : 1 < (A.1 ∩ P).card)
          have hmem4 : ∀ z ∈ A.1 ∩ P, ∃ j : Fin 4, slotV ⟨j.1 + 1, by omega⟩ = z := by
            intro z hz
            have hz4 : z ∈ S (σ 4) ∩ P := mem_inter.mpr ⟨hEq ▸ mem_union_left _ (mem_inter.mp hz).1, (mem_inter.mp hz).2⟩
            rw [hS4P_eq] at hz4; simp only [mem_insert, mem_singleton] at hz4
            rcases hz4 with rfl | rfl | rfl | rfl
            · exact ⟨0, rfl⟩
            · exact ⟨1, rfl⟩
            · exact ⟨2, rfl⟩
            · exact ⟨3, rfl⟩
          obtain ⟨jx, hjx⟩ := hmem4 x hxAP
          obtain ⟨jy, hjy⟩ := hmem4 y hyAP
          have hjne : jx ≠ jy := fun h => hxy (hjx.symm.trans ((congrArg (fun j : Fin 4 => slotV ⟨j.1 + 1, by omega⟩) h).trans hjy))
          have hpair_ord : ∃ a b : Fin 4, a < b ∧ slotV ⟨a.1 + 1, by omega⟩ ∈ A.1 ∧ slotV ⟨b.1 + 1, by omega⟩ ∈ A.1 := by
            rcases lt_or_gt_of_ne hjne with hlt | hgt
            · exact ⟨jx, jy, hlt, hjx ▸ (mem_inter.mp hxAP).1, hjy ▸ (mem_inter.mp hyAP).1⟩
            · exact ⟨jy, jx, hgt, hjy ▸ (mem_inter.mp hyAP).1, hjx ▸ (mem_inter.mp hxAP).1⟩
          obtain ⟨a, b, hab, hva, hvb⟩ := hpair_ord
          have hchk : checkSched6 (ks 0) (ks 1) (ks 2) (ks 3) (ks 4) (ks 5) (m8_22_wit (pair6 a.1 b.1 * 6 + pair6 c1'.1 c2'.1))
              (bonPair2 (stateU (ks 0)) (stateU (ks 1)) (stateU (ks 2)) (stateU (ks 3)) (stateU (ks 4)) (stateU (ks 5)) (a.1 + 1) (b.1 + 1) c1'.1 c2'.1) = true := by
            rw [hk0, hk1, hk2, hk3, hk4, hk5]; exact chk_m8_22 a b hab c1' c2' hc12'
          refine close_of_checkSched6 L hsize hlin hcov hb3 hMcore c3 S hc3 hS hScard σ hσ_inj hσ_lt5
            slotV ks hslot_mem hslot_inj hd_eq hu_bit
            (bonPair2 (stateU (ks 0)) (stateU (ks 1)) (stateU (ks 2)) (stateU (ks 3)) (stateU (ks 4)) (stateU (ks 5)) (a.1 + 1) (b.1 + 1) c1'.1 c2'.1)
            ?_ (m8_22_wit (pair6 a.1 b.1 * 6 + pair6 c1'.1 c2'.1)) hchk
          intro i c hnotS
          unfold bonPair2
          by_cases hb : ((Nat.beq i.1 (a.1 + 1) || Nat.beq i.1 (b.1 + 1)) && (Nat.beq c.1 c1'.1 || Nat.beq c.1 c2'.1)) = true
          · rw [if_pos hb]
            simp only [Bool.and_eq_true, Bool.or_eq_true, nat_beq_eq_true] at hb
            have hvi : slotV i ∈ A.1 := by
              rcases hb.1 with hi | hi
              · have : i = ⟨a.1 + 1, by omega⟩ := Fin.ext hi; rw [this]; exact hva
              · have : i = ⟨b.1 + 1, by omega⟩ := Fin.ext hi; rw [this]; exact hvb
            have hqc : q ∈ S (σ c) := by
              rcases hb.2 with hc | hc
              · have : c = ⟨c1.1, by omega⟩ := Fin.ext hc; rw [this]; exact hqc1
              · have : c = ⟨c2.1, by omega⟩ := Fin.ext hc; rw [this]; exact hqc2
            exact hit_ge_one_of_common_triple L (S (σ c)) (slotV i) q A.1 A.2 hvi hqA hqc
          · rw [if_neg hb]; exact hdet_bon i c hnotS
  · have hnotSpec : isSpecKey (idx6 (ks 0) (ks 1) (ks 2) (ks 3) (ks 4) (ks 5)) = false :=
      Bool.eq_false_iff.mpr hspec
    rcases chk_all (ks 0) (ks 1) (ks 2) (ks 3) (ks 4) (ks 5)
      (hπ_mono 0 1 (by decide)) (hπ_mono 1 2 (by decide)) (hπ_mono 2 3 (by decide))
      (hπ_mono 3 4 (by decide)) (hπ_mono 4 5 (by decide)) (hks_lt 5) hval hnotSpec with ⟨w, hw⟩ | ⟨m, hm1⟩
    · exact close_of_checkSched6 L hsize hlin hcov hb3 hMcore c3 S hc3 hS hScard σ hσ_inj hσ_lt5
        slotV ks hslot_mem hslot_inj hd_eq hu_bit
        (detZeroBon (stateU (ks 0)) (stateU (ks 1)) (stateU (ks 2)) (stateU (ks 3)) (stateU (ks 4)) (stateU (ks 5)))
        hdet_bon w hw
    · -- Mode 1 / Mode 1Q
      unfold chkM1 at hm1; dsimp only at hm1
      simp only [Bool.and_eq_true, nat_beq_eq_true, nat_blt_eq_true,
        hval_w0, hval_w1, hval_w2, hval_w3, hval_w4, hval_w5, hval_w6] at hm1
      obtain ⟨⟨⟨⟨⟨⟨hw5, hw6⟩, hc0_lt5⟩, hi0_lt6⟩, hbit_i0⟩, hcond_w⟩, hall_c1⟩ := hm1
      let c0 : Fin 7 := ⟨(m % 64) / 8, by omega⟩
      let i0 : Fin 6 := ⟨m % 8, hi0_lt6⟩
      have hwc0_eq : cntBit6 (stateU (ks 0)) (stateU (ks 1)) (stateU (ks 2)) (stateU (ks 3)) (stateU (ks 4)) (stateU (ks 5)) ((m % 64) / 8) =
          (S (σ c0) ∩ P).card := hcnt_w c0
      have hbi0 : bitAt (stateU (ks i0)) c0.1 = true := by
        have hm : (match i0.1 with | 0 => stateU (ks 0) | 1 => stateU (ks 1) | 2 => stateU (ks 2) | 3 => stateU (ks 3) | 4 => stateU (ks 4) | _ => stateU (ks 5)) = stateU (ks i0) :=
          E19H1P6Shared.fin6_match (fun j => stateU (ks j)) i0
        change bitAt (match i0.1 with | 0 => stateU (ks 0) | 1 => stateU (ks 1) | 2 => stateU (ks 2) | 3 => stateU (ks 3) | 4 => stateU (ks 4) | _ => stateU (ks 5)) c0.1 = true at hbit_i0
        rwa [hm] at hbit_i0
      have hvi0_S : slotV i0 ∈ S (σ c0) := of_decide_eq_true ((hu_bit i0 c0).symm.trans hbi0)
      obtain ⟨T, hTc0, hvi0_T⟩ := (hS (σ c0) (slotV i0)).mp hvi0_S
      have hTP_le2 : (T.1 ∩ P).card ≤ 2 := by
        by_cases hisQ : m / 64 = 0
        · rw [if_pos hisQ] at hcond_w
          simp only [Bool.or_eq_true, nat_beq_eq_true, hwc0_eq] at hcond_w
          have hsub : T.1 ∩ P ⊆ S (σ c0) ∩ P :=
            inter_subset_inter_right fun x hx => (hS (σ c0) x).mpr ⟨T, hTc0, hx⟩
          have hle := card_le_card hsub; omega
        · rw [if_neg hisQ] at hcond_w
          simp only [Bool.and_eq_true, nat_beq_eq_true, nat_ble_eq_true, hwc0_eq] at hcond_w
          obtain ⟨hwc0_3, hqp_ge20⟩ := hcond_w
          by_contra hgt2
          have hTP3 : (T.1 ∩ P).card = 3 := by
            have hle : (T.1 ∩ P).card ≤ 3 := (card_le_card inter_subset_left).trans (le_of_eq (h3_L3 T.1 T.2))
            omega
          have hSc0_6 : (S (σ c0)).card = 6 := by rw [hScard]; simp [(hσ_lt5 c0).mpr hc0_lt5]
          obtain ⟨A, B, hAB, hAc, hBc, hdisj, hEq⟩ := two_triples_of_card6 L3 h3_L3 c3 S hc3 hS (σ c0) hSc0_6
          have hfilt : (L3.attach.filter fun C => c3 C = σ c0) = {A, B} := by
            ext C; simp only [mem_filter, mem_attach, true_and, mem_insert, mem_singleton]
            constructor
            · intro hCc
              have h3 : (C.1).card = 3 := h3_L3 C.1 C.2
              obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < C.1.card)
              have hxAB : x ∈ A.1 ∪ B.1 := hEq ▸ (hS (σ c0) x).mpr ⟨C, hCc, hx⟩
              rcases mem_union.mp hxAB with hxA | hxB
              · left; by_contra hne; exact hc3 C A hne ⟨x, mem_inter.mpr ⟨hx, hxA⟩⟩ (hCc.trans hAc.symm)
              · right; by_contra hne; exact hc3 C B hne ⟨x, mem_inter.mpr ⟨hx, hxB⟩⟩ (hCc.trans hBc.symm)
            · rintro (rfl | rfl); exact hAc; exact hBc
          have hT_mem : T = A ∨ T = B := by
            have hmem : T ∈ (L3.attach.filter fun C => c3 C = σ c0) := mem_filter.mpr ⟨mem_attach _ _, hTc0⟩
            rw [hfilt, mem_insert, mem_singleton] at hmem; exact hmem
          have hSP : (S (σ c0) ∩ P).card = (A.1 ∩ P).card + (B.1 ∩ P).card := by
            rw [hEq, union_inter_distrib_right, card_union_of_disjoint (hdisj.mono inter_subset_left inter_subset_left)]
          have hAQ : (A.1 ∩ P).card + (A.1 ∩ Q).card = 3 := by
            rw [← card_union_of_disjoint (hPQ_disj.mono inter_subset_right inter_subset_right),
                ← inter_union_distrib_left, hPQ_union, inter_univ, h3_L3 A.1 A.2]
          have hBQ : (B.1 ∩ P).card + (B.1 ∩ Q).card = 3 := by
            rw [← card_union_of_disjoint (hPQ_disj.mono inter_subset_right inter_subset_right),
                ← inter_union_distrib_left, hPQ_union, inter_univ, h3_L3 B.1 B.2]
          have hcol_ge3 : qPairs6 (S (σ c0) ∩ P).card + 2 ≤
              ∑ C ∈ L3.attach.filter (fun C => c3 C = σ c0), (C.1 ∩ Q).card * ((C.1 ∩ Q).card - 1) / 2 := by
            rw [hfilt, sum_pair hAB, hwc0_3]
            have hq3 : qPairs6 3 = 1 := by decide
            rw [hq3]
            rcases hT_mem with rfl | rfl
            · have hBQ3 : (B.1 ∩ Q).card = 3 := by omega
              rw [hBQ3]; omega
            · have hAQ3 : (A.1 ∩ Q).card = 3 := by omega
              rw [hAQ3]; omega
          have hsum_extra : qPairs6 (S (σ 0) ∩ P).card + qPairs6 (S (σ 1) ∩ P).card + qPairs6 (S (σ 2) ∩ P).card +
              qPairs6 (S (σ 3) ∩ P).card + qPairs6 (S (σ 4) ∩ P).card + qPairs3 (S (σ 5) ∩ P).card +
              qPairs3 (S (σ 6) ∩ P).card + 2 ≤ ∑ t ∈ L3, (t ∩ Q).card * ((t ∩ Q).card - 1) / 2 := by
            rw [← hqp_part, Fin.sum_univ_seven]
            have h0 := hqp_col6 0 (by decide); have h1 := hqp_col6 1 (by decide); have h2 := hqp_col6 2 (by decide)
            have h3 := hqp_col6 3 (by decide); have h4 := hqp_col6 4 (by decide)
            have h5 := hqp_col3 5 (by decide); have h6 := hqp_col3 6 (by decide)
            have hc0_lt5' : c0.1 < 5 := hc0_lt5
            have hc0_cases : c0.1 = 0 ∨ c0.1 = 1 ∨ c0.1 = 2 ∨ c0.1 = 3 ∨ c0.1 = 4 := by omega
            rcases hc0_cases with hc | hc | hc | hc | hc
            · have : c0 = 0 := Fin.ext hc; rw [this] at hcol_ge3; omega
            · have : c0 = 1 := Fin.ext hc; rw [this] at hcol_ge3; omega
            · have : c0 = 2 := Fin.ext hc; rw [this] at hcol_ge3; omega
            · have : c0 = 3 := Fin.ext hc; rw [this] at hcol_ge3; omega
            · have : c0 = 4 := Fin.ext hc; rw [this] at hcol_ge3; omega
          omega
      have hTQ_pos : 0 < (T.1 ∩ Q).card := by
        have hsplit : (T.1 ∩ P).card + (T.1 ∩ Q).card = 3 := by
          rw [← card_union_of_disjoint (hPQ_disj.mono inter_subset_right inter_subset_right),
              ← inter_union_distrib_left, hPQ_union, inter_univ, h3_L3 T.1 T.2]
        omega
      obtain ⟨q, hqTQ⟩ := card_pos.mp hTQ_pos
      obtain ⟨hqT, hqQ⟩ := mem_inter.mp hqTQ
      have hS5_subP : S (σ 5) ⊆ P := by
        have h5c : (S (σ 5)).card = 3 := by rw [hScard]; simp [(hσ_lt5 5).not.mpr (by decide)]
        have hEq : S (σ 5) ∩ P = S (σ 5) := eq_of_subset_of_card_le inter_subset_left (by omega)
        exact hEq ▸ inter_subset_right
      have hS6_subP : S (σ 6) ⊆ P := by
        have h6c : (S (σ 6)).card = 3 := by rw [hScard]; simp [(hσ_lt5 6).not.mpr (by decide)]
        have hEq : S (σ 6) ∩ P = S (σ 6) := eq_of_subset_of_card_le inter_subset_left (by omega)
        exact hEq ▸ inter_subset_right
      have hq_notP : q ∉ P := disjoint_right.mp hPQ_disj hqQ
      obtain ⟨c1, c2, h12lt, hc1ne, hc2ne, hqc1, hqc2⟩ := q_two_big_colors_of_not_small L3 c3 S hc3 hS σ hσ_inj
        q (mem_filter.mp hqQ).2 c0 (Or.inr fun h => hq_notP (hS5_subP h)) (Or.inr fun h => hq_notP (hS6_subP h))
      have hchk1 := allRange_spec 0 5 _ hall_c1 c1.1 (Nat.zero_le _) c1.2
      change c1.1 ≠ (m % 64) / 8 at hc1ne
      rw [if_neg hc1ne] at hchk1
      have hchk2 := allRange_spec (c1.1 + 1) 5 _ hchk1 c2.1 (by exact h12lt) c2.2
      change c2.1 ≠ (m % 64) / 8 at hc2ne
      rw [if_neg hc2ne] at hchk2
      refine close_of_checkSched6 L hsize hlin hcov hb3 hMcore c3 S hc3 hS hScard σ hσ_inj hσ_lt5
        slotV ks hslot_mem hslot_inj hd_eq hu_bit
        (bonM1 (stateU (ks 0)) (stateU (ks 1)) (stateU (ks 2)) (stateU (ks 3)) (stateU (ks 4)) (stateU (ks 5)) i0.1 c1.1 c2.1)
        ?_ _ hchk2
      intro i c hnotS
      unfold bonM1
      by_cases hb : (Nat.beq i.1 i0.1 && (Nat.beq c.1 c1.1 || Nat.beq c.1 c2.1)) = true
      · rw [if_pos hb]
        simp only [Bool.and_eq_true, Bool.or_eq_true, nat_beq_eq_true] at hb
        have hi : i = i0 := Fin.ext hb.1
        have hqc : q ∈ S (σ c) := by
          rcases hb.2 with hc | hc
          · have : c = ⟨c1.1, by omega⟩ := Fin.ext hc; rw [this]; exact hqc1
          · have : c = ⟨c2.1, by omega⟩ := Fin.ext hc; rw [this]; exact hqc2
        rw [hi]; exact hit_ge_one_of_common_triple L (S (σ c)) (slotV i0) q T.1 T.2 hvi0_T hqT hqc
      · rw [if_neg hb]; exact hdet_bon i c hnotS

end E19H1R1H2H4H2

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1.H2 := by
  exact E19H1R1H2H4H2.h2_solution
