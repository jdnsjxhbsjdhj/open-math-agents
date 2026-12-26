import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1

/-!
# Proof of `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H4.R1.H2.R1.H1.R1.H3.R1.H3.R1.H1.R1.H2.R1.H1`

Closes `|L_3| = 12`, `Δ_3 = 4`, `[6,6,6,6,6,3,3]`, `|P| = 6`, `n_3 = 0` (`2490` canonical tuples)
via `close_of_checkSched6T2` (100% zero-hit `|T_allow| = 2`, acyclic since `n_3 = 0`).
-/

namespace E19H1R1H2H1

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

private def isValid6N0 (k0 k1 k2 k3 k4 k5 : ℕ) : Bool :=
  let d0 := stateDeg k0; let d1 := stateDeg k1; let d2 := stateDeg k2
  let d3 := stateDeg k3; let d4 := stateDeg k4; let d5 := stateDeg k5
  if !Nat.beq (d0 + d1 + d2 + d3 + d4 + d5) 8 then false else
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
  Nat.ble qp 21 && Nat.ble (3 * qtri) 21

set_option maxRecDepth 200000 in
private def wTree0 : WTree := N 2253497 (N 844941 (N 385031 (N 282369 (N 256475 (N 232897 (N 212685 (N 212624 (N 211901 (N 211785 (L 0x1b868989bf3f) (nl 211872 0x19c68c91bf3f 0x19c4ac993f3f)) (N 211902 (L 0x19c2ac993f5f) (nl 212622 0x78c2ac993ffe 0x1b868949bf3f))) (N 212655 (N 212626 (L 0x19c68c51bf3f) (nl 212627 0x19c68c51bf3f 0x78c68c49bffe)) (N 212683 (L 0x19c4cc593f3f) (nl 212684 0x1ac2cc593f3f 0x19c2cc593f5f)))) (N 214309 (N 214304 (N 213467 (L 0x78c2cc593ffe) (nl 213525 0x19c688d93f3f 0x19c2c8d8bf7e)) (N 214307 (L 0x1b868591bf3f) (nl 214308 0x1ac684d93f3f 0x19c684d93f5f))) (N 231965 (N 214337 (L 0x78c684d93ffe) (nl 214365 0x19c4c4d8bf7e 0x1ac2c4d8bf7e)) (N 232719 (L 0x1b868989bf3f) (nl 232810 0x1b868989bf3f 0x19c68c91bf3f))))) (N 234492 (N 233651 (N 233531 (N 232926 (L 0x19c4ac993f3f) (nl 232927 0x19c2ac993f5f 0x78c2ac993ffe)) (N 233647 (L 0x1b868949bf3f) (nl 233649 0x1b868949bf3f 0x19c68c51bf3f))) (N 233708 (N 233652 (L 0x19c68c51bf3f) (nl 233680 0x78c68c49bffe 0x19c4cc593f3f)) (N 233709 (L 0x1ac2cc593f3f) (nl 233710 0x19c2cc593f5f 0x78c2cc593ffe)))) (N 235362 (N 235332 (N 234550 (L 0x19c688d93f3f) (nl 235329 0x19c2c8dc3f6f 0x1b868591bf3f)) (N 235333 (L 0x1ac684d93f3f) (nl 235334 0x19c684d93f5f 0x78c684d93ffe))) (N 256358 (N 235390 (L 0x19c4c4dc3f6f) (nl 256267 0x1ac2c4dc3f6f 0x1b8689897f3f)) (N 256445 (L 0x19c68c917f3f) (nl 256474 0x19c4ac993f3f 0x19c2ac993f5f)))))) (N 280745 (N 258011 (N 257951 (N 257917 (N 257105 (L 0x78c2ac993ffe) (nl 257112 0x1b8689897f3f 0x19c68c917f3f)) (N 257924 (L 0x1b8689497f3f) (nl 257949 0x19c68c517f3f 0x1b8689497f3f))) (N 257982 (N 257953 (L 0x19c68c517f3f) (nl 257954 0x19c68c517f3f 0x78c68c497ffe)) (N 258007 (L 0x19c4cc593f3f) (nl 258010 0x1b82cd117f3f 0x1ac2cc593f3f)))) (N 259635 (N 258852 (N 258012 (L 0x19c2cc593f5f) (nl 258794 0x78c2cc593ffe 0x19c688d93f3f)) (N 259631 (L 0x19c2c8dc3f6f) (nl 259634 0x1b8685917f3f 0x1ac684d93f3f))) (N 259692 (N 259636 (L 0x19c684d93f5f) (nl 259664 0x78c684d93ffe 0x19c4c4dc3f6f)) (N 280627 (L 0x1ac2c4dc3f6f) (nl 280743 0x1b868988ff3f 0x1b868988ff3f))))) (N 281502 (N 280806 (N 280776 (N 280747 (L 0x19c68c90ff3f) (nl 280748 0x19c68c90ff3f 0x78c68c88fffe)) (N 280804 (L 0x19c4cc98bf3f) (nl 280805 0x1ac2cc98bf3f 0x19c2cc98bf5f))) (N 281497 (N 281465 (L 0x78c2cc98bffe) (nl 281472 0x1b868988ff3f 0x19c68c90ff3f)) (N 281499 (L 0x1b868988ff3f) (nl 281501 0x19c68c90ff3f 0x19c68c90ff3f)))) (N 282305 (N 281558 (N 281530 (L 0x78c68c88fffe) (nl 281555 0x19c4cc98bf3f 0x1b82cd10ff3f)) (N 281559 (L 0x1ac2cc98bf3f) (nl 281560 0x19c2cc98bf5f 0x78c2cc98bffe))) (N 282313 (N 282309 (L 0x1b868948ff3f) (nl 282311 0x1b868948ff3f 0x19c68c50ff3f)) (N 282314 (L 0x19c68c50ff3f) (nl 282340 0x78c68c48fffe 0x19c68c50ff3f))))))) (N 331117 (N 306729 (N 284020 (N 283237 (N 282398 (N 282396 (L 0x19c4cc58bf3f) (nl 282397 0x1b82cd10ff3f 0x1ac2cc58bf3f)) (N 283154 (L 0x19c2cc58bf5f) (nl 283181 0x19c688d8bf3f 0x19c688d8bf3f))) (N 283994 (N 283239 (L 0x1b82c8d8bf3f) (nl 283991 0x19c2c8dc3f6f 0x1b868590ff3f)) (N 283995 (L 0x1ac684d8bf3f) (nl 283996 0x19c684d8bf5f 0x78c684d8bffe)))) (N 284079 (N 284049 (N 284021 (L 0x1b868590ff3f) (nl 284022 0x1ac684d8bf3f 0x19c684d8bf5f)) (N 284051 (L 0x1b84c4d8bf3f) (nl 284078 0x19c4c4dc3f6f 0x1b82c4d8bf5f))) (N 305890 (N 305136 (L 0x1ac2c4dc3f6f) (nl 305194 0x19c68c91bf3f 0x19c2cc90ff7e)) (N 305948 (L 0x19c68c91bf3f) (nl 306702 0x19c2cc90ff7e 0x19c68c51bf3f))))) (N 329582 (N 308467 (N 308384 (N 306785 (L 0x19c68c51bf3f) (nl 306787 0x1b82cd11bf3f 0x19c2cc51bf7e)) (N 308409 (L 0x19c70591bf6f) (nl 308411 0x1b868591bf3f 0x19c70591bf6f))) (N 329525 (N 329521 (L 0x1b838591bf6f) (nl 329524 0x1b868989bf3f 0x1ac68c89bf3f)) (N 329526 (L 0x19c68c89bf5f) (nl 329554 0x78c68c89bffe 0x19c4cc88ff7e)))) (N 330336 (N 330279 (N 330275 (L 0x1ac2cc88ff7e) (nl 330278 0x1b868989bf3f 0x1ac68c89bf3f)) (N 330280 (L 0x19c68c89bf5f) (nl 330308 0x78c68c89bffe 0x19c4cc88ff7e))) (N 331091 (N 331087 (L 0x1ac2cc88ff7e) (nl 331090 0x1b868949bf3f 0x1ac68c49bf3f)) (N 331092 (L 0x19c68c49bf5f) (nl 331116 0x78c68c49bffe 0x1b868949bf3f)))))) (N 361540 (N 332799 (N 331932 (N 331147 (N 331118 (L 0x1ac68c49bf3f) (nl 331145 0x19c68c49bf5f 0x1b84cd09bf3f)) (N 331174 (L 0x19c4cc49bf7e) (nl 331175 0x1b82cd09bf5f 0x1ac2cc49bf7e))) (N 332015 (N 331957 (L 0x19c70989bf6f) (nl 331959 0x1b868989bf3f 0x19c70989bf6f)) (N 332772 (L 0x1b838989bf6f) (nl 332798 0x1ac70589bf6f 0x1b868589bf5f)))) (N 358956 (N 354664 (N 332827 (L 0x1ac70589bf6f) (nl 353910 0x1b858589bf6f 0x1b868989bf3f)) (N 355476 (L 0x1b868989bf3f) (nl 358119 0x1b868949bf3f 0x19c68c91bf3f))) (N 361483 (N 358958 (L 0x1b868949bf3f) (nl 360638 0x19c68c51bf3f 0x1b868591bf3f)) (N 361484 (L 0x19c68c31bf3f) (nl 361512 0x78c68c29bffe 0x19c4cc393f3f))))) (N 383260 (N 379050 (N 361600 (N 361541 (L 0x1ac2cc393f3f) (nl 361570 0x19c2cc393f5f 0x19c4ac393f3f)) (N 362440 (L 0x78c2ac393ffe) (nl 363252 0x19c2a8b93f7e 0x19c4a4b93f7e))) (N 382595 (N 379862 (L 0x1b8689897f3f) (nl 382421 0x1b8689497f3f 0x19c68c917f3f)) (N 382624 (L 0x19c4ac993f3f) (nl 383258 0x19c2ac993f5f 0x1b8689497f3f)))) (N 383407 (N 383350 (N 383316 (L 0x19c68c517f3f) (nl 383349 0x1b82cd117f3f 0x19c68c517f3f)) (N 383378 (L 0x78c68c497ffe) (nl 383406 0x19c4cc593f3f 0x1ac2cc593f3f))) (N 384190 (N 383436 (L 0x19c2cc593f5f) (nl 383466 0x19c4ac593f3f 0x78c2ac593ffe)) (N 384306 (L 0x19c688d93f3f) (nl 385030 0x19c2a8d93f7e 0x1ac684d93f3f)))))))) (N 773574 (N 456573 (N 409416 (N 406984 (N 406864 (N 406781 (N 385118 (L 0x19c684d93f5f) (nl 404250 0x19c4a4d93f7e 0x1b868948ff3f)) (N 406806 (L 0x19c68c90ff3f) (nl 406808 0x1b868988ff3f 0x19c68c90ff3f))) (N 406926 (N 406897 (L 0x1b82cd10ff3f) (nl 406898 0x19c68c90ff3f 0x78c68c88fffe)) (N 406954 (L 0x19c4cc98bf3f) (nl 406955 0x1ac2cc98bf3f 0x19c2cc98bf5f)))) (N 407794 (N 407739 (N 407014 (L 0x19c4ac98bf3f) (nl 407736 0x78c2ac98bffe 0x19c68c50ff3f)) (N 407765 (L 0x78c68c48fffe) (nl 407767 0x19c4cc58bf3f 0x19c4cc58bf3f))) (N 408577 (N 407795 (L 0x19c2cc58bf5f) (nl 407797 0x1ac2cc58bf3f 0x78c2cc58bffe)) (N 408579 (L 0x19c688d8bf3f) (nl 408637 0x19c688d8bf3f 0x19c2c8d8bf7e))))) (N 433805 (N 409477 (N 409419 (N 409417 (L 0x1b868590ff3f) (nl 409418 0x1ac684d8bf3f 0x19c684d8bf5f)) (N 409421 (L 0x1ac684d8bf3f) (nl 409449 0x78c684d8bffe 0x19c4c4d8bf7e))) (N 432125 (N 431286 (L 0x1ac2c4d8bf7e) (nl 431402 0x19c68c91bf3f 0x19c2ae11bf6f)) (N 432127 (L 0x19c68c51bf3f) (nl 432185 0x19c68c51bf3f 0x19c2ce11bf6f)))) (N 456512 (N 455674 (N 433809 (L 0x1b868591bf3f) (nl 455584 0x19c70591bf6f 0x1b868989bf3f)) (N 455675 (L 0x1ac68c89bf3f) (nl 455762 0x19c68c89bf5f 0x19c4ae09bf6f))) (N 456515 (N 456513 (L 0x1b868949bf3f) (nl 456514 0x1ac68c49bf3f 0x19c68c49bf5f)) (N 456517 (L 0x1ac68c49bf3f) (nl 456545 0x78c68c49bffe 0x19c4ce09bf6f)))))) (N 506973 (N 481746 (N 480180 (N 458194 (N 457353 (L 0x1ac2ce09bf6f) (nl 457357 0x1b868989bf3f 0x19c70989bf6f)) (N 458197 (L 0x1b868589bf5f) (nl 480151 0x1ac70589bf6f 0x19c4ac993f3f))) (N 480934 (N 480905 (L 0x19c2ac993f5f) (nl 480906 0x19c61c533f3f 0x78c61c4b3ffe)) (N 480962 (L 0x19c4cc593f3f) (nl 480963 0x1ac2cc593f3f 0x19c2cc593f5f)))) (N 485197 (N 483515 (N 482586 (L 0x19c688d93f3f) (nl 482587 0x1ac684d93f3f 0x19c684d93f5f)) (N 483545 (L 0x19c4ac393f3f) (nl 484385 0x78c2ac393ffe 0x19c2a8bc3f6f))) (N 505350 (N 505292 (L 0x19c4a4bc3f6f) (nl 505321 0x19c61c52bf3f 0x19c4cc58bf3f)) (N 506133 (L 0x19c2cc58bf5f) (nl 506972 0x19c688d8bf3f 0x1b8684d2bf3f))))) (N 556594 (N 508716 (N 507846 (N 506974 (L 0x1ac684d8bf3f) (nl 507818 0x19c684d8bf5f 0x78c61c2abffe)) (N 507874 (L 0x19c4cc38bf3f) (nl 507876 0x1ac2cc38bf3f 0x78c2cc38bffe))) (N 532206 (N 509556 (L 0x19c2c8bc3f6f) (nl 531361 0x1ac2c4bc3f6f 0x1b868591bf3f)) (N 532264 (L 0x19c68c31bf3f) (nl 555750 0x19c2ce11bf6f 0x1b868589bf5f)))) (N 772819 (N 556652 (N 556596 (L 0x1ac68c29bf3f) (nl 556624 0x78c68c29bffe 0x19c4ce09bf6f)) (N 772641 (L 0x1ac2ce09bf6f) (nl 772732 0x1b462a8bfa3f 0x19c61c93fa3f))) (N 773569 (N 772848 (L 0x19c4ac99fa3f) (nl 772849 0x19c2ac99fa5f 0x78c2ae19f3fe)) (N 773571 (L 0x1b461a4bfa3f) (nl 773573 0x19c61c53fa3f 0x19c61c53fa3f))))))) (N 818901 (N 794627 (N 775312 (N 774472 (N 773631 (N 773602 (L 0x78570d19dbfe) (nl 773630 0x19c4cc59fa3f 0x1ac2cc59fa3f)) (N 773632 (L 0x19c2cc59fa5f) (nl 774414 0x78c29e19f3fe 0x19c688d9fa3f))) (N 775255 (N 775251 (L 0x19c298d9fa7e) (nl 775254 0x1b8684d3fa3f 0x1ac684d9fa3f)) (N 775256 (L 0x19c684d9fa5f) (nl 775284 0x78c70559f3fe 0x19c494d9fa7e)))) (N 793874 (N 793757 (N 792912 (L 0x1ac294d9fa7e) (nl 793666 0x1b4618cfba3f 0x1b4628afba3f)) (N 793844 (L 0x19561c97ba3f) (nl 793873 0x19c43c9bba3f 0x19c23c9bba5f))) (N 794596 (N 794478 (L 0x78c2ac9f33fe) (nl 794594 0x1b46486fba3f 0x1b46186fba3f)) (N 794598 (L 0x19661c57ba3f) (nl 794599 0x19561c57ba3f 0x78670c5b9bfe))))) (N 817214 (N 796276 (N 794657 (N 794655 (L 0x19c45c5bba3f) (nl 794656 0x1ac25c5bba3f 0x19c25c5bba5f)) (N 795439 (L 0x78c2cc5f33fe) (nl 795497 0x19c618dbba3f 0x19c2c8ddb96f))) (N 796281 (N 796279 (L 0x1b4614d7ba3f) (nl 796280 0x1ac614dbba3f 0x19c614dbba5f)) (N 796309 (L 0x78c704dbb3fe) (nl 796337 0x19c4c4ddb96f 0x1ac2c4ddb96f)))) (N 818059 (N 817421 (N 817305 (L 0x1b4628cf7a3f) (nl 817392 0x19561c977a3f 0x19c43c9b7a3f)) (N 817422 (L 0x19c23c9b7a5f) (nl 818052 0x78c2ac9f33fe 0x1b4628af7a3f))) (N 818896 (N 818864 (L 0x19562c977a3f) (nl 818871 0x1b46486f7a3f 0x19564c577a3f)) (N 818898 (L 0x1b46286f7a3f) (nl 818900 0x19662c577a3f 0x19562c377a3f)))))) (N 842419 (N 820611 (N 819741 (N 818957 (N 818929 (L 0x78670c5b5bfe) (nl 818954 0x19c46c5b7a3f 0x1b426c577a3f)) (N 818958 (L 0x1ac26c5b7a3f) (nl 818959 0x19c26c5b7a5f 0x78c2cc5f33fe))) (N 820581 (N 819799 (L 0x19c628db7a3f) (nl 820578 0x19c2c8dd796f 0x1b4624d77a3f)) (N 820582 (L 0x1ac624db7a3f) (nl 820583 0x19c624db7a5f 0x78c704db73fe)))) (N 841695 (N 841690 (N 820639 (L 0x19c4c4dd796f) (nl 841574 0x1ac2c4dd796f 0x1b4648cefa3f)) (N 841692 (L 0x1b4618cefa3f) (nl 841694 0x19661c96fa3f 0x19561c96fa3f))) (N 841752 (N 841723 (L 0x78670c5adbfe) (nl 841751 0x19c45c9afa3f 0x1ac25c9afa3f)) (N 841753 (L 0x19c25c9afa5f) (nl 842412 0x78c2cc5eb3fe 0x1b4648aefa3f))))) (N 843258 (N 842502 (N 842448 (N 842444 (L 0x19564c96fa3f) (nl 842446 0x1b4628aefa3f 0x19662c96fa3f)) (N 842449 (L 0x19562c96fa3f) (nl 842477 0x78670c3adbfe 0x19c46c9afa3f))) (N 842507 (N 842505 (L 0x1b426c96fa3f) (nl 842506 0x1ac26c9afa3f 0x19c26c9afa5f)) (N 843252 (L 0x78c2cc3eb3fe) (nl 843256 0x1b46486efa3f 0x1b46486efa3f)))) (N 843344 (N 843287 (N 843260 (L 0x19664c56fa3f) (nl 843261 0x19564c56fa3f 0x78670c5adbfe)) (N 843316 (L 0x19662c56fa3f) (nl 843343 0x19c46c5afa3f 0x1b426c56fa3f))) (N 844128 (N 843345 (L 0x1ac26c5afa3f) (nl 844101 0x19c26c5afa5f 0x19c648dafa3f)) (N 844186 (nl 844184 0x19c628dafa3f 0x1b82c8dafa3f) (nl 844938 0x19c2c8dcfa6f 0x1b4644d6fa3f))))))))) (N 1553180 (N 1520497 (N 892962 (N 890472 (N 866837 (N 844996 (N 844967 (N 844942 (L 0x1ac644dafa3f) (nl 844943 0x19c644dafa5f 0x78c704daf3fe)) (N 844968 (L 0x1b4624d6fa3f) (nl 844969 0x1ac624dafa3f 0x19c624dafa5f))) (N 845026 (N 844998 (L 0x1b84c4dafa3f) (nl 845025 0x19c4c4dcfa6f 0x1b82c4dafa5f)) (N 866083 (L 0x1ac2c4dcfa6f) (nl 866141 0x19c61c93fa3f 0x19c25c53fa7e)))) (N 869331 (N 867676 (N 866895 (L 0x19c62c93fa3f) (nl 867649 0x19c26c33fa7e 0x19c64c53fa3f)) (N 867732 (L 0x19c62c53fa3f) (nl 867734 0x1b826d13fa3f 0x19c26c53fa7e))) (N 869414 (N 869356 (L 0x19c704d3fa6f) (nl 869358 0x1b8684d3fa3f 0x19c704d3fa6f)) (N 890468 (L 0x1b8384d3fa6f) (nl 890471 0x1b8688cbfa3f 0x1ac61c8bfa3f))))) (N 892038 (N 891226 (N 890529 (N 890473 (L 0x19c61c8bfa5f) (nl 890501 0x78c70c4bf3fe 0x19c45c4bfa7e)) (N 891222 (L 0x1ac25c4bfa7e) (nl 891225 0x1b8688abfa3f 0x1ac62c8bfa3f))) (N 891283 (N 891227 (L 0x19c62c8bfa5f) (nl 891255 0x78c70c2bf3fe 0x19c46c2bfa7e)) (N 892034 (L 0x1ac26c2bfa7e) (nl 892037 0x1b86886bfa3f 0x1ac64c4bfa3f)))) (N 892094 (N 892064 (N 892039 (L 0x19c64c4bfa5f) (nl 892063 0x78c70c4bf3fe 0x1b86886bfa3f)) (N 892065 (L 0x1ac62c4bfa3f) (nl 892092 0x19c62c4bfa5f 0x1b846d0bfa3f))) (N 892879 (N 892121 (L 0x19c46c4bfa7e) (nl 892122 0x1b826d0bfa5f 0x1ac26c4bfa7e)) (N 892904 (L 0x19c708cbfa6f) (nl 892906 0x1b8688cbfa3f 0x19c708cbfa6f)))))) (N 1499355 (N 1497554 (N 1495988 (N 893746 (N 893719 (L 0x1b8388cbfa6f) (nl 893745 0x1ac704cbfa6f 0x1b8684cbfa5f)) (N 893774 (L 0x1ac704cbfa6f) (nl 1479922 0x1b8584cbfa6f 0x1b462a8bf33f))) (N 1496920 (N 1496742 (L 0x1b4618cfb33f) (nl 1496833 0x1b4628afb33f 0x19561c97b33f)) (N 1496949 (L 0x19c43c9bb33f) (nl 1496950 0x19c23c9bb35f 0x78c23e1bb3fe)))) (N 1497731 (N 1497674 (N 1497670 (L 0x1b46486fb33f) (nl 1497672 0x1b46186fb33f 0x19661c57b33f)) (N 1497675 (L 0x19561c57b33f) (nl 1497703 0x78a70c5b97fe 0x19c45c5bb33f))) (N 1498515 (N 1497732 (L 0x1ac25c5bb33f) (nl 1497733 0x19c25c5bb35f 0x78c25e1bb3fe)) (N 1498573 (L 0x19c618dbb33f) (nl 1499352 0x19c2c8df337e 0x1b4614d7b33f))))) (N 1507766 (N 1500947 (N 1499385 (N 1499356 (L 0x1ac614dbb33f) (nl 1499357 0x19c614dbb35f 0x78c704dbb3fe)) (N 1499413 (L 0x19c4c4df337e) (nl 1500193 0x1ac2c4df337e 0x1b4618cfb33f))) (N 1505239 (N 1501759 (L 0x1b4628afb33f) (nl 1504402 0x1b46486fb33f 0x19561c97b33f)) (N 1505241 (L 0x1b0e194fb33f) (nl 1506921 0x19661c57b33f 0x1b4614d7b33f)))) (N 1507883 (N 1507823 (N 1507767 (L 0x19561c37b33f) (nl 1507795 0x78a70c3b97fe 0x19c45c3bb33f)) (N 1507824 (L 0x1ac25c3bb33f) (nl 1507853 0x19c25c3bb35f 0x19c43c3bb33f))) (N 1520290 (N 1508723 (L 0x78c23e1bb3fe) (nl 1509535 0x19c2a8bf337e 0x19c4a4bf337e)) (N 1520381 (L 0x1b4628cf733f) (nl 1520468 0x19561c97733f 0x19c43c9b733f))))))) (N 1544771 (N 1525333 (N 1522033 (N 1521972 (N 1521135 (N 1520498 (L 0x19c23c9b735f) (nl 1521128 0x78c23e1b73fe 0x1b4628af733f)) (N 1521940 (L 0x19562c97733f) (nl 1521947 0x1b46486f733f 0x19564c57733f))) (N 1521977 (N 1521974 (L 0x1b46286f733f) (nl 1521976 0x19662c57733f 0x19562c37733f)) (N 1522005 (L 0x78a70c5b57fe) (nl 1522030 0x19c46c5b733f 0x1b426c57733f)))) (N 1523657 (N 1522817 (N 1522034 (L 0x1ac26c5b733f) (nl 1522035 0x19c26c5b735f 0x78c26e1b73fe)) (N 1522875 (L 0x19c628db733f) (nl 1523654 0x19c2c8df337e 0x1b4624d7733f))) (N 1523687 (N 1523658 (L 0x1ac624db733f) (nl 1523659 0x19c624db735f 0x78c704db73fe)) (N 1523715 (L 0x19c4c4df337e) (nl 1524495 0x1ac2c4df337e 0x1b4628cf733f))))) (N 1529690 (N 1529543 (N 1528878 (N 1526145 (L 0x1b4628af733f) (nl 1528704 0x1b46486f733f 0x19562c97733f)) (N 1528907 (L 0x19c43c9b733f) (nl 1529541 0x19c23c9b735f 0x1b0e294f733f))) (N 1529633 (N 1529599 (L 0x19662c57733f) (nl 1529632 0x1b426c57733f 0x19561c57733f)) (N 1529661 (L 0x78a70c5b57fe) (nl 1529689 0x19c45c5b733f 0x1ac25c5b733f)))) (N 1531314 (N 1530473 (N 1529719 (L 0x19c25c5b735f) (nl 1529749 0x19c43c5b733f 0x78c23e1b73fe)) (N 1530589 (L 0x19c618db733f) (nl 1531313 0x19c2a8df337e 0x1ac614db733f))) (N 1544766 (N 1531401 (L 0x19c614db735f) (nl 1544650 0x19c4a4df337e 0x1b4648cef33f)) (N 1544768 (L 0x1b4618cef33f) (nl 1544770 0x19661c96f33f 0x19561c96f33f)))))) (N 1546420 (N 1545578 (N 1545495 (N 1544828 (N 1544799 (L 0x78a70c5ad7fe) (nl 1544827 0x19c45c9af33f 0x1ac25c9af33f)) (N 1544829 (L 0x19c25c9af35f) (nl 1545488 0x78c25e1af3fe 0x1b4648aef33f))) (N 1545524 (N 1545520 (L 0x19564c96f33f) (nl 1545522 0x1b4628aef33f 0x19662c96f33f)) (N 1545525 (L 0x19562c96f33f) (nl 1545553 0x78a70c3ad7fe 0x19c46c9af33f)))) (N 1546334 (N 1545583 (N 1545581 (L 0x1b426c96f33f) (nl 1545582 0x1ac26c9af33f 0x19c26c9af35f)) (N 1546328 (L 0x78c26e1af3fe) (nl 1546332 0x1b46486ef33f 0x1b46486ef33f))) (N 1546363 (N 1546336 (L 0x19664c56f33f) (nl 1546337 0x19564c56f33f 0x78a70c5ad7fe)) (N 1546392 (L 0x19662c56f33f) (nl 1546419 0x19c46c5af33f 0x1b426c56f33f))))) (N 1548045 (N 1548014 (N 1547204 (N 1546421 (L 0x1ac26c5af33f) (nl 1547177 0x19c26c5af35f 0x19c648daf33f)) (N 1547260 (L 0x19c628daf33f) (nl 1547262 0x1b82c8daf33f 0x19c2c8deb37e))) (N 1548019 (N 1548017 (L 0x1b4644d6f33f) (nl 1548018 0x1ac644daf33f 0x19c644daf35f)) (N 1548043 (L 0x78c704daf3fe) (nl 1548044 0x1b4624d6f33f 0x1ac624daf33f)))) (N 1549693 (N 1548101 (N 1548072 (L 0x19c624daf35f) (nl 1548074 0x1b84c4daf33f 0x19c4c4deb37e)) (N 1548102 (L 0x1b82c4daf35f) (nl 1548855 0x1ac2c4deb37e 0x1b4648cef33f))) (N 1553089 (N 1550533 (L 0x1b4648aef33f) (nl 1553064 0x1b46486ef33f 0x19564c96f33f)) (N 1553091 (L 0x1b0e298ef33f) (nl 1553147 0x19662c96f33f 0x1b426c96f33f)))))))) (N 2210838 (N 1593605 (N 1569159 (N 1554078 (N 1553297 (N 1553237 (N 1553181 (L 0x19561c96f33f) (nl 1553209 0x78970c9ad7fe 0x19c45c9af33f)) (N 1553238 (L 0x1ac25c9af33f) (nl 1553267 0x19c25c9af35f 0x19c43c9af33f))) (N 1554048 (N 1554019 (L 0x78c23e1af3fe) (nl 1554022 0x19661c56f33f 0x78a70c5ad7fe)) (N 1554050 (L 0x19c45c5af33f) (nl 1554077 0x19c45c5af33f 0x19c25c5af35f)))) (N 1555700 (N 1554862 (N 1554080 (L 0x1ac25c5af33f) (nl 1554860 0x78c25e1af3fe 0x19c618daf33f)) (N 1554920 (L 0x19c618daf33f) (nl 1555699 0x19c2c8deb37e 0x1b4614d6f33f))) (N 1555704 (N 1555701 (L 0x1ac614daf33f) (nl 1555702 0x19c614daf35f 0x1ac614daf33f)) (N 1555732 (L 0x78c704daf3fe) (nl 1555760 0x19c4c4deb37e 0x1ac2c4deb37e))))) (N 1577569 (N 1570808 (N 1569971 (N 1569217 (L 0x19c61c93f33f) (nl 1569913 0x19c25e13f67e 0x19c62c93f33f)) (N 1570725 (L 0x19c26e13f67e) (nl 1570752 0x19c64c53f33f 0x19c62c53f33f))) (N 1572432 (N 1570810 (L 0x1b826c53f63f) (nl 1572407 0x19c26e13f67e 0x19c704d3f67e)) (N 1572434 (L 0x1b8684d3f33f) (nl 1572490 0x19c704d3f67e 0x1b8384d3f67e)))) (N 1580092 (N 1578410 (N 1577685 (L 0x19c61c93f33f) (nl 1578408 0x19c23e13f67e 0x19c61c53f33f)) (N 1578468 (L 0x19c61c53f33f) (nl 1580088 0x19c25e13f67e 0x1b8684d3f33f))) (N 1593548 (N 1593544 (L 0x19c704d3f67e) (nl 1593547 0x1b8688cbf33f 0x1ac61c8bf33f)) (N 1593549 (L 0x19c61c8bf35f) (nl 1593577 0x78c70c4bf3fe 0x19c45e0bf67e)))))) (N 1596822 (N 1595140 (N 1594359 (N 1594302 (N 1594298 (L 0x1ac25e0bf67e) (nl 1594301 0x1b8688abf33f 0x1ac62c8bf33f)) (N 1594303 (L 0x19c62c8bf35f) (nl 1594331 0x78c70c2bf3fe 0x19c46e0bf67e))) (N 1595114 (N 1595110 (L 0x1ac26e0bf67e) (nl 1595113 0x1b86886bf33f 0x1ac64c4bf33f)) (N 1595115 (L 0x19c64c4bf35f) (nl 1595139 0x78c70c4bf3fe 0x1b86886bf33f)))) (N 1595955 (N 1595170 (N 1595141 (L 0x1ac62c4bf33f) (nl 1595168 0x19c62c4bf35f 0x1b846c4bf63f)) (N 1595197 (L 0x19c46e0bf67e) (nl 1595198 0x1b826c4bf65f 0x1ac26e0bf67e))) (N 1596038 (N 1595980 (L 0x19c708cbf67e) (nl 1595982 0x1b8688cbf33f 0x19c708cbf67e)) (N 1596795 (L 0x1b8388cbf67e) (nl 1596821 0x1ac704cbf67e 0x1b8684cbf35f))))) (N 1602856 (N 1602795 (N 1601957 (N 1596850 (L 0x1ac704cbf67e) (nl 1601867 0x1b8584cbf67e 0x1b462a8bf33f)) (N 1601958 (L 0x1ac61c8bf33f) (nl 1602045 0x19c61c8bf35f 0x19c43e0bf67e))) (N 1602798 (N 1602796 (L 0x1b461a4bf33f) (nl 1602797 0x1ac61c4bf33f 0x19c61c4bf35f)) (N 1602800 (L 0x1ac61c4bf33f) (nl 1602828 0x78c70c4bf3fe 0x19c45e0bf67e)))) (N 2203907 (N 1604477 (N 1603636 (L 0x1ac25e0bf67e) (nl 1603640 0x1b8688cbf33f 0x19c708cbf67e)) (N 1604480 (L 0x1b8684cbf35f) (nl 2202428 0x1ac704cbf67e 0x1b4618cfbc3f))) (N 2208319 (N 2204719 (L 0x1b4628afbc3f) (nl 2208112 0x1b46486fbc3f 0x1b4628afbc3f)) (N 2209156 (L 0x19561c97bc3f) (nl 2209158 0x1b46186fbc3f 0x19661c57bc3f))))))) (N 2233578 (N 2229198 (N 2228293 (N 2226730 (N 2215076 (N 2215047 (L 0x1b4614d7bc3f) (nl 2215048 0x19561c37bc3f 0x78370c3b9f7e)) (N 2215104 (L 0x19c45c3bbc3f) (nl 2215105 0x1ac25c3bbc3f 0x19c25c3bbc5f))) (N 2226937 (N 2226821 (L 0x1b4628cf7c3f) (nl 2226908 0x19561c977c3f 0x19c43c9b7c3f)) (N 2226938 (L 0x19c23c9b7c5f) (nl 2227455 0x78c23c9f377e 0x1b4628cf7c3f)))) (N 2229137 (N 2229105 (N 2228300 (L 0x1b4628af7c3f) (nl 2229079 0x19562c977c3f 0x1b46486f7c3f)) (N 2229112 (L 0x1b46486f7c3f) (nl 2229133 0x19564c577c3f 0x1b46286f7c3f))) (N 2229142 (N 2229139 (L 0x1b46286f7c3f) (nl 2229141 0x19662c577c3f 0x19562c377c3f)) (N 2229170 (L 0x78362e1b5f7e) (nl 2229195 0x19c46c5b7c3f 0x1b426c577c3f))))) (N 2231867 (N 2230822 (N 2229982 (N 2229199 (L 0x1ac26c5b7c3f) (nl 2229200 0x19c26c5b7c5f 0x78a23e1b777e)) (N 2230040 (L 0x19c628db7c3f) (nl 2230819 0x19c2c8dd7c6f 0x1b4624d77c3f))) (N 2230852 (N 2230823 (L 0x1ac624db7c3f) (nl 2230824 0x19c624db7c5f 0x78c624df377e)) (N 2230880 (L 0x19c4c4dd7c6f) (nl 2231660 0x1ac2c4dd7c6f 0x1b4628cf7c3f)))) (N 2233433 (N 2232795 (N 2232498 (L 0x19561c977c3f) (nl 2232621 0x1b4628af7c3f 0x19562c977c3f)) (N 2232824 (L 0x19c43c9b7c3f) (nl 2233338 0x19c23c9b7c5f 0x1b46286f7c3f))) (N 2233516 (N 2233458 (L 0x19564c577c3f) (nl 2233460 0x1b46286f7c3f 0x19662c577c3f)) (N 2233549 (L 0x1b426c577c3f) (nl 2233550 0x19561c577c3f 0x78370c5b5f7e)))))) (N 2241205 (N 2236188 (N 2234506 (N 2233636 (N 2233606 (L 0x19c45c5b7c3f) (nl 2233607 0x1ac25c5b7c3f 0x19c25c5b7c5f)) (N 2233666 (L 0x19c43c5b7c3f) (nl 2234390 0x78c23c5f377e 0x19c618db7c3f))) (N 2235231 (N 2235140 (L 0x19c2a8dd7c6f) (nl 2235230 0x1b4624d77c3f 0x1ac614db7c3f)) (N 2235318 (L 0x19c614db7c5f) (nl 2236159 0x19c4a4dd7c6f 0x19c43c9b7c3f)))) (N 2237754 (N 2236942 (N 2236913 (L 0x19c23c9b7c5f) (nl 2236914 0x19561c577c3f 0x78370c5b5f7e)) (N 2236970 (L 0x19c45c5b7c3f) (nl 2236971 0x1ac25c5b7c3f 0x19c25c5b7c5f))) (N 2239523 (N 2238594 (L 0x19c618db7c3f) (nl 2238595 0x1ac614db7c3f 0x19c614db7c5f)) (N 2239553 (L 0x19c43c3b7c3f) (nl 2240393 0x78a23e1b777e 0x19c2a8bd7c6f))))) (N 2252653 (N 2251239 (N 2251208 (N 2251090 (L 0x19c4a4bd7c6f) (nl 2251206 0x1b4648cefc3f 0x1b4618cefc3f)) (N 2251210 (L 0x19661c96fc3f) (nl 2251211 0x19561c96fc3f 0x78370c9adf7e))) (N 2251269 (N 2251267 (L 0x19c45c9afc3f) (nl 2251268 0x1ac25c9afc3f 0x19c25c9afc5f)) (N 2251815 (L 0x78c25c9eb77e) (nl 2252627 0x1b4648cefc3f 0x1b4648aefc3f)))) (N 2252690 (N 2252685 (N 2252660 (L 0x1b4648aefc3f) (nl 2252681 0x19564c96fc3f 0x1b4628aefc3f)) (N 2252687 (L 0x1b4628aefc3f) (nl 2252689 0x19662c96fc3f 0x19562c96fc3f))) (N 2252746 (N 2252718 (L 0x78362e1adf7e) (nl 2252743 0x19c46c9afc3f 0x1b426c96fc3f)) (N 2252748 (nl 2252747 0x1ac26c9afc3f 0x19c26c9afc5f) (nl 2253493 0x78a26e1af77e 0x1b46486efc3f)))))))))) (N 3010372 (N 2944311 (N 2284009 (N 2257997 (N 2256020 (N 2254427 (N 2253584 (N 2253502 (N 2253499 (L 0x1b46486efc3f) (nl 2253501 0x19664c56fc3f 0x19564c56fc3f)) (N 2253528 (L 0x78364e1adf7e) (nl 2253557 0x19662c56fc3f 0x19c46c5afc3f))) (N 2254342 (N 2253585 (L 0x1b426c56fc3f) (nl 2253586 0x1ac26c5afc3f 0x19c26c5afc5f)) (N 2254369 (L 0x19c648dafc3f) (nl 2254425 0x19c628dafc3f 0x1b82c8dafc3f)))) (N 2255209 (N 2255183 (N 2255179 (L 0x19c2c8dcfc6f) (nl 2255182 0x1b4644d6fc3f 0x1ac644dafc3f)) (N 2255184 (L 0x19c644dafc5f) (nl 2255208 0x78c644deb77e 0x1b4624d6fc3f))) (N 2255239 (N 2255210 (L 0x1ac624dafc3f) (nl 2255237 0x19c624dafc5f 0x1b84c4dafc3f)) (N 2255266 (L 0x19c4c4dcfc6f) (nl 2255267 0x1b82c4dafc5f 0x1ac2c4dcfc6f))))) (N 2257154 (N 2257006 (N 2256858 (N 2256252 (L 0x1b4648cefc3f) (nl 2256254 0x1b4618cefc3f 0x19661c96fc3f)) (N 2256886 (L 0x1b4648aefc3f) (nl 2256981 0x1b4628aefc3f 0x19564c96fc3f))) (N 2257097 (N 2257008 (L 0x1b4628aefc3f) (nl 2257064 0x19662c96fc3f 0x1b426c96fc3f)) (N 2257098 (L 0x19561c96fc3f) (nl 2257126 0x78370c9adf7e 0x19c45c9afc3f)))) (N 2257936 (N 2257214 (N 2257155 (L 0x1ac25c9afc3f) (nl 2257184 0x19c25c9afc5f 0x19c43c9afc3f)) (N 2257818 (L 0x78c23c9eb77e) (nl 2257820 0x1b46486efc3f 0x19664c56fc3f))) (N 2257967 (N 2257939 (L 0x19661c56fc3f) (nl 2257965 0x78370c5adf7e 0x19c45c5afc3f)) (N 2257994 (L 0x19c45c5afc3f) (nl 2257995 0x19c25c5afc5f 0x1ac25c5afc3f)))))) (N 2263826 (N 2260461 (N 2259617 (N 2258837 (N 2258777 (L 0x78c25c5eb77e) (nl 2258779 0x19c618dafc3f 0x19c618dafc3f)) (N 2259500 (L 0x19c2c8dcfc6f) (nl 2259616 0x1b4644d6fc3f 0x1b4614d6fc3f))) (N 2259621 (N 2259618 (L 0x1ac614dafc3f) (nl 2259619 0x19c614dafc5f 0x1ac614dafc3f)) (N 2259649 (L 0x78a704daf77e) (nl 2259677 0x19c4c4dcfc6f 0x1ac2c4dcfc6f)))) (N 2261329 (N 2260518 (N 2260462 (L 0x19561c96fc3f) (nl 2260490 0x78370c9adf7e 0x19c45c9afc3f)) (N 2260519 (L 0x1ac25c9afc3f) (nl 2261300 0x19c25c9afc5f 0x19661c56fc3f))) (N 2262980 (N 2261358 (L 0x19c45c5afc3f) (nl 2262141 0x19c25c5afc5f 0x19c618dafc3f)) (N 2262981 (L 0x1b4614d6fc3f) (nl 2262982 0x1ac614dafc3f 0x19c614dafc5f))))) (N 2277973 (N 2275599 (N 2263884 (N 2263854 (L 0x78370c3adf7e) (nl 2263882 0x19c45c3afc3f 0x1ac25c3afc3f)) (N 2264724 (L 0x78a25e1af77e) (nl 2265564 0x19c2c8bcfc6f 0x1ac2c4bcfc6f))) (N 2277136 (N 2275657 (L 0x19c61c93fc3f) (nl 2277078 0x19c25c53fc7e 0x19c62c93fc3f)) (N 2277890 (L 0x19c26e13fc6f) (nl 2277917 0x19c64c53fc3f 0x19c62c53fc3f)))) (N 2281486 (N 2279597 (N 2277975 (L 0x1b826c53fc3f) (nl 2279572 0x19c26e13fc6f 0x19c64473fc7e)) (N 2279599 (L 0x1b8684d3fc3f) (nl 2279655 0x19c624d3fc7e 0x1b826653fc6f))) (N 2282327 (N 2281602 (L 0x19c61c93fc3f) (nl 2282325 0x19c23c93fc7e 0x19c61c53fc3f)) (N 2282385 (L 0x19c61c53fc3f) (nl 2284005 0x19c25c53fc7e 0x1b8684d3fc3f))))))) (N 2306745 (N 2302306 (N 2301463 (N 2299984 (N 2287369 (N 2284850 (L 0x19c704d3fc6f) (nl 2285689 0x19c61c93fc3f 0x19c61c53fc3f)) (N 2288214 (L 0x1b8684d3fc3f) (nl 2288272 0x19c61c33fc3f 0x19c25e13fc6f))) (N 2299989 (N 2299987 (L 0x1b8688cbfc3f) (nl 2299988 0x1ac61c8bfc3f 0x19c61c8bfc5f)) (N 2300017 (L 0x78a70c4bf77e) (nl 2300045 0x19c45c4bfc7e 0x1ac25c4bfc7e)))) (N 2302275 (N 2301468 (N 2301466 (L 0x1b8688abfc3f) (nl 2301467 0x1ac62c8bfc3f 0x19c62c8bfc5f)) (N 2301496 (L 0x78a62e0bf77e) (nl 2301524 0x19c46e0bfc6f 0x1ac26e0bfc6f))) (N 2302280 (N 2302278 (L 0x1b86886bfc3f) (nl 2302279 0x1ac64c4bfc3f 0x19c64c4bfc5f)) (N 2302304 (L 0x78a61e0bf77e) (nl 2302305 0x1b86886bfc3f 0x1ac62c4bfc3f))))) (N 2304015 (N 2303145 (N 2302362 (N 2302333 (L 0x19c62c4bfc5f) (nl 2302335 0x1b846c4bfc3f 0x19c46e0bfc6f)) (N 2302363 (L 0x1b826c4bfc5f) (nl 2303120 0x1ac26e0bfc6f 0x19c6486bfc7e))) (N 2303960 (N 2303147 (L 0x1b8688cbfc3f) (nl 2303203 0x19c628cbfc7e 0x1b826a4bfc6f)) (N 2303986 (L 0x1ac6446bfc7e) (nl 2303987 0x1b8684cbfc5f 0x1ac624cbfc7e)))) (N 2306596 (N 2305874 (N 2305030 (L 0x1b84664bfc6f) (nl 2305784 0x1b8688cbfc3f 0x1b8688abfc3f)) (N 2305875 (L 0x1ac61c8bfc3f) (nl 2305962 0x19c61c8bfc5f 0x19c43c8bfc7e))) (N 2306714 (N 2306712 (L 0x1b86886bfc3f) (nl 2306713 0x1b86886bfc3f 0x1ac61c4bfc3f)) (N 2306715 (L 0x19c61c4bfc5f) (nl 2306717 0x1ac61c4bfc3f 0x78a70c4bf77e)))))) (N 2936417 (N 2311758 (N 2309238 (N 2307557 (N 2306773 (L 0x19c45c4bfc7e) (nl 2307553 0x1ac25c4bfc7e 0x1b8688cbfc3f)) (N 2308394 (L 0x19c708cbfc6f) (nl 2308397 0x1b8684cbfc5f 0x1ac704cbfc6f))) (N 2310077 (N 2309239 (L 0x1ac61c8bfc3f) (nl 2310076 0x19c61c8bfc5f 0x1b461a4bfc3f)) (N 2310078 (L 0x1ac61c4bfc3f) (nl 2310917 0x19c61c4bfc5f 0x1b8688cbfc3f)))) (N 2934015 (N 2312632 (N 2312602 (L 0x1b8684cbfc5f) (nl 2312604 0x1ac61c2bfc3f 0x78a70c2bf77e)) (N 2312660 (L 0x19c45e0bfc6f) (nl 2934008 0x1ac25e0bfc6f 0x1b4628cf7c3f))) (N 2936357 (N 2934733 (L 0x19562c977c3f) (nl 2934740 0x1b4628cf7c3f 0x19562c977c3f)) (N 2936364 (L 0x1b46486f7c3f) (nl 2936415 0x19564c577c3f 0x1b46286f7c3f))))) (N 2940800 (N 2939264 (N 2938938 (N 2936473 (L 0x19662c577c3f) (nl 2938097 0x1b426c577c3f 0x1b4624d77c3f)) (N 2939061 (L 0x1b4628cf7c3f) (nl 2939235 0x19562c977c3f 0x19c43c9b7c3f))) (N 2940743 (N 2940736 (L 0x19c23c9b7c5f) (nl 2940738 0x1b46286f7c3f 0x19662c577c3f)) (N 2940744 (L 0x19562c377c3f) (nl 2940772 0x78370c5b5efe 0x19c46c5b7c3f)))) (N 2944107 (N 2942418 (N 2940801 (L 0x1ac26c5b7c3f) (nl 2941584 0x19c26c5b7c5f 0x19c628db7c3f)) (N 2942424 (L 0x1b4624d77c3f) (nl 2942425 0x1ac624db7c3f 0x19c624db7c5f))) (N 2944164 (N 2944108 (L 0x194e2c577c3f) (nl 2944136 0x78370c5b5efe 0x19c46c5b7c3f)) (N 2944165 (L 0x1ac26c5b7c3f) (nl 2944281 0x19c26c5b7c5f 0x19c43c5b7c3f)))))))) (N 2965191 (N 2961703 (N 2959186 (N 2958462 (N 2958402 (N 2958368 (N 2945151 (L 0x78a23e1b76fe) (nl 2945963 0x19c2a8dd7c6f 0x19c4a4dd7c6f)) (N 2958375 (L 0x1b4648cefc3f) (nl 2958400 0x19564c96fc3f 0x1b4628cefc3f))) (N 2958433 (N 2958404 (L 0x19662c96fc3f) (nl 2958405 0x19562c96fc3f 0x78370c9adefe)) (N 2958458 (L 0x19c46c9afc3f) (nl 2958461 0x1b426c96fc3f 0x1ac26c9afc3f)))) (N 2959125 (N 2959093 (N 2958463 (L 0x19c26c9afc5f) (nl 2959067 0x78c26c9eb6fe 0x1b4648cefc3f)) (N 2959100 (L 0x1b4648cefc3f) (nl 2959121 0x19564c96fc3f 0x1b4628cefc3f))) (N 2959130 (N 2959127 (L 0x1b4628cefc3f) (nl 2959129 0x19662c96fc3f 0x19562c96fc3f)) (N 2959158 (L 0x78362e1adefe) (nl 2959183 0x19c46c9afc3f 0x1b426c96fc3f))))) (N 2960754 (N 2959965 (N 2959905 (N 2959187 (L 0x1ac26c9afc3f) (nl 2959188 0x19c26c9afc5f 0x78a26e1af6fe)) (N 2959912 (L 0x1b4648aefc3f) (nl 2959963 0x19564c96fc3f 0x1b4628aefc3f))) (N 2960749 (N 2960021 (L 0x19662c96fc3f) (nl 2960745 0x1b426c96fc3f 0x1b46486efc3f)) (N 2960751 (L 0x1b46486efc3f) (nl 2960753 0x19664c56fc3f 0x19564c56fc3f)))) (N 2960861 (N 2960803 (N 2960775 (L 0x78364e1adefe) (nl 2960777 0x1b46486efc3f 0x19664c56fc3f)) (N 2960806 (L 0x1b46286efc3f) (nl 2960835 0x19662c56fc3f 0x19c46c5afc3f))) (N 2960864 (N 2960862 (L 0x1b426c56fc3f) (nl 2960863 0x1b426c56fc3f 0x1ac26c5afc3f)) (N 2961594 (L 0x19c26c5afc5f) (nl 2961647 0x19c648dafc3f 0x19c628dafc3f)))))) (N 2963566 (N 2962517 (N 2962457 (N 2962434 (N 2961705 (L 0x1b82c8dafc3f) (nl 2962431 0x19c2c8dcfc6f 0x1b4644d6fc3f)) (N 2962435 (L 0x1ac644dafc3f) (nl 2962436 0x19c644dafc5f 0x78c644deb6fe))) (N 2962487 (N 2962485 (L 0x1b4644d6fc3f) (nl 2962486 0x1b4624d6fc3f 0x1b4624d6fc3f)) (N 2962488 (L 0x1ac624dafc3f) (nl 2962515 0x19c624dafc5f 0x1b84c4dafc3f)))) (N 2963421 (N 2963272 (N 2962544 (L 0x19c4c4dcfc6f) (nl 2962545 0x1b82c4dafc5f 0x1ac2c4dcfc6f)) (N 2963298 (L 0x1b4648cefc3f) (nl 2963326 0x1b4648cefc3f 0x1b4628cefc3f))) (N 2963504 (N 2963446 (L 0x19564c96fc3f) (nl 2963448 0x1b4628cefc3f 0x19662c96fc3f)) (N 2963537 (L 0x1b426c96fc3f) (nl 2963538 0x19561c96fc3f 0x78370c9adefe))))) (N 2965096 (N 2964286 (N 2963624 (N 2963594 (L 0x19c45c9afc3f) (nl 2963595 0x1ac25c9afc3f 0x19c25c9afc5f)) (N 2963654 (L 0x19c43c9afc3f) (nl 2964284 0x78c23c9eb6fe 0x1b4628aefc3f))) (N 2964320 (N 2964291 (L 0x19662c96fc3f) (nl 2964292 0x19562c96fc3f 0x78370c9adefe)) (N 2964348 (L 0x19c46c9afc3f) (nl 2964349 0x1ac26c9afc3f 0x19c26c9afc5f)))) (N 2965159 (N 2965104 (N 2965098 (L 0x1b46486efc3f) (nl 2965103 0x19664c56fc3f 0x19564c56fc3f)) (N 2965130 (L 0x78370c5adefe) (nl 2965133 0x19662c56fc3f 0x78370c5adefe))) (N 2965187 (N 2965161 (L 0x19c46c5afc3f) (nl 2965186 0x19c46c5afc3f 0x1b426c56fc3f)) (N 2965188 (L 0x1ac26c5afc3f) (nl 2965189 0x19c26c5afc5f 0x1ac26c5afc3f))))))) (N 2985251 (N 2967859 (N 2966813 (N 2966778 (N 2965973 (N 2965944 (L 0x78c26c5eb6fe) (nl 2965971 0x19c648dafc3f 0x19c628dafc3f)) (N 2966027 (L 0x19c628dafc3f) (nl 2966031 0x1b82c8dafc3f 0x19c2c8dcfc6f))) (N 2966810 (N 2966784 (L 0x1b4644d6fc3f) (nl 2966785 0x1ac644dafc3f 0x19c644dafc5f)) (N 2966811 (L 0x1b4624d6fc3f) (nl 2966812 0x1ac624dafc3f 0x19c624dafc5f)))) (N 2967655 (N 2966843 (N 2966815 (L 0x1ac624dafc3f) (nl 2966839 0x78a704daf6fe 0x1b84c4dafc3f)) (N 2966868 (L 0x19c4c4dcfc6f) (nl 2966871 0x1b82c4dafc5f 0x1ac2c4dcfc6f))) (N 2967712 (N 2967656 (L 0x19562c96fc3f) (nl 2967684 0x78370c9adefe 0x19c46c9afc3f)) (N 2967713 (L 0x1ac26c9afc3f) (nl 2967829 0x19c26c9afc5f 0x19c43c9afc3f))))) (N 2969482 (N 2968584 (N 2968550 (N 2968494 (L 0x78a23e1af6fe) (nl 2968523 0x19662c56fc3f 0x19c46c5afc3f)) (N 2968551 (L 0x1b426c56fc3f) (nl 2968552 0x1ac26c5afc3f 0x19c26c5afc5f))) (N 2968642 (N 2968612 (L 0x78370c5adefe) (nl 2968640 0x19c45c5afc3f 0x1ac25c5afc3f)) (N 2969391 (L 0x78a25e1af6fe) (nl 2969424 0x1b82c8dafc3f 0x19c618dafc3f)))) (N 2982793 (N 2970266 (N 2970232 (L 0x19c2c8dcfc6f) (nl 2970264 0x1b82c4dafc5f 0x1ac614dafc3f)) (N 2970294 (L 0x78a704daf6fe) (nl 2970322 0x19c4c4dcfc6f 0x1ac2c4dcfc6f))) (N 2983576 (N 2982851 (L 0x19c62c93fc3f) (nl 2983518 0x19c26c53fc7e 0x19c62c93fc3f)) (N 2985142 (L 0x19c26e13fc6f) (nl 2985195 0x19c64c53fc3f 0x19c62c53fc3f)))))) (N 3007181 (N 2989575 (N 2987926 (N 2986875 (N 2985253 (L 0x1b826c53fc3f) (nl 2986824 0x19c26e13fc6f 0x19c64473fc7e)) (N 2986877 (L 0x1b8684d3fc3f) (nl 2986933 0x19c624d3fc7e 0x1b826653fc6f))) (N 2989492 (N 2988042 (L 0x19c61c93fc3f) (nl 2988680 0x19c23c93fc7e 0x19c62c93fc3f)) (N 2989519 (L 0x19c64c53fc3f) (nl 2989521 0x19c62c53fc3f 0x19c62c53fc3f)))) (N 2992883 (N 2991203 (N 2989579 (L 0x1b826d13fc3f) (nl 2991199 0x19c26c53fc7e 0x1b8684d3fc3f)) (N 2992044 (L 0x19c704d3fc6f) (nl 2992247 0x19c62c93fc3f 0x19c23e13fc6f))) (N 2993030 (N 2992939 (L 0x19c62c53fc3f) (nl 2992972 0x1b826d13fc3f 0x19c61c53fc3f)) (N 2994654 (L 0x19c25e13fc6f) (nl 3007178 0x19c704d3fc6f 0x1b8688cbfc3f))))) (N 3009527 (N 3007906 (N 3007211 (N 3007182 (L 0x1ac62c8bfc3f) (nl 3007183 0x19c62c8bfc5f 0x78a70c4bf6fe)) (N 3007239 (L 0x19c46c4bfc7e) (nl 3007903 0x1ac26c4bfc7e 0x1b8688cbfc3f))) (N 3007936 (N 3007907 (L 0x1ac62c8bfc3f) (nl 3007908 0x19c62c8bfc5f 0x78a62e0bf6fe)) (N 3007964 (L 0x19c46e0bfc6f) (nl 3008741 0x1ac26e0bfc6f 0x1b8688abfc3f)))) (N 3009582 (N 3009532 (N 3009530 (L 0x1b86886bfc3f) (nl 3009531 0x1ac64c4bfc3f 0x19c64c4bfc5f)) (N 3009553 (L 0x78a62e0bf6fe) (nl 3009581 0x1b86886bfc3f 0x1b86886bfc3f))) (N 3009611 (N 3009583 (L 0x1b86886bfc3f) (nl 3009584 0x1ac62c4bfc3f 0x19c62c4bfc5f)) (N 3009640 (nl 3009613 0x1b846c4bfc3f 0x19c46e0bfc6f) (nl 3009641 0x1b826c4bfc5f 0x1ac26e0bfc6f))))))))) (N 3698482 (N 3670578 (N 3665656 (N 3013939 (N 3013062 (N 3011265 (N 3010481 (N 3010423 (L 0x19c6486bfc7e) (nl 3010425 0x1b8688cbfc3f 0x19c628cbfc7e)) (N 3011212 (L 0x1b826a4bfc6f) (nl 3011264 0x1ac6446bfc7e 0x1b8684cbfc5f))) (N 3012314 (N 3011293 (L 0x1ac624cbfc7e) (nl 3012224 0x1b84664bfc6f 0x1b8688cbfc3f)) (N 3012315 (L 0x1ac61c8bfc3f) (nl 3012402 0x19c61c8bfc5f 0x19c43c8bfc7e)))) (N 3013906 (N 3013874 (N 3013068 (L 0x1b8688abfc3f) (nl 3013069 0x1ac62c8bfc3f 0x19c62c8bfc5f)) (N 3013880 (L 0x1b86886bfc3f) (nl 3013881 0x1ac64c4bfc3f 0x19c64c4bfc5f))) (N 3013909 (N 3013907 (L 0x1b86886bfc3f) (nl 3013908 0x1ac62c4bfc3f 0x19c62c4bfc5f)) (N 3013911 (L 0x1ac62c4bfc3f) (nl 3013935 0x78a70c4bf6fe 0x1b846d0bfc3f))))) (N 3017272 (N 3015591 (N 3014747 (N 3013964 (L 0x19c46c4bfc7e) (nl 3013967 0x1b826d0bfc5f 0x1ac26c4bfc7e)) (N 3014751 (L 0x1b8688cbfc3f) (nl 3015588 0x19c708cbfc6f 0x1b8684cbfc5f))) (N 3016607 (N 3016432 (L 0x1ac704cbfc6f) (nl 3016433 0x1ac62c8bfc3f 0x19c62c8bfc5f)) (N 3017270 (L 0x19c43e0bfc6f) (nl 3017271 0x1b462a4bfc3f 0x1ac62c4bfc3f)))) (N 3017418 (N 3017360 (N 3017299 (L 0x19c62c4bfc5f) (nl 3017328 0x1b846d0bfc3f 0x1b826d0bfc5f)) (N 3017362 (L 0x1ac61c4bfc3f) (nl 3017390 0x78a70c4bf6fe 0x19c45e0bfc6f))) (N 3665648 (N 3018202 (L 0x1ac25e0bfc6f) (nl 3019042 0x19c708cbfc6f 0x1ac704cbfc6f)) (N 3665652 (L 0x1b4648cefc3f) (nl 3665654 0x1b4648cefc3f 0x19664c56fc3f)))))) (N 3667243 (N 3666408 (N 3665741 (N 3665712 (N 3665657 (L 0x19564c96fc3f) (nl 3665683 0x78370c9addfe 0x19662c96fc3f)) (N 3665739 (L 0x19c46c9afc3f) (nl 3665740 0x1b426c96fc3f 0x1ac26c9afc3f))) (N 3666379 (N 3666373 (L 0x19c26c9afc5f) (nl 3666377 0x1b4648cefc3f 0x1b4648cefc3f)) (N 3666381 (L 0x19664c56fc3f) (nl 3666382 0x19564c96fc3f 0x78364e1addfe)))) (N 3667189 (N 3666465 (N 3666437 (L 0x19662c96fc3f) (nl 3666464 0x19c46c9afc3f 0x1b426c96fc3f)) (N 3666466 (L 0x1ac26c9afc3f) (nl 3667185 0x19c26c9afc5f 0x1b4648aefc3f))) (N 3667194 (N 3667191 (L 0x1b4648aefc3f) (nl 3667193 0x19664c36fc3f 0x19564c96fc3f)) (N 3667215 (L 0x78364e1addfe) (nl 3667217 0x1b4648aefc3f 0x19664c36fc3f))))) (N 3668899 (N 3667304 (N 3667301 (N 3667246 (L 0x1b4628aefc3f) (nl 3667275 0x19662c96fc3f 0x19c46c9afc3f)) (N 3667302 (L 0x1b426c96fc3f) (nl 3667303 0x1b426c96fc3f 0x1ac26c9afc3f))) (N 3668058 (N 3668032 (L 0x19c26c9afc5f) (nl 3668055 0x19664c56fc3f 0x1b46486efc3f)) (N 3668142 (L 0x19664c56fc3f) (nl 3668873 0x1b426c56fc3f 0x19c648dafc3f)))) (N 3669738 (N 3669713 (N 3668983 (L 0x19c648dafc3f) (nl 3669712 0x1b82c8dafc3f 0x1b4644d6fc3f)) (N 3669714 (L 0x1ac644dafc3f) (nl 3669737 0x19c644dafc5f 0x1b4644d6fc3f))) (N 3669766 (N 3669739 (L 0x1b4644d6fc3f) (nl 3669740 0x1ac644dafc3f 0x19c644dafc5f)) (N 3669795 (L 0x1b4624d6fc3f) (nl 3669824 0x1b84c4dafc3f 0x1b82c4dafc5f))))))) (N 3674991 (N 3672382 (N 3671543 (N 3670847 (N 3670816 (N 3670698 (L 0x1b4648cefc3f) (nl 3670700 0x1b4648cefc3f 0x19664c56fc3f)) (N 3670819 (L 0x19661c96fc3f) (nl 3670845 0x78370c9addfe 0x19c45c9afc3f))) (N 3670877 (N 3670874 (L 0x19c45c9afc3f) (nl 3670875 0x19c25c9afc5f 0x1ac25c9afc3f)) (N 3671536 (L 0x78c25c9eb5fe) (nl 3671538 0x1b4648aefc3f 0x19664c36fc3f)))) (N 3671626 (N 3671573 (N 3671544 (L 0x19564c96fc3f) (nl 3671570 0x78370c9addfe 0x19662c96fc3f)) (N 3671599 (L 0x78370c9addfe) (nl 3671601 0x19c46c9afc3f 0x19c46c9afc3f))) (N 3671629 (N 3671627 (L 0x1b426c96fc3f) (nl 3671628 0x1ac26c9afc3f 0x19c26c9afc5f)) (N 3671631 (L 0x1ac26c9afc3f) (nl 3672376 0x78c26c9eb5fe 0x1b46486efc3f))))) (N 3674064 (N 3673252 (N 3672468 (N 3672385 (L 0x19664c56fc3f) (nl 3672440 0x78370c3addfe 0x19c46c5afc3f)) (N 3673223 (L 0x1ac26c5afc3f) (nl 3673225 0x19c648dafc3f 0x19c648dafc3f))) (N 3674058 (N 3673308 (L 0x19c628dafc3f) (nl 3673310 0x1b82c8dafc3f 0x19c2c8dcfc6f)) (N 3674062 (L 0x1b4644d6fc3f) (nl 3674063 0x1b4644d6fc3f 0x1ac644dafc3f)))) (N 3674150 (N 3674092 (N 3674065 (L 0x19c644dafc5f) (nl 3674067 0x1ac644dafc3f 0x78a704daf5fe)) (N 3674120 (L 0x1ac624dafc3f) (nl 3674122 0x1b84c4dafc3f 0x19c4c4dcfc6f))) (N 3674934 (N 3674907 (L 0x1ac2c4dcfc6f) (nl 3674908 0x19564c96fc3f 0x78370c9addfe)) (N 3674963 (L 0x19662c96fc3f) (nl 3674990 0x19c46c9afc3f 0x1b426c96fc3f)))))) (N 3692447 (N 3690072 (N 3675891 (N 3675052 (N 3674992 (L 0x1ac26c9afc3f) (nl 3675024 0x19c26c9afc5f 0x78370c9addfe)) (N 3675080 (L 0x19c45c9afc3f) (nl 3675082 0x1ac25c9afc3f 0x78a25e1af5fe))) (N 3677543 (N 3676703 (L 0x19c45c5afc3f) (nl 3676761 0x19c618dafc3f 0x19c2c8dcfc6f)) (N 3677573 (L 0x1ac614dafc3f) (nl 3690045 0x19c4c4dcfc6f 0x19c64c53fc3f)))) (N 3690855 (N 3690770 (N 3690128 (L 0x19c62c93fc3f) (nl 3690130 0x1b826c53fc3f 0x19c26c53fc7e)) (N 3690797 (L 0x19c64c53fc3f) (nl 3690853 0x19c62c93fc3f 0x1b826c53fc3f))) (N 3691691 (N 3691582 (L 0x19c26e13fc6f) (nl 3691635 0x19c64c33fc3f 0x19c62c93fc3f)) (N 3691693 (L 0x1b826c33fc3f) (nl 3692421 0x19c26e13fc6f 0x19c64c53fc3f))))) (N 3695959 (N 3694155 (N 3694103 (N 3692531 (L 0x19c64c53fc3f) (nl 3694101 0x1b826c53fc3f 0x1b8684d3fc3f)) (N 3694127 (L 0x19c64473fc7e) (nl 3694129 0x1b8684d3fc3f 0x19c64473fc7e))) (N 3695207 (N 3694213 (L 0x1b8684d3fc3f) (nl 3695205 0x1b826653fc6f 0x19c61c93fc3f)) (N 3695265 (L 0x19c61c93fc3f) (nl 3695932 0x19c25c53fc7e 0x19c64c33fc3f)))) (N 3696800 (N 3696019 (N 3695961 (L 0x19c62c93fc3f) (nl 3696015 0x19c62c93fc3f 0x1b826d13fc3f)) (N 3696771 (L 0x19c26c33fc7e) (nl 3696773 0x19c64c53fc3f 0x19c64c53fc3f))) (N 3698451 (N 3696856 (L 0x19c62c53fc3f) (nl 3696858 0x1b826d13fc3f 0x19c26c53fc7e)) (N 3698455 (L 0x1b8684d3fc3f) (nl 3698480 0x19c704d3fc6f 0x1b8684d3fc3f)))))))) (N 3721218 (N 3716810 (N 3715159 (N 3714433 (N 3699470 (N 3699323 (N 3698538 (L 0x19c704d3fc6f) (nl 3699296 0x1b8384d3fc6f 0x19968c93fc3f)) (N 3699379 (L 0x19c62c93fc3f) (nl 3699412 0x1b826d13fc3f 0x19c61c93fc3f))) (N 3701931 (N 3700251 (L 0x19c25e13fc6f) (nl 3700309 0x19c61c53fc3f 0x19c25e13fc6f)) (N 3701933 (L 0x1b8684d3fc3f) (nl 3714430 0x19c704d3fc6f 0x1b8688cbfc3f)))) (N 3714488 (N 3714459 (N 3714434 (L 0x1ac64c4bfc3f) (nl 3714435 0x19c64c4bfc5f 0x78a70c4bf5fe)) (N 3714460 (L 0x1b8688cbfc3f) (nl 3714461 0x1ac62c8bfc3f 0x19c62c8bfc5f))) (N 3714518 (N 3714490 (L 0x1b846c4bfc3f) (nl 3714517 0x19c46c4bfc7e 0x1b826c4bfc5f)) (N 3715155 (L 0x1ac26c4bfc7e) (nl 3715158 0x1b8688cbfc3f 0x1ac64c4bfc3f))))) (N 3715972 (N 3715215 (N 3715185 (N 3715160 (L 0x19c64c4bfc5f) (nl 3715184 0x78a61e0bf5fe 0x1b8688cbfc3f)) (N 3715186 (L 0x1ac62c8bfc3f) (nl 3715213 0x19c62c8bfc5f 0x1b846c4bfc3f))) (N 3715967 (N 3715242 (L 0x19c46e0bfc6f) (nl 3715243 0x1b826c4bfc5f 0x1ac26e0bfc6f)) (N 3715970 (L 0x1b8688abfc3f) (nl 3715971 0x1ac64c2bfc3f 0x19c64c2bfc5f)))) (N 3716051 (N 3716022 (N 3715993 (L 0x78a62e0bf5fe) (nl 3716021 0x1b8688abfc3f 0x1b8688abfc3f)) (N 3716023 (L 0x1b8688abfc3f) (nl 3716024 0x1ac62c8bfc3f 0x19c62c8bfc5f))) (N 3716081 (N 3716053 (L 0x1b846c2bfc3f) (nl 3716080 0x19c46e0bfc6f 0x1b826c2bfc5f)) (N 3716808 (L 0x1ac26e0bfc6f) (nl 3716809 0x1b86886bfc3f 0x1ac64c4bfc3f)))))) (N 3719595 (N 3717703 (N 3716891 (N 3716835 (N 3716833 (L 0x19c64c4bfc5f) (nl 3716834 0x1b86886bfc3f 0x1b86886bfc3f)) (N 3716836 (L 0x1ac64c4bfc3f) (nl 3716862 0x19c64c4bfc5f 0x1b86886bfc3f))) (N 3717651 (N 3716920 (L 0x1b846c4bfc3f) (nl 3717649 0x1b826c4bfc5f 0x1b8688cbfc3f)) (N 3717675 (L 0x19c6486bfc7e) (nl 3717677 0x1b8688cbfc3f 0x19c6486bfc7e)))) (N 3718544 (N 3718491 (N 3717761 (L 0x1b8688cbfc3f) (nl 3718490 0x1b826a4bfc6f 0x1b8684cbfc5f)) (N 3718516 (L 0x1ac6446bfc7e) (nl 3718517 0x1b8684cbfc5f 0x1ac6446bfc7e))) (N 3719592 (N 3718573 (L 0x1b8684cbfc5f) (nl 3719476 0x1b84664bfc6f 0x1b8688cbfc3f)) (N 3719593 (L 0x1b8688cbfc3f) (nl 3719594 0x1ac61c8bfc3f 0x19c61c8bfc5f))))) (N 3720375 (N 3720321 (N 3719653 (N 3719597 (L 0x1ac61c8bfc3f) (nl 3719625 0x78a70c4bf5fe 0x19c45c4bfc7e)) (N 3720314 (L 0x1ac25c4bfc7e) (nl 3720320 0x1b8688abfc3f 0x1ac64c2bfc3f))) (N 3720348 (N 3720346 (L 0x19c64c2bfc5f) (nl 3720347 0x1b8688abfc3f 0x1ac62c8bfc3f)) (N 3720349 (L 0x19c62c8bfc5f) (nl 3720351 0x1ac62c8bfc3f 0x78a70c2bf5fe)))) (N 3721159 (N 3720407 (N 3720379 (L 0x1b846d0bfc3f) (nl 3720404 0x19c46c2bfc7e 0x1b826d0bfc5f)) (N 3721154 (L 0x1ac26c2bfc7e) (nl 3721158 0x1b86886bfc3f 0x1b86886bfc3f))) (N 3721163 (N 3721160 (L 0x1ac64c4bfc3f) (nl 3721161 0x19c64c4bfc5f 0x1ac64c4bfc3f)) (N 3721188 (L 0x78a70c4bf5fe) (nl 3721216 0x1ac62c4bfc3f 0x1b846d0bfc3f))))))) (N 4426873 (N 3725479 (N 3723685 (N 3722086 (N 3722003 (N 3721246 (L 0x19c46c4bfc7e) (nl 3721999 0x1ac26c4bfc7e 0x1b8688cbfc3f)) (N 3722028 (L 0x19c708cbfc6f) (nl 3722030 0x1b8688cbfc3f 0x19c708cbfc6f))) (N 3722870 (N 3722840 (L 0x1b8388cbfc6f) (nl 3722843 0x1b8684cbfc5f 0x1ac704cbfc6f)) (N 3722898 (L 0x1ac704cbfc6f) (nl 3723684 0x1b8584cbfc6f 0x1a968c8bfc3f)))) (N 3723800 (N 3723712 (N 3723710 (L 0x19968c8bfc5f) (nl 3723711 0x1b462a8bfc3f 0x1ac62c8bfc3f)) (N 3723739 (L 0x19c62c8bfc5f) (nl 3723768 0x1b846d0bfc3f 0x1b826d0bfc5f))) (N 3723858 (N 3723802 (L 0x1ac61c8bfc3f) (nl 3723830 0x78970c8bf5fe 0x19c45e0bfc6f)) (N 3724639 (L 0x1ac25e0bfc6f) (nl 3724669 0x1ac61c4bfc3f 0x19c45e0bfc6f))))) (N 4423303 (N 4421798 (N 4421715 (N 3725481 (L 0x1b8688cbfc3f) (nl 3726321 0x19c708cbfc6f 0x1ac704cbfc6f)) (N 4421740 (L 0x19c70c4be3fe) (nl 4421742 0x1b86886be3bf 0x19c70c4be3fe))) (N 4422467 (N 4422440 (L 0x1b838c4be3fe) (nl 4422465 0x19c61e0be3fe 0x1b8628cbe73f)) (N 4422523 (L 0x19c62e0be3fe) (nl 4423252 0x1b826e0be77e 0x19c62e0be3fe)))) (N 4424117 (N 4424089 (N 4423305 (L 0x1b8628abe73f) (nl 4423361 0x19c62e0be3fe 0x1b826e0be77e)) (N 4424091 (L 0x1b86886be3bf) (nl 4424115 0x19c62e0be3fe 0x1b86886be3bf))) (N 4425771 (N 4424143 (L 0x19c61e0be3fe) (nl 4424201 0x1b86886be3bf 0x1b826e0be77e)) (N 4425797 (L 0x1b86864be3fe) (nl 4425825 0x1b86864be3fe 0x1b86864be3fe)))))) (N 5130584 (N 4431919 (N 4428468 (N 4427631 (N 4426877 (L 0x1b8618cbe73f) (nl 4427627 0x19c70c4be3fe 0x1b8628abe73f)) (N 4428439 (L 0x19c70c2be3fe) (nl 4428443 0x1b86886be3bf 0x19c70c4be3fe))) (N 4430150 (N 4428470 (L 0x1b86886be3bf) (nl 4428526 0x19c70c4be3fe 0x1b838c4be3fe)) (N 4430991 (L 0x1b8704cbe77e) (nl 4431082 0x1b0e2b0be3bf 0x19970d0be3fe)))) (N 5129050 (N 5128995 (N 4431921 (L 0x1b461a4be3bf) (nl 4433601 0x19c70c4be3fe 0x1b8704cbe77e)) (N 5129021 (L 0x1ac70c4bd3fe) (nl 5129022 0x1b868c4dc7fe 0x1ac70c4bd3fe))) (N 5129747 (N 5129720 (L 0x1b858c4bd3fe) (nl 5129746 0x1ac61e0bd3fe 0x1b868c4dc7fe)) (N 5129775 (L 0x1ac62e0bd3fe) (nl 5130532 0x1b846e0bd77e 0x1ac62e0bd3fe))))) (N 5134154 (N 5131397 (N 5131370 (N 5130585 (L 0x1b868c2dc7fe) (nl 5130613 0x1ac62e0bd3fe 0x1b846e0bd77e)) (N 5131371 (L 0x1b868c4dc7fe) (nl 5131396 0x1ac62e0bd3fe 0x1b868c4dc7fe))) (N 5132211 (N 5131424 (L 0x1ac61e0bd3fe) (nl 5131453 0x1b868c4dc7fe 0x1b846e0bd77e)) (N 5132237 (L 0x1b868a4bd3fe) (nl 5132265 0x1b868a4bd3fe 0x1b868a4bd3fe)))) (N 5135750 (N 5134911 (N 5134157 (L 0x1b868c4dc7fe) (nl 5134908 0x1ac70c4bd3fe 0x1b868c2dc7fe)) (N 5135720 (L 0x1ac70c2bd3fe) (nl 5135723 0x1b868c4dc7fe 0x1ac70c4bd3fe))) (N 5138272 (N 5135778 (L 0x1ac70c4bd3fe) (nl 5136590 0x1b858c4bd3fe 0x1b8708cbd77e)) (N 5139201 (nl 5138362 0x1b862d0dc7fe 0x1a970d0bd3fe) (nl 5140041 0x1ac70c4bd3fe 0x1b8708cbd77e))))))))))

set_option maxRecDepth 200000 in
private def wTree1 : WTree := N 44735651 (N 43246246 (N 22761286 (N 22054120 (N 22028079 (N 22003836 (N 22003773 (N 22003023 (N 22002845 (L 0x1b0c9f8fb327) (nl 22002936 0x1b0caf8fb327 0x191f0dbbb617)) (N 22003053 (nl 22003052 0x19c43f9bb327 0x19c23f9bb347) (nl 22003657 0x78c23f9bb3f4 0x1b0ccf4fb1a7))) (N 22003778 (N 22003775 (L 0x1b0c9f4fb327) (nl 22003777 0x192f0d7bb617 0x191f0d7bb617)) (N 22003834 (nl 22003806 0x78a61f5b97f4 0x19c45f5bb1a7) (nl 22003835 0x1ac25f5bb1a7 0x19c25f5bb1c7)))) (N 22005488 (N 22005455 (N 22004618 (L 0x78c25f5bb3f4) (nl 22004676 0x199709fbb627 0x19c259ff3372)) (N 22005459 (nl 22005458 0x1b8615fbb617 0x1a9705fbb627) (nl 22005460 0x199705fbb647 0x789705fbb3f4))) (N 22028043 (N 22027231 (nl 22005516 0x19c455ff3372 0x1ac255ff3372) (nl 22027238 0x1b14af8f7327 0x191f0dbb7617)) (N 22028075 (nl 22028050 0x1b14cf4f71a7 0x191f0d7b7617) (nl 22028077 0x1b0caf4f7327 0x192f0d7b7617))))) (N 22052431 (N 22028920 (N 22028133 (N 22028080 (L 0x191f0d7b7617) (nl 22028108 0x78a62f5b57f4 0x19c46f5b71a7)) (N 22028137 (nl 22028136 0x1b826d7b7617 0x1ac26f5b71a7) (nl 22028138 0x19c26f5b71c7 0x78c26f5b73f4))) (N 22029761 (N 22029757 (nl 22028978 0x199709fb7627 0x19c269ff3372) (nl 22029760 0x1b8625fb7617 0x1a9705fb7627)) (N 22029790 (nl 22029762 0x199705fb7647 0x789705fb73f4) (nl 22029818 0x19c465ff3372 0x1ac265ff3372)))) (N 22052522 (N 22052439 (N 22052435 (L 0xab445f4efc27) (nl 22052437 0x1b0ccf4ef327 0x192f0d7af617)) (N 22052466 (nl 22052440 0x19564f5af297 0x78964f5ad7f4) (nl 22052495 0x192f0d7af617 0x19c46f5af2a7))) (N 22053307 (N 22052524 (nl 22052523 0x1b426f5af297 0x1ac26f5af2a7) (nl 22053280 0x19c26f5af2c7 0x198f09faf627)) (N 22053365 (nl 22053363 0x198f09faf627 0x1b826bdaf627) (nl 22054117 0x19c269feb374 0x1b0f05faf617)))))) (N 22735245 (N 22102898 (N 22054177 (N 22054146 (N 22054121 (L 0x1a8f05faf627) (nl 22054122 0x198f05faf647 0x788f05faf3f4)) (N 22054148 (nl 22054147 0x1b0f05faf617 0x1a8f05faf627) (nl 22054175 0x198f05faf647 0x1b8467daf627))) (N 22078510 (N 22054204 (L 0x19c465feb374) (nl 22054205 0x1b8267daf647 0x1ac265feb374)) (N 22078537 (nl 22078535 0x191f07d3f674 0x1b8627d3f627) (nl 22078593 0x192f07d3f672 0x1b8267d3f672)))) (N 22734403 (N 22102953 (N 22102924 (L 0x1a1f07cbf674) (nl 22102925 0x1b8627cbf647 0x1a2f07cbf672)) (N 22710822 (nl 22710010 0x1b8467cbf672 0x1b843dafbc27) (nl 22734396 0x1b845d6fbc27 0x1b843daf7c27))) (N 22735236 (N 22735208 (nl 22735182 0x19562f9b7c17 0x1b846d6f7c27) (nl 22735215 0x1b845d6f7c27 0x19564f5b7c17)) (N 22735242 (nl 22735240 0x1b843d6f7c27 0x1b843d6f7c27) (nl 22735244 0x19662f5b7c17 0x19562f5b7c17))))) (N 22759600 (N 22736143 (N 22735301 (N 22735273 (L 0x78362f5b5f74) (nl 22735298 0x19c46f5b7c27 0x1b826d7b7c17)) (N 22735303 (nl 22735302 0x1ac26f5b7c27 0x19c26f5b7c47) (nl 22736085 0x78a23f5b7774 0x19c629ff3c27))) (N 22736927 (N 22736925 (nl 22736922 0x19c269ff3c66 0x1b8625fb7c17) (nl 22736926 0x1ac625ff3c27 0x19c625ff3c47)) (N 22736983 (nl 22736955 0x78a625ff3772 0x19c465ff3c66) (nl 22759596 0x1ac265ff3c66 0x1b845d6efc27)))) (N 22759688 (N 22759605 (N 22759602 (L 0x1b845d6efc27) (nl 22759604 0x19661f5afc17 0x19564f5afc17)) (N 22759660 (nl 22759631 0x78364f5adf74 0x19662f5afc17) (nl 22759687 0x19c46f5afc27 0x1b825d7afc17))) (N 22760528 (N 22760445 (nl 22759689 0x1ac26f5afc27 0x19c26f5afc47) (nl 22760472 0x19c619febc27 0x19c629febc27)) (N 22761282 (nl 22760530 0x1b829afafc27 0x19c269febc66) (nl 22761285 0x1b8615fafc17 0x1ac615febc27))))))) (N 23517367 (N 23466880 (N 22810089 (N 22761369 (N 22761312 (N 22761287 (L 0x19c615febc47) (nl 22761311 0x78a615feb774 0x1b8615fafc17)) (N 22761340 (nl 22761313 0x1ac625febc27 0x19c625febc47) (nl 22761342 0x1b8496fafc27 0x19c465febc66))) (N 22785700 (N 22761370 (L 0x1b8296fafc47) (nl 22785675 0x1ac265febc66 0x191e86f3fc74)) (N 22785758 (nl 22785702 0x1b8627d3fc27 0x192e27d3fc74) (nl 22810063 0x1b8267d3fc63 0x1a1e86ebfc74)))) (N 23442576 (N 23442460 (N 22810090 (L 0x1b8627cbfc47) (nl 22810118 0x1a2e27cbfc74 0x1b8467cbfc63)) (N 23442518 (nl 23442467 0x1b846d6f7c27 0x19564f5b7c17) (nl 23442520 0x1b843d6f7c27 0x19662f5b7c17))) (N 23466854 (N 23466848 (nl 23444200 0x1b826d7b7c17 0x1b8625fb7c17) (nl 23466852 0x1b446f4efc27 0x1b446f4efc27)) (N 23466857 (nl 23466856 0x19662f5afc17 0x19564f5afc17) (nl 23466878 0x78364f5adef4 0x1b845d6efc27))))) (N 23468539 (N 23466967 (N 23466938 (N 23466906 (L 0x19661f5afc17) (nl 23466909 0x1b443f4efc27 0x19662f5afc17)) (N 23466965 (nl 23466964 0x19c46f5afc27 0x1b825d7afc17) (nl 23466966 0x1b825d7afc17 0x1ac26f5afc27))) (N 23467808 (N 23467750 (nl 23467697 0x19c26f5afc47 0x19c629febc27) (nl 23467806 0x19c629febc27 0x1b829afafc27)) (N 23468537 (nl 23468534 0x19c269febc66 0x1b4625febc17) (nl 23468538 0x1ac625febc27 0x19c625febc47)))) (N 23468620 (N 23468589 (N 23468560 (L 0x78a625feb6f4) (nl 23468588 0x1b8615fafc17 0x1b8615fafc17)) (N 23468591 (nl 23468590 0x1b8615fafc17 0x1ac625febc27) (nl 23468618 0x19c625febc47 0x1b8496fafc27))) (N 23492978 (N 23468648 (nl 23468647 0x19c465febc66 0x1b8296fafc47) (nl 23492927 0x1ac265febc66 0x191e86f3fc74)) (N 23493036 (nl 23492980 0x1b8627d3fc27 0x193627d3fc74) (nl 23517315 0x1b8267d3fc63 0x1a1e86ebfc74)))))) (N 24224647 (N 24175842 (N 24174976 (N 24174135 (N 23517368 (L 0x1b8627cbfc47) (nl 23517396 0x1a3627cbfc74 0x1b8467cbfc63)) (N 24174161 (nl 24174158 0x19662f5afc17 0x1b845d6efc27) (nl 24174245 0x19661f5afc17 0x1b825d7afc17))) (N 24175816 (N 24175086 (nl 24175002 0x19c629febc27 0x19c619febc27) (nl 24175815 0x1b829afafc27 0x1b4625febc17)) (N 24175840 (nl 24175817 0x1ac625febc27 0x19c625febc47) (nl 24175841 0x1b8615fafc17 0x1b8615fafc17)))) (N 24200230 (N 24175898 (N 24175843 (L 0x1ac615febc27) (nl 24175869 0x19c615febc47 0x1b8615fafc17)) (N 24200204 (nl 24175927 0x1b8496fafc27 0x1b8296fafc47) (nl 24200206 0x1b8627d3fc27 0x192e27d3fc74))) (N 24224593 (N 24200258 (nl 24200232 0x1b8617d3fc27 0x193617d3fc74) (nl 24200316 0x1b8627d3fc27 0x1b8267d3fc63)) (N 24224619 (nl 24224594 0x1b8627cbfc47 0x1a2e27cbfc74) (nl 24224620 0x1b8617cbfc47 0x1a3617cbfc74))))) (N 43221971 (N 42514806 (N 24931900 (N 24224676 (L 0x1b8627cbfc47) (nl 24931874 0x1b8467cbfc63 0x1b8627cbe3f4)) (N 42513240 (nl 24931928 0x1b8617cbe3f4 0x1b8627cbe3f4) (nl 42513994 0x1b0e1f8fb30f 0x1b0e2f8fb30f))) (N 43221014 (N 42539192 (nl 42538380 0x1b0e4f4fb18f 0x1b162f8f730f) (nl 42563580 0x1b164f4f718f 0xab245f4efc2e)) (N 43221366 (nl 43221159 0x1b0e2f8fbc0f 0x1b0e2f8fbc0f) (nl 43221826 0x19961f9bbc0f 0x1b0e4f4fbc0f)))) (N 43245668 (N 43223885 (N 43222203 (L 0x1b0e4f4fbc0f) (nl 43222205 0x1b0e1f4fbc0f 0x19a61f5bbc0f)) (N 43245407 (nl 43245400 0x1b8616fbbc0f 0x1b162f8f7c0f) (nl 43245545 0x19962f9b7c0f 0x1b162f8f7c0f))) (N 43246212 (N 43245871 (nl 43245842 0x19962f9b7c0f 0x19c43f9b7c27) (nl 43246186 0x19c23f9b7c47 0x1b0e4f4f7c0f)) (N 43246240 (nl 43246219 0x1b164f4f7c0f 0x19964f5b7c0f) (nl 43246244 0x1b262f4f7c0f 0x1b0e2f4f7c0f)))))))) (N 43977910 (N 43271534 (N 43247931 (N 43246563 (N 43246307 (N 43246277 (N 43246248 (L 0x19a62f5b7c0f) (nl 43246249 0x19962f5b7c0f 0x78362f3b5f63)) (N 43246305 (nl 43246302 0x19c46f5b7c27 0x1b826f5b7c0f) (nl 43246306 0x1ac26f5b7c27 0x19c26f5b7c47))) (N 43246385 (N 43246331 (L 0x78a23f5b7763) (nl 43246357 0x1b0e4f4f7c0f 0x1b164f4f7c0f)) (N 43246505 (nl 43246480 0x1b262f4f7c0f 0x19964f5b7c0f) (nl 43246507 0x1b0e2f4f7c0f 0x19a62f5b7c0f)))) (N 43246713 (N 43246625 (N 43246596 (L 0x1b826f5b7c0f) (nl 43246597 0x19961f5b7c0f 0x78361f5b5f63)) (N 43246654 (nl 43246653 0x19c45f5b7c27 0x1ac25f5b7c27) (nl 43246683 0x19c25f5b7c47 0x19c43f5b7c27))) (N 43247553 (N 43247147 (nl 43247089 0x78a23f5b7763 0x199709fb7c27) (nl 43247437 0x19c269ff3c66 0x199709fb7c27)) (N 43247929 (nl 43247926 0x19c239ff3c66 0x1b8626fb7c0f) (nl 43247930 0x1a9705fb7c27 0x199705fb7c47))))) (N 43270692 (N 43270600 (N 43248187 (N 43247959 (L 0x78a625ff3763) (nl 43247987 0x19c465ff3c66 0x1ac265ff3c66)) (N 43248278 (nl 43248277 0x1b8626fb7c0f 0x1a9705fb7c27) (nl 43248365 0x199705fb7c47 0x19c435ff3c66))) (N 43270609 (N 43270606 (nl 43270604 0x1b261f4efc0f 0x1b0e4f4efc0f) (nl 43270608 0x19a61f5afc0f 0x19964f5afc0f)) (N 43270664 (nl 43270635 0x78364f3adf63 0x19a62f5afc0f) (nl 43270691 0x19c46f5afc27 0x1b826f5afc0f)))) (N 43271012 (N 43270865 (N 43270693 (L 0x1ac26f5afc27) (nl 43270745 0x19c26f5afc47 0x1b261f4efc0f)) (N 43270983 (nl 43270867 0x1b0e4f4efc0f 0x198e4f5afc0f) (nl 43270986 0x19a61f5afc0f 0x78361f5adf65))) (N 43271044 (N 43271041 (nl 43271014 0x19c45f5afc27 0x19c45f5afc27) (nl 43271042 0x19c25f5afc47 0x1ac25f5afc27)) (N 43271476 (nl 43271449 0x78a25f5af763 0x198f09fafc27) (nl 43271532 0x198f09fafc27 0x1b8319fafc27)))))) (N 43321093 (N 43272547 (N 43272291 (N 43271884 (N 43271824 (L 0x19c269febc66) (nl 43271826 0x198f09fafc27 0x198f09fafc27)) (N 43272289 (nl 43272286 0x19c259febc66 0x1b8616fafc0f) (nl 43272290 0x1a8f05fafc27 0x198f05fafc47))) (N 43272344 (N 43272316 (nl 43272315 0x78a615feb763 0x1b8616fafc0f) (nl 43272317 0x1a8f05fafc27 0x198f05fafc47)) (N 43272373 (nl 43272346 0x1b8515fafc27 0x19c465febc66) (nl 43272374 0x1b8315fafc47 0x1ac265febc66)))) (N 43272724 (N 43272665 (N 43272663 (L 0x1b0f06fafc0f) (nl 43272664 0x1b8616fafc0f 0x1a8f05fafc27)) (N 43272668 (nl 43272666 0x198f05fafc47 0x1a8f05fafc27) (nl 43272696 0x78a615feb763 0x19c455febc66))) (N 43296762 (N 43296704 (nl 43296679 0x1ac255febc66 0x191f07d3fc6c) (nl 43296706 0x1b8627d3fc27 0x192f07d3fc6c)) (N 43297056 (nl 43297052 0x1b8267d3fc6c 0x1b8617d3fc27) (nl 43321067 0x191f07d3fc6c 0x1a1f07cbfc6c))))) (N 43953819 (N 43953522 (N 43321441 (N 43321094 (L 0x1b8627cbfc47) (nl 43321122 0x1a2f07cbfc6c 0x1b8467cbfc6c)) (N 43953464 (nl 43321444 0x1b8617cbfc47 0x1a1f07cbfc6c) (nl 43953471 0x1b164f4f7c0f 0x19964f5b7c0f))) (N 43953783 (N 43953580 (nl 43953524 0x1b162f4f7c0f 0x19a62f5b7c0f) (nl 43953609 0x1b826f5b7c0f 0x1b164f4f7c0f)) (N 43953790 (nl 43953785 0x1b162f4f7c0f 0x19a62f5b7c0f) (nl 43953791 0x19962f5b7c0f 0x78362f5b5ee3)))) (N 43955472 (N 43954631 (N 43953847 (L 0x19c46f5b7c27) (nl 43953848 0x1ac26f5b7c27 0x19c26f5b7c47)) (N 43955465 (nl 43955204 0x199709fb7c27 0x1b8626fb7c0f) (nl 43955471 0x1b8626fb7c0f 0x1a9705fb7c27))) (N 43977860 (N 43977856 (nl 43977852 0x199705fb7c47 0x1b262f4efc0f) (nl 43977858 0x1b0e4f4efc0f 0x19a62f5afc0f)) (N 43977882 (nl 43977861 0x19964f5afc0f 0x78364f5adee3) (nl 43977884 0x1b164f4efc0f 0x19a61f5afc0f))))))) (N 44004246 (N 43979078 (N 43978206 (N 43977997 (N 43977968 (N 43977913 (L 0x1b262f4efc0f) (nl 43977942 0x19a62f5afc0f 0x19c46f5afc27)) (N 43977970 (nl 43977969 0x1b826f5afc0f 0x1b826f5afc0f) (nl 43977971 0x1ac26f5afc27 0x19c26f5afc47))) (N 43978150 (N 43978143 (L 0x1b262f4efc0f) (nl 43978145 0x1b164f4efc0f 0x19964f5afc0f)) (N 43978177 (nl 43978151 0x19964f5afc0f 0x78364f5adee3) (nl 43978180 0x19a62f5afc0f 0x78362f5adee5)))) (N 43978701 (N 43978234 (N 43978208 (L 0x19c46f5afc27) (nl 43978233 0x19c46f5afc27 0x1b826f5afc0f)) (N 43978236 (nl 43978235 0x1ac26f5afc27 0x19c26f5afc47) (nl 43978238 0x1ac26f5afc27 0x78a26f5af6e3))) (N 43978991 (N 43978810 (nl 43978754 0x198f09fafc27 0x19c629febc27) (nl 43978812 0x1b8319fafc27 0x19c269febc66)) (N 43979020 (nl 43979018 0x198f09fafc27 0x198f09fafc27) (nl 43979074 0x198f09fafc27 0x1b826bdafc27))))) (N 43979831 (N 43979593 (N 43979542 (N 43979538 (L 0x19c269febc66) (nl 43979541 0x1b0f06fafc0f 0x1a8f05fafc27)) (N 43979564 (nl 43979543 0x198f05fafc47 0x78a625feb6e3) (nl 43979592 0x1b8616fafc0f 0x1b8616fafc0f))) (N 43979624 (N 43979595 (nl 43979594 0x1b8616fafc0f 0x1ac625febc27) (nl 43979622 0x19c625febc47 0x1b8515fafc27)) (N 43979652 (nl 43979651 0x19c465febc66 0x1b8315fafc47) (nl 43979825 0x1ac265febc66 0x1b1686febc0f)))) (N 43979886 (N 43979858 (N 43979832 (L 0x1a8f05fafc27) (nl 43979857 0x198f05fafc47 0x1b0f06fafc0f)) (N 43979860 (nl 43979859 0x1a8f05fafc27 0x198f05fafc47) (nl 43979862 0x1a8f05fafc27 0x78a625feb6e3))) (N 44003931 (N 43979915 (nl 43979890 0x1b8467dafc27 0x19c465febc66) (nl 43979918 0x1b8267dafc47 0x1ac265febc66)) (N 44003984 (nl 44003982 0x191f07d3fc6c 0x1b8627d3fc27) (nl 44004040 0x193707d3fc6c 0x1b8267d3fc6c)))))) (N 44686846 (N 44685487 (N 44028638 (N 44028371 (N 44004250 (L 0x1b8627d3fc27) (nl 44028319 0x191f07d3fc6c 0x1a1f07cbfc6c)) (N 44028400 (nl 44028372 0x1b8627cbfc47 0x1a3707cbfc6c) (nl 44028635 0x1b8467cbfc6c 0x1b8627cbfc47))) (N 44685249 (N 44685162 (nl 44685139 0x1a1f07cbfc6c 0x19a62f5afc0f) (nl 44685165 0x1b261f4efc0f 0x19a61f5afc0f)) (N 44685429 (nl 44685423 0x1b826f5afc0f 0xab245f4efc2e) (nl 44685432 0x198e4f5afc0f 0x78364f5adde5)))) (N 44686299 (N 44686006 (N 44685515 (L 0x19c46f5afc27) (nl 44685980 0x1ac26f5afc27 0x198f09fafc27)) (N 44686270 (nl 44686090 0x19c619febc27 0x1b8319fafc27) (nl 44686272 0x198f09fafc27 0x198f09fafc27))) (N 44686820 (N 44686357 (nl 44686355 0x198f09fafc27 0x1b826bdafc27) (nl 44686819 0x19c269febc66 0x1b0f06fafc0f)) (N 44686844 (nl 44686821 0x1a8f05fafc27 0x198f05fafc47) (nl 44686845 0x1b8616fafc0f 0x1b8616fafc0f))))) (N 44711208 (N 44687110 (N 44686902 (N 44686847 (L 0x1ac615febc27) (nl 44686873 0x19c615febc47 0x1b8616fafc0f)) (N 44687105 (nl 44686931 0x1b8515fafc27 0x1b8315fafc47) (nl 44687109 0xab2615febc1e 0x1b0f06fafc0f))) (N 44687139 (N 44687112 (nl 44687111 0x1a8f05fafc27 0x198f05fafc47) (nl 44687114 0x1a8f05fafc27 0x789645feb5e5)) (N 44687169 (nl 44687167 0x1a8f05fafc27 0x1b8467dafc27) (nl 44687197 0x19c465febc66 0x1ac265febc66)))) (N 44711502 (N 44711236 (N 44711210 (L 0x1b8627d3fc27) (nl 44711234 0x192f07d3fc6c 0x1b8617d3fc27)) (N 44711320 (nl 44711262 0x193707d3fc6c 0x1b8627d3fc27) (nl 44711498 0x1b8267d3fc6c 0x1b0f07d3fc27))) (N 44735597 (N 44711529 (nl 44711527 0x191f07d3fc6c 0x1b8627d3fc27) (nl 44711585 0x192f07d3fc6c 0x1b8267d3fc6c)) (N 44735623 (nl 44735598 0x1b8627cbfc47 0x1a2f07cbfc6c) (nl 44735624 0x1b8617cbfc47 0x1a3707cbfc6c))))))))) (N 65198260 (N 64489382 (N 64464852 (N 63759220 (N 63757020 (N 45442904 (N 44735890 (N 44735680 (L 0x1b8627cbfc47) (nl 44735887 0x1b8467cbfc6c 0x1b0f07cbfc47)) (N 44735945 (nl 44735917 0x1a1f07cbfc6c 0x1a2f07cbfc6c) (nl 45442878 0x1b8467cbfc6c 0x1b8627cbe3ec))) (N 63756545 (N 45442932 (L 0x1b8617cbe3ec) (nl 45443197 0x1b8627cbe3ec 0x1b8627cbe3ec)) (N 63756701 (nl 63756690 0x1b143f8f7c2e 0x1b143f8f7c2e) (nl 63756991 0x191e2f9b7c1e 0x19943f9b7c2e)))) (N 63757540 (N 63757385 (N 63757306 (L 0x19923f9b7c4e) (nl 63757357 0x1b0c6f4f7c2e 0x1b145f4f7c2e)) (N 63757513 (nl 63757502 0x1b243f4f7c2e 0x1b145f4f7c2e) (nl 63757538 0x191e4f5b7c1e 0x1b0c3f4f7c2e))) (N 63757774 (N 63757745 (nl 63757596 0x192e2f5b7c1e 0x1b0a6f5b7c1e) (nl 63757746 0x191e1f5b7c1e 0x78361f5b5f78)) (N 63757803 (nl 63757802 0x19945f5b7c2e 0x1a925f5b7c2e) (nl 63758586 0x19925f5b7c4e 0x199619ff3c2e))))) (N 63808201 (N 63782132 (N 63781745 (N 63759426 (L 0x1b0e25ff3c1e) (nl 63759427 0x1a9615ff3c2e 0x199615ff3c4e)) (N 63781898 (nl 63781890 0x1b245f4efc2e 0x1b245f4efc2e) (nl 63781900 0x1b0c5f4efc2e 0x192e4f5afc1e))) (N 63783580 (N 63782190 (nl 63782161 0x192e1f5afc1e 0x19a45f5afc2e) (nl 63782973 0x19a25f5afc4e 0x19a619febc2e)) (N 63783813 (nl 63783812 0x1b0e45febc1e 0x1b0e15febc1e) (nl 63783814 0x1aa615febc2e 0x19a615febc4e)))) (N 64464669 (N 64464591 (N 63832590 (L 0x1b8616f3fc2e) (nl 64464584 0x1b8616ebfc4e 0x1b146f4f7c2e)) (N 64464665 (nl 64464609 0x191e4f5b7c1e 0x1b146f4f7c2e) (nl 64464667 0x1b243f4f7c2e 0x1b143f4f7c2e))) (N 64464816 (N 64464754 (nl 64464725 0x19362f5b7c1e 0x1b126f5b7c1e) (nl 64464765 0x1b146f4f7c2e 0x191e4f5b7c1e)) (N 64464823 (nl 64464818 0x1b143f4f7c2e 0x19362f5b7c1e) (nl 64464824 0x191e2f5b7c1e 0x78362f5b5ef8)))))) (N 64489029 (N 64466349 (N 64464996 (N 64464881 (N 64464874 (L 0x19946f5b7c2e) (nl 64464880 0x1b126f5b7c1e 0x1a926f5b7c2e)) (N 64464940 (nl 64464939 0x19926f5b7c4e 0x191e2f5b7c1e) (nl 64464968 0x78362f5b5ef8 0x19946f5b7c2e))) (N 64465143 (N 64464997 (L 0x1a926f5b7c2e) (nl 64465113 0x19926f5b7c4e 0x19943f5b7c2e)) (N 64465780 (nl 64465664 0x78a23f5b76f8 0x199629ff3c2e) (nl 64465983 0x199629ff3c2e 0x19c239ff3c66)))) (N 64488972 (N 64466505 (N 64466498 (L 0x1b1625ff3c1e) (nl 64466504 0x1b1625ff3c1e 0x1a9625ff3c2e)) (N 64466621 (nl 64466620 0x199625ff3c4e 0x1a9625ff3c2e) (nl 64466795 0x199625ff3c4e 0x19c435ff3c66))) (N 64488981 (N 64488978 (nl 64488976 0x1b246f4efc2e 0x1b0c6f4efc2e) (nl 64488980 0x192e4f5afc1e 0x191e4f5afc1e)) (N 64489025 (nl 64488997 0x78364f5adef8 0x1b246f4efc2e) (nl 64489027 0x1b245f4efc2e 0x1b145f4efc2e))))) (N 64489204 (N 64489116 (N 64489087 (N 64489055 (L 0x19364f5afc1e) (nl 64489058 0x1b243f4efc2e 0x19362f3afc1e)) (N 64489114 (nl 64489113 0x19354f5afc2e 0x1b226f5afc1e) (nl 64489115 0x1b126f3afc1e 0x1a334f5afc2e))) (N 64489176 (N 64489150 (nl 64489142 0x19334f5afc4e 0x1b246f4efc2e) (nl 64489152 0x1b0c6f4efc2e 0x192e4f5afc1e)) (N 64489183 (nl 64489178 0x1b145f4efc2e 0x19364f5afc1e) (nl 64489184 0x191e4f5afc1e 0x78364f5adef8)))) (N 64489267 (N 64489239 (N 64489210 (L 0x1b243f4efc2e) (nl 64489213 0x192e2f5afc1e 0x78362f5adef8)) (N 64489262 (nl 64489241 0x19a46f5afc2e 0x19946f3afc2e) (nl 64489266 0x1b226f5afc1e 0x1b0a6f5afc1e))) (N 64489299 (N 64489269 (nl 64489268 0x1aa26f5afc2e 0x19a26f5afc4e) (nl 64489271 0x1a926f3afc2e 0x78a26f5af6f8)) (N 64489326 (nl 64489300 0x191e4f5afc1e 0x78364f5adef8) (nl 64489355 0x192e2f5afc1e 0x19a46f5afc2e))))))) (N 64515051 (N 64490740 (N 64490107 (N 64489821 (N 64489416 (N 64489383 (L 0x1b0a6f5afc1e) (nl 64489384 0x1aa26f5afc2e 0x19a26f5afc4e)) (N 64489472 (nl 64489444 0x78361f5adef8 0x19945f5afc2e) (nl 64489474 0x1a925f5afc2e 0x78a25f5af6f8))) (N 64489957 (N 64489899 (L 0x199649febc2e) (nl 64489955 0x19370afafc2e 0x1b1349febc2e)) (N 64490051 (nl 64490024 0x193329febc6c 0x199649febc2e) (nl 64490053 0x19a629febc2e 0x199629fe7c2e)))) (N 64490658 (N 64490167 (N 64490111 (L 0x1b826afafc2e) (nl 64490140 0x19c269febc66 0x199649febc2e)) (N 64490256 (nl 64490223 0x19a629febc2e 0x1b826afafc2e) (nl 64490314 0x199619febc2e 0x19c259febc66))) (N 64490709 (N 64490662 (nl 64490661 0x1b0e45febc1e 0x1a9645febc2e) (nl 64490663 0x199645febc4e 0x78a625feb6f8)) (N 64490738 (nl 64490737 0x1b1645febc1e 0x1b2625febc1e) (nl 64490739 0x1b1625fe7c1e 0x1a3706fafc2e))))) (N 64490919 (N 64490864 (N 64490796 (N 64490767 (L 0x193706fafc4e) (nl 64490769 0x1b1545febc2e 0x193525febc6c)) (N 64490832 (nl 64490797 0x1b1345febc4e 0x1a3325febc6c) (nl 64490858 0x1b0e45febc1e 0x1b1645febc1e))) (N 64490891 (N 64490886 (nl 64490865 0x1a9645febc2e 0x199645febc4e) (nl 64490890 0x1b2625febc1e 0x1b0e25febc1e)) (N 64490893 (nl 64490892 0x1aa625febc2e 0x19a625febc4e) (nl 64490895 0x1a9625fe7c2e 0x78a625feb6f8)))) (N 64491007 (N 64490951 (N 64490923 (L 0x1b8466fafc2e) (nl 64490948 0x19c465febc66 0x1b8266fafc4e)) (N 64490981 (nl 64490980 0x1ac265febc66 0x1a9645febc2e) (nl 64491006 0x199645febc4e 0x1b0e25febc1e))) (N 64491096 (N 64491035 (nl 64491008 0x1aa625febc2e 0x19a625febc4e) (nl 64491064 0x1b8466fafc2e 0x1b8266fafc4e)) (N 64491126 (nl 64491098 0x1a9615febc2e 0x78a615feb6f8) (nl 64491154 0x19c455febc66 0x1ac255febc66)))))) (N 65197303 (N 64539874 (N 64515486 (N 64515185 (N 64515127 (L 0x191e47d3fc78) (nl 64515129 0x1b1706f3fc2e 0x193707d3fc6c)) (N 64515283 (nl 64515279 0x1b4236f3fc78 0x1b8626f3fc2e) (nl 64515395 0x191e86f3fc78 0x1b8626f3fc2e))) (N 64539545 (N 64539516 (nl 64539439 0x191f07d3fc6c 0x1a1e47cbfc78) (nl 64539517 0x1b1706ebfc4e 0x1a3707cbfc6c)) (N 64539671 (nl 64539668 0x1b4436ebfc78 0x1b8626ebfc4e) (nl 64539784 0x1a1e86ebfc78 0x1b8626ebfc4e)))) (N 65196465 (N 65196310 (N 65196259 (L 0x1a1f07cbfc6c) (nl 65196307 0x192e4f5afc1e 0x1b245f4efc2e)) (N 65196456 (nl 65196394 0x19364f5afc1e 0x1b226f5afc1e) (nl 65196462 0x1b245f4efc2e 0x192e4f5afc1e))) (N 65196723 (N 65196548 (nl 65196520 0x78364f5addf8 0x19a46f5afc2e) (nl 65196578 0x1aa26f5afc2e 0x192e4f5afc1e)) (N 65197151 (nl 65197100 0x19a45f5afc2e 0x19a629febc2e) (nl 65197235 0x19370afafc2e 0x1b2329febc2e))))) (N 65198018 (N 65197593 (N 65197388 (N 65197305 (L 0x19a619febc2e) (nl 65197332 0x199649febc2e 0x19a629febc2e)) (N 65197419 (nl 65197390 0x1b826afafc2e 0x19c269febc66) (nl 65197535 0x198e49febc2e 0x19a619febc2e))) (N 65197989 (N 65197940 (nl 65197939 0x19c259febc66 0x1b0e45febc1e) (nl 65197941 0x1aa625febc2e 0x19a625febc4e)) (N 65197991 (nl 65197990 0x1b2615febc1e 0x1b1645febc1e) (nl 65197992 0x1a3706fafc2e 0x193706fafc4e)))) (N 65198145 (N 65198138 (N 65198047 (L 0x1b2625febc1e) (nl 65198076 0x1b2525febc2e 0x1b2325febc4e)) (N 65198143 (nl 65198142 0x1b2615febc1e 0x1b0e45febc1e) (nl 65198144 0x1aa615febc2e 0x19a615febc4e))) (N 65198202 (N 65198172 (nl 65198147 0x1a9645febc2e 0x78a615feb5f8) (nl 65198200 0x1aa625febc2e 0x1b8466fafc2e)) (N 65198258 (nl 65198230 0x19c465febc66 0x1ac265febc66) (nl 65198259 0x1b0e45febc1e 0x1a8e45febc2e)))))))) (N 85708655 (N 85001197 (N 65953998 (N 65222647 (N 65222407 (N 65222328 (N 65198375 (L 0x198e45febc4e) (nl 65198405 0x1aa615febc2e 0x19c455febc66)) (N 65222379 (nl 65222330 0x1b8626f3fc2e 0x192e27d3fc78) (nl 65222381 0x1b1706f3fc2e 0x193707d3fc6c))) (N 65222535 (N 65222465 (L 0x1b0f06f3fc2e) (nl 65222531 0x1b4236f3fc78 0x1b8616f3fc2e)) (N 65222562 (nl 65222560 0x191e86f3fc78 0x1b8626f3fc2e) (nl 65222618 0x192e27d3fc78 0x1b8267d3fc6c)))) (N 65246796 (N 65246717 (N 65222763 (L 0x1b0f06f3fc2e) (nl 65222765 0x1b8616f3fc2e 0x192f07d3fc6c)) (N 65246768 (nl 65246718 0x1b8626ebfc4e 0x1a2e27cbfc78) (nl 65246769 0x1b1706ebfc4e 0x1a3707cbfc6c))) (N 65246950 (N 65246920 (nl 65246825 0x1b0f06ebfc4e 0x1b4436ebfc78) (nl 65246923 0x1b8616ebfc4e 0x1a1e86ebfc78)) (N 65247036 (nl 65246978 0x1a2e27cbfc78 0x1b8467cbfc6c) (nl 65247153 0x1b0f06ebfc4e 0x1a2f07cbfc6c))))) (N 85000303 (N 85000145 (N 65954230 (N 65954049 (L 0x1b8627cbe3f8) (nl 65954077 0x1b1707cbe3f8 0x1b0f07cbe3f8)) (N 85000122 (nl 65954433 0x1b8627cbe3f8 0x1b8617cbe3f8) (nl 85000124 0x1b146f4efc2d 0x19364f5afc1d))) (N 85000261 (N 85000149 (nl 85000147 0x1b246f4efc2d 0x1b146f4efc2d) (nl 85000203 0x19364f5afc1d 0x1b243f4efc2d)) (N 85000296 (nl 85000290 0x1b226f5afc1d 0x1b246f4efc2d) (nl 85000298 0x1b146f4efc2d 0x19364f5afc1d)))) (N 85000472 (N 85000385 (N 85000304 (L 0x191e4f5afc1d) (nl 85000356 0x78364f5adef8 0x19362f5afc1d)) (N 85000413 (nl 85000412 0x19a46f5afc2d 0x1b126f5afc1d) (nl 85000414 0x1aa26f5afc2d 0x19a26f5afc4d))) (N 85000530 (N 85000501 (nl 85000478 0x19362f5afc1d 0x78362f5adef8) (nl 85000506 0x19a46f5afc2d 0x19946f5afc2d)) (N 85000536 (nl 85000534 0x19a26f5afc4d 0x1a926f5afc2d) (nl 85001144 0x78a26f5af6f8 0x199649febc2d)))))) (N 85707405 (N 85002094 (N 85001885 (N 85001318 (N 85001253 (L 0x19a629febc2d) (nl 85001313 0x1b826afafc2d 0x19a629febc2d)) (N 85001804 (nl 85001376 0x199629febc2d 0x19c269febc65) (nl 85001829 0x1b1645febc1d 0x1b1645febc1d))) (N 85002036 (N 85001984 (nl 85001978 0x1b2625febc1d 0x1b1645febc1d) (nl 85001985 0x1a9645febc2d 0x199645febc4d)) (N 85002038 (nl 85002037 0x1b1625febc1d 0x1aa625febc2d) (nl 85002065 0x19a625febc4d 0x1b8466fafc2d)))) (N 85002216 (N 85002154 (N 85002152 (L 0x1b8266fafc4d) (nl 85002153 0x1b1625febc1d 0x1aa625febc2d)) (N 85002160 (nl 85002158 0x19a625febc4d 0x1a9625febc2d) (nl 85002188 0x78a625feb6f8 0x19c465febc65))) (N 85050814 (N 85026541 (nl 85026425 0x1ac265febc65 0x1b8626f3fc2d) (nl 85026548 0x1b8626f3fc2d 0x191f07d3fc6c)) (N 85050936 (nl 85050930 0x1b8626ebfc4d 0x1b8626ebfc4d) (nl 85707402 0x1a1f07cbfc6c 0x1b246f4efc2d))))) (N 85707813 (N 85707585 (N 85707455 (N 85707427 (L 0x19364f5afc1d) (nl 85707430 0x1b246f4efc2d 0x19364f5afc1d)) (N 85707576 (nl 85707542 0x1b245f4efc2d 0x1b226f5afc1d) (nl 85707582 0x1b246f4efc2d 0x192e4f5afc1d))) (N 85707694 (N 85707666 (nl 85707608 0x78364f5addf8 0x19364f5afc1d) (nl 85707692 0x19a46f5afc2d 0x1b226f5afc1d)) (N 85707730 (nl 85707724 0x1aa26f5afc2d 0x19364f5afc1d) (nl 85707785 0x78364f5addf8 0x19a46f5afc2d)))) (N 85708478 (N 85708383 (N 85708246 (L 0x1aa26f5afc2d) (nl 85708271 0x19a629febc2d 0x19370afafc2d)) (N 85708425 (nl 85708423 0x1b2329febc2d 0x19a629febc2d) (nl 85708449 0x199649febc2d 0x19a619febc2d))) (N 85708565 (N 85708534 (nl 85708533 0x19a629febc2d 0x1b826afafc2d) (nl 85708536 0x1b826afafc2d 0x19c269febc65)) (N 85708597 (nl 85708570 0x199649febc2d 0x199649febc2d) (nl 85708653 0x19a629febc2d 0x1b826afafc2d))))))) (N 85757889 (N 85709404 (N 85709262 (N 85709111 (N 85709086 (N 85709084 (L 0x19c269febc65) (nl 85709085 0x1b2625febc1d 0x1b1645febc1d)) (N 85709109 (nl 85709087 0x1aa625febc2d 0x19a625febc4d) (nl 85709110 0x1b2625febc1d 0x1b1645febc1d))) (N 85709166 (N 85709112 (L 0x1a3706fafc2d) (nl 85709137 0x193706fafc4d 0x1b2615febc1d)) (N 85709224 (nl 85709195 0x1b2625febc1d 0x1b2525febc2d) (nl 85709258 0x1b2325febc4d 0x1b2625febc1d)))) (N 85709290 (N 85709265 (N 85709263 (L 0x1b0e45febc1d) (nl 85709264 0x1aa625febc2d 0x19a625febc4d)) (N 85709288 (nl 85709267 0x1a9645febc2d 0x78a625feb5f8) (nl 85709289 0x1b1645febc1d 0x1aa615febc2d))) (N 85709346 (N 85709318 (nl 85709316 0x19a615febc4d 0x1b2625febc1d) (nl 85709345 0x1aa625febc2d 0x1b8466fafc2d)) (N 85709374 (nl 85709348 0x1b8466fafc2d 0x19c465febc65) (nl 85709376 0x1b8266fafc4d 0x1ac265febc65))))) (N 85733651 (N 85709467 (N 85709410 (N 85709405 (L 0x1b1645febc1d) (nl 85709406 0x1a9645febc2d 0x199645febc4d)) (N 85709437 (nl 85709412 0x1a9645febc2d 0x789645feb5f8) (nl 85709465 0x1aa625febc2d 0x1b8466fafc2d))) (N 85733499 (N 85733474 (nl 85709495 0x19c465febc65 0x1ac265febc65) (nl 85733476 0x1b8626f3fc2d 0x193627d3fc78)) (N 85733555 (nl 85733501 0x1b1706f3fc2d 0x193707d3fc6c) (nl 85733613 0x1b1706f3fc2d 0x1b4236f3fc78)))) (N 85733793 (N 85733705 (N 85733655 (L 0x1b8626f3fc2d) (nl 85733677 0x191e86f3fc78 0x1b8616f3fc2d)) (N 85733708 (nl 85733706 0x1b8626f3fc2d 0x1b8626f3fc2d) (nl 85733764 0x193627d3fc78 0x1b8267d3fc6c))) (N 85733883 (N 85733825 (nl 85733800 0x1b1706f3fc2d 0x191f07d3fc6c) (nl 85733827 0x1b8626f3fc2d 0x192f07d3fc6c)) (N 85757864 (nl 85757863 0x1b8267d3fc6c 0x1b8626ebfc4d) (nl 85757888 0x1a3627cbfc78 0x1b1706ebfc4d)))))) (N 106220557 (N 86465225 (N 85758096 (N 85758040 (N 85757944 (L 0x1a3707cbfc6c) (nl 85757973 0x1b1706ebfc4d 0x1b4436ebfc78)) (N 85758066 (nl 85758043 0x1b8626ebfc4d 0x1a1e86ebfc78) (nl 85758094 0x1b8616ebfc4d 0x1b8626ebfc4d))) (N 85758215 (N 85758182 (nl 85758124 0x1a3627cbfc78 0x1b8467cbfc6c) (nl 85758188 0x1b1706ebfc4d 0x1a1f07cbfc6c)) (N 86465144 (nl 85758243 0x1a2f07cbfc6c 0x1b8467cbfc6c) (nl 86465169 0x1b8627cbe3f8 0x1b1707cbe3f8)))) (N 106220233 (N 106219572 (N 86465376 (L 0x1b1707cbe3f8) (nl 86465495 0x1b8627cbe3f8 0x1b8627cbe3f8)) (N 106219682 (nl 106219598 0x19a629febc2b 0x19a619febc2b) (nl 106219717 0x1b825afafc2b 0x198e49febc2b))) (N 106220436 (N 106220286 (nl 106220258 0x1b2625febc1b 0x1b2625febc1b) (nl 106220412 0x1b2615febc1b 0x1aa625febc2b)) (N 106220494 (nl 106220438 0x1b2615febc1b 0x1aa615febc2b) (nl 106220552 0x1b8456fafc2b 0xab2615febc1b))))) (N 106269036 (N 106244826 (N 106244675 (N 106244622 (L 0x1a8e45febc2b) (nl 106244647 0x1b8616f3fc2b 0x1b0f06f3fc2b)) (N 106244802 (nl 106244800 0x1b4616f3fc3a 0x1b4626f3fc3a) (nl 106244825 0x192e27d3fc78 0x1b8616f3fc2b))) (N 106244941 (N 106244854 (nl 106244828 0x1b8616f3fc2b 0x193617d3fc78) (nl 106244912 0x1b8616f3fc2b 0x1b8267d3fc6a)) (N 106244947 (nl 106244945 0xab4616f3fc3a 0x1b0f06f3fc2b) (nl 106269011 0x192f07d3fc6a 0x1b8616ebfc4b)))) (N 106269335 (N 106269214 (N 106269064 (L 0x1b0f06ebfc4b) (nl 106269190 0x1b4616ebfc5a 0x1a2e27cbfc78)) (N 106269272 (nl 106269216 0x1b8616ebfc4b 0x1a3617cbfc78) (nl 106269330 0x1b8467cbfc6a 0xab4616ebfc5a))) (N 106976470 (N 106976317 (nl 106976292 0x1a2f07cbfc6a 0x1b8627cbe3f8) (nl 106976345 0x1b0f07cbe3f8 0x1b1707cbe3f8)) (N 106976524 (nl 106976496 0x1b8627cbe3f8 0x1b8617cbe3f8) (nl 106976615 0x1b8627cbe3f8 0x1b0f07cbe3f8)))))))))

private def chkOne (t : WTree) (k0 k1 k2 k3 k4 k5 : ℕ) : Bool :=
  if !isValid6N0 k0 k1 k2 k3 k4 k5 then true
  else checkSched6T2 k0 k1 k2 k3 k4 k5 (t.get (idx6 k0 k1 k2 k3 k4 k5)) (fun _ _ => 0)

private lemma stateDeg_mono (a b : ℕ) (hab : a ≤ b) (hb : b < 29) : stateDeg a ≤ stateDeg b := by
  have h : ∀ x y : Fin 29, x.1 ≤ y.1 → stateDeg x.1 ≤ stateDeg y.1 := by decide
  exact h ⟨a, by omega⟩ ⟨b, hb⟩ hab

private lemma stateDeg_le2 (a : ℕ) (ha : a < 29) : stateDeg a ≤ 2 := by
  have h : ∀ x : Fin 29, stateDeg x.1 ≤ 2 := by decide
  exact h ⟨a, ha⟩

private def chkRange (t : WTree) (k0lo k0hi : ℕ) : Bool :=
  allRange k0lo k0hi fun k0 =>
  let d0 := stateDeg k0
  if Nat.blt 8 (6 * d0) || Nat.blt (d0 + 10) 8 then true else
  allRange k0 29 fun k1 =>
  let d1 := stateDeg k1
  if Nat.blt 8 (d0 + 5 * d1) || Nat.blt (d0 + d1 + 8) 8 then true else
  allRange k1 29 fun k2 =>
  let d2 := stateDeg k2
  if Nat.blt 8 (d0 + d1 + 4 * d2) || Nat.blt (d0 + d1 + d2 + 6) 8 then true else
  allRange k2 29 fun k3 =>
  let d3 := stateDeg k3
  if Nat.blt 8 (d0 + d1 + d2 + 3 * d3) || Nat.blt (d0 + d1 + d2 + d3 + 4) 8 then true else
  allRange k3 29 fun k4 =>
  let d4 := stateDeg k4
  if Nat.blt 8 (d0 + d1 + d2 + d3 + 2 * d4) || Nat.blt (d0 + d1 + d2 + d3 + d4 + 2) 8 then true else
  allRange k4 29 fun k5 =>
    chkOne t k0 k1 k2 k3 k4 k5

set_option maxHeartbeats 8000000 in
private lemma chk_c0 : chkRange wTree0 0 1 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
private lemma chk_c1 : chkRange wTree1 1 8 = true := by decide +kernel

private lemma chk_range_imp (t : WTree) (lo hi : ℕ) (h : chkRange t lo hi = true)
    (k0 k1 k2 k3 k4 k5 : ℕ) (hlo : lo ≤ k0) (hhi : k0 < hi)
    (h01 : k0 ≤ k1) (h12 : k1 ≤ k2) (h23 : k2 ≤ k3) (h34 : k3 ≤ k4) (h45 : k4 ≤ k5) (h5 : k5 < 29)
    (hval : isValid6N0 k0 k1 k2 k3 k4 k5 = true) :
    checkSched6T2 k0 k1 k2 k3 k4 k5 (t.get (idx6 k0 k1 k2 k3 k4 k5)) (fun _ _ => 0) = true := by
  have hsum : stateDeg k0 + stateDeg k1 + stateDeg k2 + stateDeg k3 + stateDeg k4 + stateDeg k5 = 8 := by
    unfold isValid6N0 at hval
    by_cases he : Nat.beq (stateDeg k0 + stateDeg k1 + stateDeg k2 + stateDeg k3 + stateDeg k4 + stateDeg k5) 8 = true
    · exact (nat_beq_eq_true _ _).mp he
    · simp [he] at hval
  have hm01 := stateDeg_mono k0 k1 h01 (by omega)
  have hm12 := stateDeg_mono k1 k2 h12 (by omega)
  have hm23 := stateDeg_mono k2 k3 h23 (by omega)
  have hm34 := stateDeg_mono k3 k4 h34 (by omega)
  have hm45 := stateDeg_mono k4 k5 h45 h5
  have hl0 := stateDeg_le2 k0 (by omega); have hl1 := stateDeg_le2 k1 (by omega)
  have hl2 := stateDeg_le2 k2 (by omega); have hl3 := stateDeg_le2 k3 (by omega)
  have hl4 := stateDeg_le2 k4 (by omega); have hl5 := stateDeg_le2 k5 h5
  have h0 := allRange_spec lo hi _ h k0 hlo hhi
  have hf0 : (Nat.blt 8 (6 * stateDeg k0) || Nat.blt (stateDeg k0 + 10) 8) = false := by
    rw [Bool.or_eq_false_iff]; constructor <;> (rw [Bool.eq_false_iff, ne_eq, nat_blt_eq_true]; omega)
  try dsimp only at h0
  rw [hf0] at h0; simp only [Bool.false_eq_true, ↓reduceIte] at h0
  have h1 := allRange_spec k0 29 _ h0 k1 h01 (by omega)
  have hf1 : (Nat.blt 8 (stateDeg k0 + 5 * stateDeg k1) || Nat.blt (stateDeg k0 + stateDeg k1 + 8) 8) = false := by
    rw [Bool.or_eq_false_iff]; constructor <;> (rw [Bool.eq_false_iff, ne_eq, nat_blt_eq_true]; omega)
  try dsimp only at h1
  rw [hf1] at h1; simp only [Bool.false_eq_true, ↓reduceIte] at h1
  have h2 := allRange_spec k1 29 _ h1 k2 h12 (by omega)
  have hf2 : (Nat.blt 8 (stateDeg k0 + stateDeg k1 + 4 * stateDeg k2) || Nat.blt (stateDeg k0 + stateDeg k1 + stateDeg k2 + 6) 8) = false := by
    rw [Bool.or_eq_false_iff]; constructor <;> (rw [Bool.eq_false_iff, ne_eq, nat_blt_eq_true]; omega)
  try dsimp only at h2
  rw [hf2] at h2; simp only [Bool.false_eq_true, ↓reduceIte] at h2
  have h3 := allRange_spec k2 29 _ h2 k3 h23 (by omega)
  have hf3 : (Nat.blt 8 (stateDeg k0 + stateDeg k1 + stateDeg k2 + 3 * stateDeg k3) || Nat.blt (stateDeg k0 + stateDeg k1 + stateDeg k2 + stateDeg k3 + 4) 8) = false := by
    rw [Bool.or_eq_false_iff]; constructor <;> (rw [Bool.eq_false_iff, ne_eq, nat_blt_eq_true]; omega)
  try dsimp only at h3
  rw [hf3] at h3; simp only [Bool.false_eq_true, ↓reduceIte] at h3
  have h4 := allRange_spec k3 29 _ h3 k4 h34 (by omega)
  have hf4 : (Nat.blt 8 (stateDeg k0 + stateDeg k1 + stateDeg k2 + stateDeg k3 + 2 * stateDeg k4) || Nat.blt (stateDeg k0 + stateDeg k1 + stateDeg k2 + stateDeg k3 + stateDeg k4 + 2) 8) = false := by
    rw [Bool.or_eq_false_iff]; constructor <;> (rw [Bool.eq_false_iff, ne_eq, nat_blt_eq_true]; omega)
  try dsimp only at h4
  rw [hf4] at h4; simp only [Bool.false_eq_true, ↓reduceIte] at h4
  have h5' := allRange_spec k4 29 _ h4 k5 h45 h5
  unfold chkOne at h5'
  rw [hval] at h5'; simpa using h5'

private lemma chk_all (k0 k1 k2 k3 k4 k5 : ℕ)
    (h01 : k0 ≤ k1) (h12 : k1 ≤ k2) (h23 : k2 ≤ k3) (h34 : k3 ≤ k4) (h45 : k4 ≤ k5) (h5 : k5 < 29)
    (hval : isValid6N0 k0 k1 k2 k3 k4 k5 = true) :
    ∃ w : ℕ, checkSched6T2 k0 k1 k2 k3 k4 k5 w (fun _ _ => 0) = true := by
  have hsum : stateDeg k0 + stateDeg k1 + stateDeg k2 + stateDeg k3 + stateDeg k4 + stateDeg k5 = 8 := by
    unfold isValid6N0 at hval
    by_cases he : Nat.beq (stateDeg k0 + stateDeg k1 + stateDeg k2 + stateDeg k3 + stateDeg k4 + stateDeg k5) 8 = true
    · exact (nat_beq_eq_true _ _).mp he
    · simp [he] at hval
  have hk0_lt8 : k0 < 8 := by
    by_contra hge
    have hd0 : stateDeg k0 = 2 := by
      have h : ∀ x : Fin 29, 8 ≤ x.1 → stateDeg x.1 = 2 := by decide
      exact h ⟨k0, by omega⟩ (by dsimp; omega)
    have hm01 := stateDeg_mono k0 k1 h01 (by omega)
    have hm12 := stateDeg_mono k1 k2 h12 (by omega)
    have hm23 := stateDeg_mono k2 k3 h23 (by omega)
    have hm34 := stateDeg_mono k3 k4 h34 (by omega)
    have hm45 := stateDeg_mono k4 k5 h45 h5
    omega
  by_cases h0 : k0 = 0
  · exact ⟨_, chk_range_imp wTree0 0 1 chk_c0 k0 k1 k2 k3 k4 k5 (by omega) (by omega) h01 h12 h23 h34 h45 h5 hval⟩
  · exact ⟨_, chk_range_imp wTree1 1 8 chk_c1 k0 k1 k2 k3 k4 k5 (by omega) hk0_lt8 h01 h12 h23 h34 h45 h5 hval⟩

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
theorem h1_solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro L L3 d3 P hsize hlin hcov hb3 hMcore h12 hmax4 hd4 hP6 hn3_zero hcol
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
  have hQd4 : ∀ q ∈ Q, d3 q = 4 := fun q hq => by
    have hge := (mem_filter.mp hq).2; have hle := hd4 q
    have hne3 : d3 q ≠ 3 := fun h3 => by
      have hpos : 0 < (univ.filter fun u : Fin 13 => d3 u = 3).card :=
        card_pos.mpr ⟨q, mem_filter.mpr ⟨mem_univ _, h3⟩⟩
      change (univ.filter fun u : Fin 13 => d3 u = 3).card = 0 at hn3_zero
      omega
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
  have hsumP_eq8 : ∑ v ∈ P, d3 v = 8 := by
    have hsplit : ∑ v ∈ P, d3 v + ∑ v ∈ Q, d3 v = 36 := by
      rw [← sum_union hPQ_disj, hPQ_union]; exact hsum_d3
    have hsumQ : ∑ v ∈ Q, d3 v = 28 := by
      rw [sum_congr rfl hQd4, sum_const, smul_eq_mul, hQ7]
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
      stateDeg (ks 3) + stateDeg (ks 4) + stateDeg (ks 5) = 8 := by
    have h1 : ∑ i : Fin 6, d3 (slotV i) = ∑ v ∈ P, d3 v := by
      refine sum_bij (fun i _ => slotV i) ?_ ?_ ?_ ?_
      · intro i _; exact (eP (π i)).2
      · intro i _ j _ h; exact hslot_inj h
      · intro v hv; obtain ⟨i, hi⟩ := (hslot_mem v).mp (mem_filter.mp hv).2; exact ⟨i, mem_univ _, hi⟩
      · intro i _; rfl
    rw [hsumP_eq8] at h1
    have h2 : ∑ i : Fin 6, stateDeg (ks i) = 8 := by rw [← h1]; exact sum_congr rfl fun i _ => (hd_eq i).symm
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
  have hS_inter_56 : (S (σ 5) ∩ S (σ 6) ∩ P).card ≤ 1 := by
    have h6c : (S (σ 6)).card = 3 := by rw [hScard]; simp [(hσ_lt5 6).not.mpr (by decide)]
    have h5c : (S (σ 5)).card = 3 := by rw [hScard]; simp [(hσ_lt5 5).not.mpr (by decide)]
    obtain ⟨A6, hA6c, hA6eq⟩ := single_triple_of_card3 L3 h3_L3 c3 S hc3 hS (σ 6) h6c
    have hne : c3 A6 ≠ σ 5 := by rw [hA6c]; exact fun h => absurd (hσ_inj h) (by decide)
    have h1 := S_inter_single_le L L3 hL3_sub hlin c3 S hS (σ 5) A6 hne
    have hcc : (L3.attach.filter fun A => c3 A = σ 5).card = 1 := by
      have := col_class_card L3 h3_L3 c3 S hc3 hS (σ 5); omega
    exact (card_le_card inter_subset_left).trans (hA6eq ▸ h1.trans (by omega))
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
    have := hqp_col3 5 (by decide); have := hqp_col3 6 (by decide)
    omega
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
  have hval : isValid6N0 (ks 0) (ks 1) (ks 2) (ks 3) (ks 4) (ks 5) = true := by
    unfold isValid6N0; dsimp only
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
    simp only [Bool.and_eq_true, nat_ble_eq_true]
    have hqpb := q_pairs_bound L hlin Q; rw [hQ7] at hqpb
    change 2 * ∑ t ∈ L3, (t ∩ Q).card * ((t ∩ Q).card - 1) / 2 ≤ 7 * (7 - 1) at hqpb
    have hqtb := q_triples_bound L hlin hb3 Q; rw [hQ7] at hqtb
    have hqt_lb : qTri6 (S (σ 0) ∩ P).card + qTri6 (S (σ 1) ∩ P).card + qTri6 (S (σ 2) ∩ P).card +
        qTri6 (S (σ 3) ∩ P).card + qTri6 (S (σ 4) ∩ P).card + qTri3 (S (σ 5) ∩ P).card +
        qTri3 (S (σ 6) ∩ P).card ≤ (L.filter fun b => 3 ≤ b.card ∧ b ⊆ Q).card := by
      rw [← hqt_total, Fin.sum_univ_seven]
      have := hqt_col6 0 (by decide); have := hqt_col6 1 (by decide); have := hqt_col6 2 (by decide)
      have := hqt_col6 3 (by decide); have := hqt_col6 4 (by decide)
      have := hqt_col3 5 (by decide); have := hqt_col3 6 (by decide)
      omega
    exact ⟨by omega, by omega⟩
  obtain ⟨w, hw⟩ := chk_all (ks 0) (ks 1) (ks 2) (ks 3) (ks 4) (ks 5)
    (hπ_mono 0 1 (by decide)) (hπ_mono 1 2 (by decide)) (hπ_mono 2 3 (by decide))
    (hπ_mono 3 4 (by decide)) (hπ_mono 4 5 (by decide)) (hks_lt 5) hval
  exact close_of_checkSched6T2 L hsize hlin hcov hb3 hMcore c3 S hc3 hS hScard σ hσ_inj hσ_lt5
    slotV ks hslot_mem hslot_inj hd_eq hu_bit (fun _ _ => 0) (fun _ _ _ => Nat.zero_le _) w hw (Or.inl hn3_zero)

end E19H1R1H2H1

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1.H1 := by
  exact E19H1R1H2H1.h1_solution
