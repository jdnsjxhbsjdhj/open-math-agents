import OMAReductions.R_oeis_a231725_R1_H2_R1

-- Lucas certificate checker adapted from vavo's proof of
-- oeis-a224030.R1.H2.R1.H2.R1.H1 in the same repository.
-- Here the exponent bound is 72 bits and small leaves use Nat.minFac.
private def mpow (n a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k+1, e =>
    let x := mpow n a k (e/2)
    (if e%2 = 0 then x*x else x*x*a) % n

private lemma mpow_eq (n a k e : ℕ) (h : e < 2^k) :
    (mpow n a k e : ZMod n) = (a : ZMod n)^e := by
  induction k generalizing e with
  | zero =>
    rw [pow_zero] at h
    rw [show e = 0 by omega, mpow, pow_zero, Nat.cast_one]
  | succ k ih =>
    rw [pow_succ] at h
    simp only [mpow, ZMod.natCast_mod]
    split <;> simp only [Nat.cast_mul, ih _ (by omega : e/2 < 2^k), ← pow_add]
    · congr 1; omega
    · rw [← pow_succ]; congr 1; omega

private def small (n : ℕ) : Bool := decide (2 ≤ n ∧ n.minFac = n)

private lemma small_ok (n : ℕ) (h : small n = true) : n.Prime :=
  Nat.prime_def_minFac.mpr (of_decide_eq_true h)

private inductive Cert where
  | s
  | c (a : ℕ) (fs : List (ℕ × ℕ × Cert))

open Cert

private def checkP : ℕ → ℕ → Cert → Bool
  | 0, _, _ => false
  | _+1, n, s => small n
  | k+1, n, c a fs =>
    decide (1 < n ∧ n < 2^72) &&
    decide ((fs.map fun f => f.1 ^ f.2.1).prod = n-1) &&
    decide (mpow n a 72 (n-1) = 1) &&
    fs.all fun f => checkP k f.1 f.2.2 &&
      decide (mpow n a 72 ((n-1)/f.1) % n ≠ 1)

private theorem check_ok (k n : ℕ) (t : Cert) (h : checkP k n t = true) : n.Prime := by
  induction k generalizing n t with
  | zero => simp [checkP] at h
  | succ k ih =>
    cases t with
    | s => exact small_ok n h
    | c a fs =>
      simp only [checkP, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
      obtain ⟨⟨⟨⟨hn, bound⟩, prod⟩, full⟩, sub⟩ := h
      apply lucas_primality n (a : ZMod n)
      · rw [← mpow_eq n a 72 _ (by omega), full, Nat.cast_one]
      · intro q hq hd
        rw [← prod] at hd
        obtain ⟨f, hf, hdiv⟩ := hq.prime.exists_mem_multiset_map_dvd
          (s := (fs : Multiset (ℕ × ℕ × Cert))) (f := fun z => z.1 ^ z.2.1) hd
        have hf' := sub f hf
        have eq := (Nat.prime_dvd_prime_iff_eq hq (ih _ _ hf'.1)).mp (hq.dvd_of_dvd_pow hdiv)
        subst q
        rw [← mpow_eq n a 72 _ (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))]
        intro he
        have : NeZero n := ⟨by omega⟩
        apply hf'.2
        simpa [ZMod.val_natCast, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hn] using congrArg ZMod.val he


private abbrev Good (n : ℕ) (e : ℕ × Cert) : Prop :=
  0 < e.1 ∧ e.1 < n ∧ checkP 16 (n+e.1+2^e.1) e.2 = true

private def Covered (j : ℕ) : Prop :=
  ∃ row : List (ℕ × Cert), ∀ i : Fin 23,
    Good (74+23*j+i.val) (row[i.val]?.getD (0,s))

set_option maxRecDepth 6000 in
set_option maxHeartbeats 10000000 in
private theorem row0 : Covered 0 := ⟨[
  (57,(c 2 [(2,1,s),(3,1,s),(24019198012642667,1,(c 2 [(2,1,s),(331,1,s),(36282776454143,1,(c 5 [(2,1,s),(31,1,s),(53,1,s),(499,1,s),(1439,1,s),(15377,1,s)]))]))])),
  (10,s),
  (1,s),
  (2,s),
  (3,s),
  (6,s),
  (1,s),
  (4,s),
  (11,s),
  (2,s),
  (11,s),
  (8,s),
  (1,s),
  (4,s),
  (7,s),
  (4,s),
  (3,s),
  (2,s),
  (3,s),
  (4,s),
  (1,s),
  (2,s),
  (3,s)],by decide +kernel⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 10000000 in
private theorem row1 : Covered 1 := ⟨[
  (2,s),
  (1,s),
  (16,(c 2 [(2,1,s),(5,2,s),(13,1,s),(101,1,s)])),
  (1,s),
  (2,s),
  (3,s),
  (2,s),
  (1,s),
  (16,(c 3 [(2,3,s),(29,1,s),(283,1,s)])),
  (1,s),
  (2,s),
  (23,(c 3 [(2,1,s),(3,3,s),(59,1,s),(2633,1,s)])),
  (6,s),
  (1,s),
  (4,s),
  (5,s),
  (20,(c 2 [(2,2,s),(23,1,s),(11399,1,s)])),
  (5,s),
  (8,s),
  (3,s),
  (4,s),
  (71,(c 2 [(2,2,s),(13,1,s),(80281561121,1,(c 3 [(2,5,s),(5,1,s),(97,1,s),(733,1,s),(7057,1,s)])),(565601483,1,(c 2 [(2,1,s),(282800741,1,(c 2 [(2,2,s),(5,1,s),(457,1,s),(30941,1,(c 2 [(2,2,s),(5,1,s),(7,1,s),(13,1,s),(17,1,s)]))]))]))])),
  (4,s)],by decide +kernel⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 10000000 in
private theorem row2 : Covered 2 := ⟨[
  (3,s),
  (2,s),
  (7,s),
  (6,s),
  (1,s),
  (2,s),
  (3,s),
  (6,s),
  (1,s),
  (4,s),
  (5,s),
  (2,s),
  (9,s),
  (2,s),
  (1,s),
  (12,s),
  (1,s),
  (4,s),
  (3,s),
  (30,(c 3 [(2,3,s),(43,1,s),(743,1,s),(4201,1,s)])),
  (3,s),
  (6,s),
  (5,s)],by decide +kernel⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 10000000 in
private theorem row3 : Covered 3 := ⟨[
  (2,s),
  (5,s),
  (2,s),
  (1,s),
  (4,s),
  (1,s),
  (14,(c 2 [(2,1,s),(8273,1,s)])),
  (15,(c 2 [(2,2,s),(8233,1,s)])),
  (2,s),
  (3,s),
  (4,s),
  (1,s),
  (8,s),
  (3,s),
  (2,s),
  (7,s),
  (4,s),
  (1,s),
  (2,s),
  (3,s),
  (6,s),
  (1,s),
  (12,s)],by decide +kernel⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 10000000 in
private theorem row4 : Covered 4 := ⟨[
  (53,(c 2 [(2,1,s),(5,1,s),(19,1,s),(37987,1,(c 5 [(2,1,s),(3,1,s),(13,1,s),(487,1,s)])),(1247961457,1,(c 5 [(2,4,s),(3,2,s),(7,1,s),(37,1,s),(33461,1,(c 3 [(2,2,s),(5,1,s),(7,1,s),(239,1,s)]))]))])),
  (2,s),
  (3,s),
  (6,s),
  (1,s),
  (4,s),
  (7,s),
  (2,s),
  (5,s),
  (2,s),
  (1,s),
  (4,s),
  (1,s),
  (4,s),
  (3,s),
  (6,s),
  (3,s),
  (10,s),
  (11,s),
  (2,s),
  (3,s),
  (2,s),
  (1,s)],by decide +kernel⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 10000000 in
private theorem row5 : Covered 5 := ⟨[
  (10,s),
  (1,s),
  (2,s),
  (5,s),
  (2,s),
  (1,s),
  (10,s),
  (1,s),
  (8,s),
  (9,s),
  (6,s),
  (3,s),
  (6,s),
  (5,s),
  (4,s),
  (5,s),
  (2,s),
  (9,s),
  (4,s),
  (1,s),
  (4,s),
  (11,s),
  (6,s)],by decide +kernel⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 10000000 in
private theorem row6 : Covered 6 := ⟨[
  (3,s),
  (4,s),
  (5,s),
  (8,s),
  (3,s),
  (2,s),
  (3,s),
  (4,s),
  (1,s),
  (2,s),
  (3,s),
  (2,s),
  (1,s),
  (10,s),
  (1,s),
  (2,s),
  (3,s),
  (12,s),
  (1,s),
  (4,s),
  (5,s),
  (2,s),
  (5,s)],by decide +kernel⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 10000000 in
private theorem row7 : Covered 7 := ⟨[
  (2,s),
  (1,s),
  (4,s),
  (1,s),
  (8,s),
  (3,s),
  (6,s),
  (13,s),
  (4,s),
  (5,s),
  (2,s),
  (3,s),
  (6,s),
  (1,s),
  (4,s),
  (11,s),
  (2,s),
  (3,s),
  (14,(c 2 [(2,1,s),(3,2,s),(5,2,s),(37,1,s)])),
  (1,s),
  (10,s),
  (5,s),
  (2,s)],by decide +kernel⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 10000000 in
private theorem row8 : Covered 8 := ⟨[
  (3,s),
  (8,s),
  (1,s),
  (4,s),
  (7,s),
  (2,s),
  (33,(c 3 [(2,3,s),(1087,1,s),(987803,1,(c 2 [(2,1,s),(17,2,s),(1709,1,s)]))])),
  (2,s),
  (1,s),
  (6,s),
  (1,s),
  (10,s),
  (3,s),
  (2,s),
  (3,s),
  (4,s),
  (1,s),
  (2,s),
  (5,s),
  (2,s),
  (1,s),
  (6,s),
  (1,s)],by decide +kernel⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 10000000 in
private theorem row9 : Covered 9 := ⟨[
  (20,(c 2 [(2,2,s),(19,1,s),(37,1,s),(373,1,s)])),
  (3,s),
  (6,s),
  (7,s),
  (10,s),
  (7,s),
  (2,s),
  (9,s),
  (6,s),
  (1,s),
  (4,s),
  (11,s),
  (4,s),
  (5,s),
  (14,(c 2 [(2,2,s),(3,1,s),(13,1,s),(107,1,s)])),
  (3,s),
  (4,s),
  (7,s),
  (8,s),
  (3,s),
  (2,s),
  (3,s),
  (6,s)],by decide +kernel⟩

private theorem covered (j : ℕ) (hj : j < 10) : Covered j := by
  interval_cases j
  · exact row0
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
  · exact row6
  · exact row7
  · exact row8
  · exact row9

theorem OMA.solution : OMA.R_oeis_a231725_R1_H2_R1.H1 := by
  intro n _ hu hl
  obtain ⟨row,h⟩ := covered ((n-74)/23) (by omega)
  have e := h ⟨(n-74)%23,by omega⟩
  dsimp only at e
  rw [show 74+23*((n-74)/23)+(n-74)%23 = n by omega] at e
  obtain ⟨hp,hk,hc⟩ := e
  exact ⟨_,hp,hk,check_ok 16 _ _ hc⟩
