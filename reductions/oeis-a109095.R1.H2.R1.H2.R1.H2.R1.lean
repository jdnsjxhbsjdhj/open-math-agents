import OMAReductions.R_oeis_a109095_R1_H2_R1_H2_R1

/-!
# Surányi’s equation for gaps of length three

The residue masks exclude the range 7 ≤ a ≤ 13000 by direct kernel reduction.
The growth estimate then forces all three factors above the common threshold.
Multiplying the three pairwise bounds counts each vertex radical twice and
the only possible shared prime of two vertices is 2.

Compare Habsieger (arXiv:1903.08370) for computational bounds, Luca and
Nair–Shorey for conditional bounds, and the range through 32 of the related
Erdős 373 Surányi reduction R1. The accumulator extends our gap-two argument.
-/

namespace OMA.R_oeis_a109095_R1_H2_R1_H2_R1_H2_R1

/-- Weak abc for pairs at distance one, needed only for very large arguments. -/
def H1 : Prop := ∀ m : ℕ, 2 ^ 50000 ≤ m →
  m + 1 ≤ ((∏ p ∈ m.primeFactors, p) * (∏ p ∈ (m+1).primeFactors, p)) ^ 3

/-- The distance-two estimate permits double-counting 2 for even arguments. -/
def H2 : Prop := ∀ m : ℕ, 2 ^ 50000 ≤ m →
  m + 2 ≤ ((∏ p ∈ m.primeFactors, p) * (∏ p ∈ (m+2).primeFactors, p)) ^ 3

lemma rad_product {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    (∏ p ∈ x.primeFactors, p) * (∏ p ∈ y.primeFactors, p) =
    (∏ p ∈ (x*y).primeFactors, p) * (∏ p ∈ (x.gcd y).primeFactors, p) := by
  rw [Nat.primeFactors_mul hx.ne' hy.ne', Nat.primeFactors_gcd hx.ne' hy.ne',
    Finset.prod_union_inter]

/-- Only the two endpoints can share a prime, and then only 2. -/
lemma rad_bound (a m : ℕ) (hm : 0 < m) (he : a.factorial = m*(m+1)*(m+2)) :
    (∏ p ∈ m.primeFactors, p) * (∏ p ∈ (m+1).primeFactors, p) *
    (∏ p ∈ (m+2).primeFactors, p) ≤ 2 * 4 ^ a := by
  have hcop : (m+1).Coprime (m+2) := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  have hm1 : 0 < m+1 := by omega
  have hm2 : 0 < m+2 := by omega
  rw [rad_product hm hm1, Nat.gcd_self_add_right, Nat.gcd_one_right,
      Nat.primeFactors_one, Finset.prod_empty, mul_one,
      rad_product (Nat.mul_pos hm hm1) hm2,
      ← he, hcop.gcd_mul_right_cancel, Nat.gcd_self_add_right, mul_comm 2]
  apply Nat.mul_le_mul _ ((Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (by decide : 0 < 2))
    (Nat.prod_primeFactors_dvd _)).trans (Nat.le_of_dvd (by decide) (Nat.gcd_dvd_right _ _)))
  have hs : a.factorial.primeFactors = (Finset.range (a+1)).filter Nat.Prime := by
    ext p
    rw [Nat.mem_primeFactors_of_ne_zero (Nat.factorial_pos a).ne',
      Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
    exact ⟨fun h => ⟨h.1.dvd_factorial.mp h.2, h.1⟩, fun h => ⟨h.2, h.2.dvd_factorial.mpr h.1⟩⟩
  rw [hs]
  exact primorial_le_four_pow a

lemma blocks (m n : ℕ) : (m ^ n * n.factorial) ^ m ≤ ((n + 1) * m).factorial := by
  induction n with
  | zero => simpa using (show 1 ≤ m.factorial from Nat.factorial_pos m)
  | succ n ih =>
    rw [Nat.factorial_succ, pow_succ, Nat.succ_mul (n + 1) m]
    calc
      _ = (m ^ n * n.factorial) ^ m * ((n + 1) * m) ^ m := by
        rw [← mul_pow]; congr 1; ring
      _ ≤ ((n+1)*m).factorial * ((n+1)*m + 1) ^ m :=
        Nat.mul_le_mul ih (Nat.pow_le_pow_left (Nat.le_succ _) _)
      _ ≤ _ := Nat.factorial_mul_pow_le_factorial

lemma growth (a : ℕ) (ha : 13000 ≤ a) : 64 * 4096 ^ a < a.factorial := by
  induction a, ha using Nat.le_induction with
  | base =>
    have h : 64 * 4096 ^ 13000 < (130 ^ 99 * (99 : ℕ).factorial) ^ 130 := by decide +kernel
    have hb := blocks 130 99
    rw [show (99+1)*130 = 13000 by rfl] at hb
    exact Nat.lt_of_lt_of_le h hb
  | succ n hn ih =>
    rw [Nat.factorial_succ, pow_succ, ← mul_assoc, mul_comm (n+1)]
    exact Nat.mul_lt_mul_of_lt_of_le ih (by omega) (by omega)

lemma large (h1 : H1) (h2 : H2) (a m : ℕ) (ha : 13000 ≤ a) (hm : 0 < m)
    (he : a.factorial = m*(m+1)*(m+2)) : False := by
  have hg := growth a ha
  have hm0 : 2 ^ 50000 ≤ m := by
    by_contra! ht
    have ht' : m+2 ≤ 2 ^ 50001 := by
      rw [show 50001 = 50000 + 1 by rfl, pow_succ]
      have aux (v : ℕ) (hv : 0 < v) (h : m < v) : m+2 ≤ v*2 := by omega
      exact aux (2^50000) (Nat.pow_pos (by decide : 0 < 2)) ht
    have hn : a.factorial ≤ (2 ^ 50001) ^ 3 := by
      rw [he, pow_succ, sq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (le_trans (by omega) ht') (le_trans (by omega) ht')) ht'
    rw [← pow_mul] at hn
    have hl : 2 ^ (50001 * 3) ≤ 4096 ^ a := by
      rw [show 4096 = 2 ^ 12 by rfl, ← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    exact (not_le_of_gt hg) (hn.trans (hl.trans (Nat.le_mul_of_pos_left _ (by decide))))
  have hx := h1 m hm0
  have hy := h1 (m+1) (Nat.le_succ_of_le hm0)
  have hz := h2 m hm0
  let R := fun n : ℕ => ∏ p ∈ n.primeFactors, p
  have hh : a.factorial ≤ (R m * R (m+1) * R (m+2))^6 := by
    rw [he]
    calc
      _ ≤ (R m * R (m+1))^3 * (R (m+1) * R (m+2))^3 * (R m * R (m+2))^3 :=
        Nat.mul_le_mul (Nat.mul_le_mul ((Nat.le_succ _).trans hx) ((Nat.le_succ _).trans hy)) hz
      _ = _ := by ring
  have hu := hh.trans (Nat.pow_le_pow_left (rad_bound a m hm he) 6)
  rw [mul_pow, ← pow_mul, mul_comm a, pow_mul] at hu
  exact (not_le_of_gt hg) hu

/-- Each bit added to the mask represents the product starting at the next residue. -/
lemma hit (p t : ℕ) (hp : 0 < p) :
    (Nat.rec (motive := fun _ => ℕ) 0 (fun j mask =>
      mask ||| 2 ^ ((j * (j+1) * (j+2)) % p)) p).testBit (t * (t+1) * (t+2) % p) = true := by
  let mask := Nat.rec (motive := fun _ => ℕ) 0 (fun j z =>
    z ||| 2 ^ (j * (j+1) * (j+2) % p))
  have aux (k j : ℕ) (hj : j < k) : (mask k).testBit (j * (j+1) * (j+2) % p) = true := by
    induction k with
    | zero => omega
    | succ k ih =>
      change (mask k ||| 2 ^ (k * (k+1) * (k+2) % p)).testBit _ = true
      rw [Nat.testBit_or, Nat.testBit_two_pow]
      by_cases h : j = k
      · simp [h]
      · rw [ih (by omega)]; rfl
  have h : t % p ≡ t [MOD p] := Nat.mod_mod t p
  have ht := (h.mul (h.add_right 1)).mul (h.add_right 2)
  change t%p * (t%p+1) * (t%p+2) % p = t * (t+1) * (t+2) % p at ht
  rw [← ht]
  exact aux p (t % p) (Nat.mod_lt t hp)

/-- Carry `a!` modulo the product of all moduli. A zero state records a failed
check and propagates to the end. Neither primality nor coprimality is needed. -/
lemma scan (ps : List ℕ) (N : ℕ)
    (hps : ps.all (fun p => decide (0 < p)) = true)
    (run : Nat.rec (motive := fun _ => ℕ) 5040 (fun i x =>
      if ps.any (fun p => !(Nat.rec (motive := fun _ => ℕ) 0 (fun j mask =>
        mask ||| 2 ^ ((j * (j+1) * (j+2)) % p)) p).testBit (x % p))
      then (i+8)*x % ps.prod else 0) N ≠ 0) :
    ∀ a : ℕ, 7 ≤ a → a < N + 7 → ∀ t : ℕ, a.factorial ≠ t * (t+1) * (t+2) := by
  let mask := fun p : ℕ => Nat.rec (motive := fun _ => ℕ) 0 (fun j z =>
    z ||| 2 ^ (j * (j+1) * (j+2) % p)) p
  let f := Nat.rec (motive := fun _ => ℕ) 5040 (fun i x =>
    if ps.any (fun p => !(mask p).testBit (x%p)) then (i+8)*x % ps.prod else 0)
  have step (i : ℕ) : f (i+1) =
      if ps.any (fun p => !(mask p).testBit (f i%p)) then (i+8)*f i % ps.prod else 0 := rfl
  have good : ∀ i ≤ N, f i ≠ 0 := by
    intro i hi hzero
    apply run
    change f N = 0
    clear run
    induction N, hi using Nat.le_induction with
    | base => exact hzero
    | succ k hk ih => rw [step, ih]; simp
  have congr : ∀ i ≤ N, f i ≡ (i + 7).factorial [MOD ps.prod] := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ i ih =>
      intro hi
      have h := good (i+1) hi
      rw [step] at h ⊢
      split
      · rw [Nat.factorial_succ]
        exact (Nat.mod_mod _ _).trans ((ih (by omega)).mul_left (i+8))
      · rename_i hbad
        exact (h (if_neg hbad)).elim
  intro a ha hN t he
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' ha
  have h := good (i+1) (by omega)
  rw [step] at h
  split at h
  · rename_i hw
    obtain ⟨p, hp, hw⟩ := List.any_eq_true.mp hw
    have hpos := of_decide_eq_true (List.all_eq_true.mp hps p hp)
    have hm : f i % p = (i + 7).factorial % p :=
      (congr i (by omega)).of_dvd (List.dvd_prod hp)
    rw [hm, he, show (mask p).testBit (t * (t+1) * (t+2) % p) = true from hit p t hpos] at hw
    contradiction
  · contradiction

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma screened (a : ℕ) (ha : 7 ≤ a) (hu : a < 13001) (t : ℕ) :
    a.factorial ≠ t * (t+1) * (t+2) := by
  exact scan [13163, 13457, 13099, 13121, 13001, 13177, 13421, 13219,
    13183, 13309, 13229, 13037, 13451, 13103, 13469, 13159] 12994
    (by decide +kernel) (by decide +kernel) a ha hu t

theorem main : H1 → H2 → OMA.R_oeis_a109095_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 a b ha hab he
  by_cases ht : 13000 ≤ a
  · exact (large h1 h2 a (b+1) ht (Nat.succ_pos b) he).elim
  by_cases hs : 7 ≤ a
  · exact (screened a hs (by omega) (b+1) he).elim
  have hsmall : a.factorial ≤ 720 := Nat.factorial_le (show a ≤ 6 by omega)
  have hb : b ≤ 7 := by
    by_contra! h
    have hbig := Nat.mul_le_mul (Nat.mul_le_mul (show 9 ≤ b+1 by omega)
      (show 10 ≤ b+2 by omega)) (show 11 ≤ b+3 by omega)
    omega
  have hex : ∀ i : Fin 7, ∀ j : Fin 8, 2 ≤ i.val → i.val ≤ j.val →
      i.val.factorial = (j.val + 1) * (j.val + 2) * (j.val + 3) → j.val = 7 := by decide +kernel
  exact hex ⟨a, by omega⟩ ⟨b, by omega⟩ ha hab he

end OMA.R_oeis_a109095_R1_H2_R1_H2_R1_H2_R1
