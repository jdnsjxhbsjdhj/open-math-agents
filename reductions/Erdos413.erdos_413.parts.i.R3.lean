import FormalConjectures.ErdosProblems.«413»

-- Reduction Erdos413.erdos_413.parts.i.R3 of Erdős Problem 413 — i
-- Credit: @Ethant35

/-!
# A two-prime sieve for barriers

Author: Ethan

The progression n divisible by every d squared for d up to k presieves small primes.
We use two prime conditions, then a separate roughness test at each later shift.
The factorial cutoff handles the rest uniformly. Compare Lau, arXiv:2604.15042,
and Hong, hexagon:2612.05319v1, §7, for estimates on related shifted events.
-/

namespace OMA.R_Erdos413_erdos_413_parts_i_R3

open Finset Filter ArithmeticFunction
open scoped omega Nat

/-- Abundance of prime pairs in a growing progression. The two primes are p
and 2p+1 with p = n/2-1. No longer prime tuple is prescribed. -/
def H1 : Prop :=
  ∀ A N : ℕ, ∃ k : ℕ, N ≤ k ∧
    A ^ k < ((Ioc k k.factorial).filter fun n =>
      (∀ d ∈ Icc 1 k, d ^ 2 ∣ n) ∧ (n - 1).Prime ∧ (n / 2 - 1).Prime).card

/-- Successive sieve estimate. From stage d-1 to d, test just the least prime
of n/d-1. The square root error is relative to the original population,
so a final empty stage is allowed by this estimate in isolation. -/
def H2 : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ᶠ k : ℕ in atTop,
    let S := (Ioc k k.factorial).filter fun n =>
      (∀ d ∈ Icc 1 k, d ^ 2 ∣ n) ∧ (n - 1).Prime ∧ (n / 2 - 1).Prime
    let F (j : ℕ) := (S.filter fun n => ∀ d ∈ Icc 3 j,
      let q := n / d - 1
      q < q.minFac ^ (d + 1 - d.primeFactors.card)).card
    ∀ j < k, (j + 1) * F j ≤ (C * k) * (F (j + 1) + S.card.sqrt)

/-- The c distinct positive factors have product at least c factorial. -/
lemma factorial_le_product (s : Finset ℕ) (hs : ∀ x ∈ s, 1 ≤ x) :
    s.card ! ≤ ∏ x ∈ s, x := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s hmax ih =>
    have ha : a ∉ s := fun h => lt_irrefl _ (hmax a h)
    have hs' : ∀ x ∈ s, 1 ≤ x := fun x hx => hs _ (mem_insert_of_mem hx)
    have hsize : (insert a s).card ≤ a := by
      have hi : insert a s ⊆ Icc 1 a := by
        intro x hx
        refine mem_Icc.2 ⟨hs x hx, ?_⟩
        rcases mem_insert.1 hx with rfl | h
        · exact le_rfl
        · exact (hmax x h).le
      simpa [Nat.card_Icc] using card_le_card hi
    rw [card_insert_of_notMem ha] at hsize
    rw [card_insert_of_notMem ha, Nat.factorial_succ, prod_insert ha]
    exact Nat.mul_le_mul hsize (ih hs')

/-- Offsets beyond k are automatic when n is at most k factorial. -/
lemma past_window {m k : ℕ} (hm : m < k !) : m.primeFactors.card ≤ k := by
  by_cases hm0 : m = 0
  · simp [hm0]
  have hprod := factorial_le_product m.primeFactors
    (fun _ hp => (Nat.prime_of_mem_primeFactors hp).one_lt.le)
  have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) (Nat.prod_primeFactors_dvd m)
  by_contra! h
  exact hm.not_ge ((Nat.factorial_le h.le).trans (hprod.trans hle))

lemma minFac_power {q : ℕ} (hq : 0 < q) : q.minFac ^ q.primeFactors.card ≤ q := by
  calc
    _ = ∏ _p ∈ q.primeFactors, q.minFac := (prod_const _).symm
    _ ≤ ∏ p ∈ q.primeFactors, p := by
      refine prod_le_prod (fun _ _ => Nat.zero_le _) ?_
      intro p hp
      exact Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactors hp).two_le
        (Nat.dvd_of_mem_primeFactors hp)
    _ ≤ q := Nat.le_of_dvd hq (Nat.prod_primeFactors_dvd q)

/-- A prime cofactor at offsets one and two, or the single least-factor test
at larger offsets, suffices after removing the prescribed divisor. -/
lemma at_offset {n d : ℕ} (hd : 1 ≤ d) (hdn : d < n) (hdv : d ^ 2 ∣ n)
    (hsmall : d ≤ 2 → (n / d - 1).Prime)
    (htest : 3 ≤ d → let q := n / d - 1
      q < q.minFac ^ (d + 1 - d.primeFactors.card)) :
    (n - d).primeFactors.card ≤ d := by
  have hdiv : d ∣ n := (dvd_pow_self d (by decide : 2 ≠ 0)).trans hdv
  let q := n / d - 1
  have hfactor : n - d = d * q := by
    unfold q
    rw [Nat.mul_sub_left_distrib, Nat.mul_one, Nat.mul_div_cancel' hdiv]
  have hq : 0 < q := by
    by_contra! h
    rw [show q = 0 by omega, mul_zero] at hfactor
    omega
  rw [hfactor, Nat.primeFactors_mul (by omega) hq.ne']
  refine (card_union_le _ _).trans ?_
  by_cases h2 : d ≤ 2
  · have hp : q.Prime := hsmall h2
    rw [hp.primeFactors, card_singleton]
    have hsub : d.primeFactors ⊆ Icc 2 d := fun _ h =>
      mem_Icc.2 ⟨(Nat.prime_of_mem_primeFactors h).two_le, Nat.le_of_mem_primeFactors h⟩
    have h := card_le_card hsub
    rw [Nat.card_Icc] at h
    omega
  · have hrough : q < q.minFac ^ (d + 1 - d.primeFactors.card) := htest (by omega)
    by_contra! h
    have he : d + 1 - d.primeFactors.card ≤ q.primeFactors.card := by omega
    exact hrough.not_ge ((Nat.pow_le_pow_right (Nat.minFac_pos q) he).trans (minFac_power hq))

/-- An elementary factorial estimate suffices. No asymptotic form of Stirling is needed. -/
lemma power_bound (k : ℕ) : k ^ k ≤ k ! * 4 ^ k := by
  calc
    k ^ k ≤ (2 * k + 1 - k) ^ k := Nat.pow_le_pow_left (by omega) _
    _ ≤ (2 * k).descFactorial k := Nat.pow_sub_le_descFactorial _ _
    _ = k ! * (2 * k).choose k := Nat.descFactorial_eq_factorial_mul_choose _ _
    _ ≤ k ! * 2 ^ (2 * k) := Nat.mul_le_mul_left _ (Nat.choose_le_two_pow _ _)
    _ = k ! * 4 ^ k := by rw [pow_mul]; norm_num

/-- Iteration keeps the errors on the original scale, without dividing or rounding. -/
lemma accumulate (F : ℕ → ℕ) {k C E : ℕ} (hC : 1 ≤ C)
    (hstep : ∀ j < k, (j + 1) * F j ≤ (C * k) * (F (j + 1) + E)) :
    ∀ j ≤ k, j ! * F 0 ≤ (C * k) ^ j * (F j + j * E) := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    intro hj
    have hj' : j + 1 ≤ C * k := hj.trans (Nat.le_mul_of_pos_left k hC)
    have he := Nat.mul_le_mul_right (j * E) hj'
    have ht : (j + 1) * (F j + j * E) ≤ (C * k) * (F (j + 1) + (j + 1) * E) := by
      rw [Nat.mul_add]
      refine (Nat.add_le_add (hstep j hj) he).trans_eq ?_
      ring
    rw [Nat.factorial_succ, mul_assoc, pow_succ, mul_assoc]
    calc
      _ ≤ (j + 1) * ((C * k) ^ j * (F j + j * E)) :=
        Nat.mul_le_mul_left _ (ih (by omega))
      _ = (C * k) ^ j * ((j + 1) * (F j + j * E)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ ht

lemma survives (F : ℕ → ℕ) {k C : ℕ} (hC : 1 ≤ C)
    (hstart : ((8 * C) ^ 2) ^ k < F 0)
    (hstep : ∀ j < k, (j + 1) * F j ≤ (C * k) * (F (j + 1) + (F 0).sqrt)) :
    0 < F k := by
  by_contra! h
  have htotal := accumulate F hC hstep k le_rfl
  rw [show F k = 0 by omega, zero_add, mul_pow] at htotal
  have hbound : F 0 ≤ (8 * C) ^ k * (F 0).sqrt := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos k)
    calc
      _ ≤ _ := htotal
      _ ≤ (C ^ k * (k ! * 4 ^ k)) * (2 ^ k * (F 0).sqrt) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (power_bound k))
          (Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le)
      _ = _ := by
        rw [show 8 * C = C * 4 * 2 by ring, mul_pow, mul_pow]
        ring
  have hsq : F 0 * F 0 ≤ ((8 * C) ^ 2) ^ k * F 0 := by
    calc
      _ ≤ _ := Nat.mul_le_mul hbound hbound
      _ = ((8 * C) ^ 2) ^ k * ((F 0).sqrt * (F 0).sqrt) := by
        rw [← pow_mul, Nat.mul_comm 2 k, pow_mul, sq]
        ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.sqrt_le _)
  exact hstart.not_ge (Nat.le_of_mul_le_mul_right hsq (by omega))

theorem main : H1 → H2 → type_of% @Erdos413.erdos_413.parts.i := by
  intro hp hs
  obtain ⟨C, hC, htyp⟩ := hs
  obtain ⟨K, hK⟩ := eventually_atTop.1 htyp
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨k, hk, hm⟩ := hp ((8 * C) ^ 2) (max K N)
  let S := (Ioc k k.factorial).filter fun n =>
      (∀ d ∈ Icc 1 k, d ^ 2 ∣ n) ∧ (n - 1).Prime ∧ (n / 2 - 1).Prime
  let F (j : ℕ) := (S.filter fun n => ∀ d ∈ Icc 3 j,
      let q := n / d - 1
      q < q.minFac ^ (d + 1 - d.primeFactors.card)).card
  have hzero : F 0 = S.card := by
    have he : Icc 3 0 = (∅ : Finset ℕ) := by decide
    unfold F
    rw [he]
    simp
  have hstart : ((8 * C) ^ 2) ^ k < F 0 := by rw [hzero]; exact hm
  have hpos : 0 < F k := by
    apply survives F hC hstart
    rw [hzero]
    exact hK k ((le_max_left _ _).trans hk)
  obtain ⟨n, hn⟩ := Finset.card_pos.1 hpos
  obtain ⟨hnS, hrough⟩ := mem_filter.1 hn
  obtain ⟨hinterval, hdiv, hp1, hp2⟩ := mem_filter.1 hnS
  obtain ⟨hkn, hnf⟩ := mem_Ioc.1 hinterval
  refine ⟨n, ?_, lt_of_le_of_lt ((le_max_right _ _).trans hk) hkn⟩
  intro m hmn
  simp only [cardDistinctFactors_eq_card_primeFactors]
  have hcard : m.primeFactors.card ≤ n - m := by
    by_cases hwin : n - m ≤ k
    · have hd : n - m ∈ Icc 1 k := mem_Icc.2 ⟨by omega, hwin⟩
      have hoff := at_offset (n := n) (d := n - m) (by omega) (by omega) (hdiv _ hd)
        (by
          intro h2
          rcases (show n - m = 1 ∨ n - m = 2 by omega) with h | h
          · simpa [h] using hp1
          · rw [h]; exact hp2)
        (fun h3 => hrough _ (mem_Icc.2 ⟨h3, hwin⟩))
      rwa [Nat.sub_sub_self hmn.le] at hoff
    · exact (past_window (hmn.trans_le hnf)).trans (by omega)
  exact_mod_cast (show m + m.primeFactors.card ≤ n by omega)

end OMA.R_Erdos413_erdos_413_parts_i_R3
