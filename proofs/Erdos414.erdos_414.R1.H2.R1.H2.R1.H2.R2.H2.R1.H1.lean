import OMAReductions.R_Erdos414_erdos_414_R1_H2_R1_H2_R1_H2_R2_H2_R1

open Erdos414

-- Remove a power of p, with enough fuel to cover the interval we need.
private def peel (p n : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0,n)
  | t+1 =>
    if n % p = 0 then
      let a := peel p (n/p) t
      (a.1+1, a.2)
    else (0,n)

private theorem factor (p n t : ℕ) :
    p^(peel p n t).1 * (peel p n t).2 = n := by
  induction t generalizing n with
  | zero => simp [peel]
  | succ t ih =>
    rw [peel]
    split
    · rename_i h
      dsimp only
      rw [pow_succ', mul_assoc, ih, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h)]
    · simp

-- Zero means that the computation failed to certify the divisor count.
private def count : ℕ → ℕ → ℕ
  | 0, n => if n = 1 then 1 else 0
  | k+1, n =>
    if n = 1 then 1 else
    let p := n.minFac
    let a := peel p n 13
    if a.2 % p = 0 then 0 else (a.1+1) * count k a.2

private theorem count_eq (k n : ℕ) (hc : 0 < count k n) :
    count k n = n.divisors.card := by
  induction k generalizing n with
  | zero =>
    by_cases h : n = 1
    · simp [count,h]
    · simp [count,h] at hc
  | succ k ih =>
    by_cases h : n = 1
    · simp [count,h]
    let p := n.minFac
    let a := peel p n 13
    have hp : p.Prime := Nat.minFac_prime h
    have eq : count (k+1) n =
        if a.2 % p = 0 then 0 else (a.1+1) * count k a.2 := by
      rw [count, if_neg h]
    rw [eq] at hc ⊢
    split at hc
    · omega
    · rename_i hd
      have cp : p.Coprime a.2 := hp.coprime_iff_not_dvd.mpr (fun h => hd (Nat.mod_eq_zero_of_dvd h))
      have hx : 0 < count k a.2 := Nat.pos_of_mul_pos_left hc
      rw [if_neg hd, ih _ hx]
      have e : p^a.1 * a.2 = n := factor p n 13
      conv => rhs; rw [← e, (cp.pow_left a.1).card_divisors_mul, Nat.divisors_prime_pow hp]
      simp

-- The mask marks the starts from 8060 to 8310 which we use. Before
-- 8060 we certify the entire interval, including the reference point 6000.
private def marked (n : ℕ) : Prop :=
  n < 8060 ∨ (0x444444465e46eefefeeefefefeeeefeefefeeefeffeeffeefffffeffefffffe : ℕ).testBit (n-8060) = true

private instance (n : ℕ) : Decidable (marked n) := by unfold marked; infer_instance

private abbrev valid (n : ℕ) :=
  n < 8310 → marked n → 0 < count 5 n ∧ n + count 5 n ≤ 8310 ∧ marked (n + count 5 n)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem table : ∀ i : Fin 47, ∀ j : Fin 50,
    valid (6000 + 50*i.val + j.val) := by
  decide +kernel

private theorem hit (n : ℕ) (hl : 6000 ≤ n) (hu : n ≤ 8310) (hm : marked n) :
    ∃ i : ℕ, h^[i] n = 8310 := by
  by_cases e : n = 8310
  · exact ⟨0,e⟩
  have a := table ⟨(n-6000)/50,by omega⟩ ⟨(n-6000)%50,by omega⟩
  dsimp only at a
  rw [show 6000 + 50*((n-6000)/50) + (n-6000)%50 = n by omega] at a
  obtain ⟨hp,hb,hs⟩ := a (by omega) hm
  obtain ⟨i,hi⟩ := hit (n + count 5 n) (by omega) hb hs
  refine ⟨i+1, ?_⟩
  rw [Function.iterate_succ_apply]
  rw [count_eq 5 n hp] at hi
  exact hi
termination_by 8310 - n
decreasing_by omega

theorem OMA.solution : OMA.R_Erdos414_erdos_414_R1_H2_R1_H2_R1_H2_R2_H2_R1.H1 := by
  intro n hl hu _
  obtain ⟨i,hi⟩ := hit n (by omega) (by omega) (Or.inl (by omega))
  obtain ⟨j,hj⟩ := hit 6000 le_rfl (by decide) (Or.inl (by decide))
  exact ⟨6000,by decide,hl,i,j,hi.trans hj.symm⟩
