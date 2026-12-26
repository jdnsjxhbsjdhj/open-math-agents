import OMAReductions.R_OeisA236566_conjecture_1_R1

-- Reduction OeisA236566.conjecture_1.R1.H2.R2 of step OeisA236566.conjecture_1.R1.H2
-- Credit: @winsid96

/-
For p prime in the central interval, consider Q = 2n-p and R equal to
the (p+2)-nd prime plus two. Sift Q and R independently by primes up
to their respective cube roots. Write S for the candidates passing both.

A survivor on either side is prime or factors uniquely as u*v with
u and v prime and u ≤ v < u². Let B(x) count these balanced pairs.
If both sides are composite we have subtracted the same candidate
twice. The exact identity in joint retains this correction.

Three estimates are open. We need S nonempty and each one-sided
balanced-pair sum at most 45 percent of |S|. Under the two upper
bounds alone, the representation count is at least a tenth of |S|
plus the number of double failures.
-/

namespace OMA.R_OeisA236566_conjecture_1_R1_H2_R2

open Finset
open scoped Classical

/-- Simultaneous sifting of the complement and the shifted indexed prime. -/
def H1 : Prop := ∀ n : ℕ, 200000000 < n →
  let I := (Icc ((n+1)/2) (3*n/2)).filter Nat.Prime
  let Q (p : ℕ) := 2*n-p
  let R (p : ℕ) := Nat.nth Nat.Prime (p+1) + 2
  let S := I.filter fun p => Q p < (Q p).minFac^3 ∧ R p < (R p).minFac^3
  0 < S.card

/-- Incidences of balanced factorizations of the complement, with the shift sifted. -/
def H2 : Prop := ∀ n : ℕ, 200000000 < n →
  let I := (Icc ((n+1)/2) (3*n/2)).filter Nat.Prime
  let Q (p : ℕ) := 2*n-p
  let R (p : ℕ) := Nat.nth Nat.Prime (p+1) + 2
  let S := I.filter fun p => Q p < (Q p).minFac^3 ∧ R p < (R p).minFac^3
  let B (x : ℕ) := #((range (x+1)).filter fun u => u.Prime ∧
      ∃ v : ℕ, v.Prime ∧ u ≤ v ∧ v < u^2 ∧ u*v = x)
  20*(∑ p ∈ I, if R p < (R p).minFac^3 then B (Q p) else 0) ≤ 9*S.card

/-- Incidences of balanced factorizations of the shift, with the complement sifted. -/
def H3 : Prop := ∀ n : ℕ, 200000000 < n →
  let I := (Icc ((n+1)/2) (3*n/2)).filter Nat.Prime
  let Q (p : ℕ) := 2*n-p
  let R (p : ℕ) := Nat.nth Nat.Prime (p+1) + 2
  let S := I.filter fun p => Q p < (Q p).minFac^3 ∧ R p < (R p).minFac^3
  let B (x : ℕ) := #((range (x+1)).filter fun u => u.Prime ∧
      ∃ v : ℕ, v.Prime ∧ u ≤ v ∧ v < u^2 ∧ u*v = x)
  20*(∑ p ∈ I, if Q p < (Q p).minFac^3 then B (R p) else 0) ≤ 9*S.card

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c0e3ec23f8e58645c65641185b037a5eb204880c/reductions/OeisA229969.conjecture_3b.R2.H1.R1.lean#L26-L46 (via LTS Wiki)
-- Credit: @osvo
theorem semiprime_of_rough_composite {m : ℕ} (hm : 1 < m) (hc : ¬m.Prime)
    (hrough : m < m.minFac ^ 3) :
    ∃ s : ℕ, s.Prime ∧ m.minFac ≤ s ∧ m = m.minFac * s := by
  let s := m / m.minFac
  have hfac : m = m.minFac * s := (Nat.mul_div_cancel' (Nat.minFac_dvd m)).symm
  have hrs : m.minFac ≤ s := Nat.minFac_le_div (by omega) hc
  have hrp : m.minFac.Prime := Nat.minFac_prime (by omega)
  refine ⟨s, ?_, hrs, hfac⟩
  by_contra hsp
  have hs2 := hrp.two_le.trans hrs
  have hsd : s ∣ m := ⟨m.minFac, by simpa [Nat.mul_comm] using hfac⟩
  have hsmall : m.minFac ≤ s.minFac :=
    Nat.minFac_le_of_dvd (Nat.minFac_prime (show s ≠ 1 by omega)).two_le
      ((Nat.minFac_dvd s).trans hsd)
  have hsq : m.minFac ^ 2 ≤ s :=
    (Nat.pow_le_pow_left hsmall 2).trans (Nat.minFac_sq_le_self (by omega) hsp)
  have hcube : m.minFac ^ 3 ≤ m := calc
    m.minFac ^ 3 = m.minFac * m.minFac ^ 2 := by rw [pow_succ']
    _ ≤ m.minFac * s := Nat.mul_le_mul_left _ hsq
    _ = m := hfac.symm
  exact (not_le_of_gt hrough) hcube

lemma balanced_unique {x u v : ℕ} (hx : 1 < x) (hu : u.Prime) (hv : v.Prime)
    (h : u ≤ v) (e : u*v = x) : u = x.minFac := by
  have hp := Nat.minFac_prime (show x ≠ 1 by omega)
  have le : x.minFac ≤ u := Nat.minFac_le_of_dvd hu.two_le ⟨v,e.symm⟩
  have d : x.minFac ∣ u*v := e.symm ▸ Nat.minFac_dvd x
  rcases hp.dvd_mul.mp d with a|a
  · exact (hu.dvd_iff_eq hp.ne_one).mp a
  · have := (hv.dvd_iff_eq hp.ne_one).mp a
    omega

/-- The smaller factor of a balanced prime pair is unique, including for a square. -/
theorem pair_count (x : ℕ) (hx : 1 < x) :
    #((range (x+1)).filter fun u => u.Prime ∧
      ∃ v : ℕ, v.Prime ∧ u ≤ v ∧ v < u^2 ∧ u*v = x) =
      if x < x.minFac^3 ∧ ¬x.Prime then 1 else 0 := by
  let F := (range (x+1)).filter fun u => u.Prime ∧
      ∃ v : ℕ, v.Prime ∧ u ≤ v ∧ v < u^2 ∧ u*v = x
  have only (u : ℕ) (h : u ∈ F) :
      u = x.minFac ∧ x < x.minFac^3 ∧ ¬x.Prime := by
    obtain ⟨_,hu,v,hv,le,lt,e⟩ := mem_filter.mp h
    have key := balanced_unique hx hu hv le e
    refine ⟨key,?_,?_⟩
    · rw [← key,pow_succ']
      exact e.symm.trans_lt (Nat.mul_lt_mul_of_pos_left lt hu.pos)
    · have a : u < x := by
        calc
          u = u*1 := (mul_one _).symm
          _ < u*v := Nat.mul_lt_mul_of_pos_left hv.one_lt hu.pos
          _ = x := e
      exact (Nat.not_prime_iff_minFac_lt hx).mpr (by omega)
  split
  · rename_i yes
    obtain ⟨v,hv,le,e⟩ := semiprime_of_rough_composite hx yes.2 yes.1
    have lt : v < x.minFac^2 := by
      apply Nat.lt_of_mul_lt_mul_left (a := x.minFac)
      rw [← e,← pow_succ']
      exact yes.1
    have singleton : F = {x.minFac} := by
      ext u
      rw [mem_singleton]
      refine ⟨fun h => (only u h).1,?_⟩
      intro eq
      subst u
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.minFac_le (by omega))),
        Nat.minFac_prime (by omega),v,hv,le,lt,e.symm⟩
    change F.card = 1
    rw [singleton,card_singleton]
  · rename_i no
    exact card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr (fun u h => no (only u h).2))

lemma prime_passes {x : ℕ} (h : x.Prime) : x < x.minFac^3 := by
  rw [h.minFac_eq]
  calc
    x = x*1 := (mul_one _).symm
    _ < x*x^2 := Nat.mul_lt_mul_of_pos_left (one_lt_pow₀ h.one_lt (by decide)) h.pos
    _ = x^3 := (pow_succ' x 2).symm

/-- Exact joint sieve. The last sum corrects for subtracting a candidate twice. -/
theorem joint (I : Finset ℕ) (Q R : ℕ → ℕ)
    (h : ∀ p ∈ I, 1 < Q p ∧ 1 < R p) :
    let B (x : ℕ) := #((range (x+1)).filter fun u => u.Prime ∧
      ∃ v : ℕ, v.Prime ∧ u ≤ v ∧ v < u^2 ∧ u*v = x);
    (I.filter fun p => (Q p).Prime ∧ (R p).Prime).card +
      (∑ p ∈ I, if R p < (R p).minFac^3 then B (Q p) else 0) +
      (∑ p ∈ I, if Q p < (Q p).minFac^3 then B (R p) else 0) =
    (I.filter fun p => Q p < (Q p).minFac^3 ∧ R p < (R p).minFac^3).card +
      (∑ p ∈ I, B (Q p)*B (R p)) := by
  intro B
  rw [card_filter,card_filter,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro p hp
  have a : (Q p).Prime → Q p < (Q p).minFac^3 := prime_passes
  have b : (R p).Prime → R p < (R p).minFac^3 := prime_passes
  have u : B (Q p) = _ := pair_count _ (h p hp).1
  have v : B (R p) = _ := pair_count _ (h p hp).2
  rw [u,v]
  by_cases hq : (Q p).Prime
  · have g := a hq
    by_cases hr : (R p).Prime
    · simp [-Nat.Prime.minFac_eq,hq,hr,g,b hr]
    · simp [-Nat.Prime.minFac_eq,hq,hr,g]
  · by_cases hr : (R p).Prime
    · simp [-Nat.Prime.minFac_eq,hq,hr,b hr]
    · by_cases g : Q p < (Q p).minFac^3 <;>
        by_cases f : R p < (R p).minFac^3 <;> simp [g,f,hq,hr]

/-- The contribution from the middle interval alone covers one tenth
of the simultaneous sift and the entire correction for overlap. -/
theorem lower_bound (h₂ : H2) (h₃ : H3) (n : ℕ) (hn : 200000000 < n) :
    let I := (Icc ((n+1)/2) (3*n/2)).filter Nat.Prime
    let Q (p : ℕ) := 2*n-p
    let R (p : ℕ) := Nat.nth Nat.Prime (p+1) + 2
    let S := I.filter fun p => Q p < (Q p).minFac^3 ∧ R p < (R p).minFac^3
    let B (x : ℕ) := #((range (x+1)).filter fun u => u.Prime ∧
      ∃ v : ℕ, v.Prime ∧ u ≤ v ∧ v < u^2 ∧ u*v = x)
    S.card + 10*(∑ p ∈ I, B (Q p)*B (R p)) ≤ 10*OeisA236566.a n := by
  intro I Q R S B
  have pos (p) (hp : p ∈ I) : 1 < Q p ∧ 1 < R p := by
    have le := (mem_Icc.mp (mem_filter.mp hp).1).2
    unfold Q R
    omega
  have e := joint I Q R pos
  change #{p ∈ I | (Q p).Prime ∧ (R p).Prime} +
    (∑ p ∈ I, if R p < (R p).minFac^3 then B (Q p) else 0) +
    (∑ p ∈ I, if Q p < (Q p).minFac^3 then B (R p) else 0) =
    S.card + ∑ p ∈ I, B (Q p)*B (R p) at e
  have sub : #{p ∈ I | (Q p).Prime ∧ (R p).Prime} ≤ OeisA236566.a n := by
    rw [OeisA236566.a,← card_filter]
    apply card_le_card
    intro p hp
    obtain ⟨hI,hq,hr⟩ := mem_filter.mp hp
    obtain ⟨hl,hp⟩ := mem_filter.mp hI
    have := (mem_Icc.mp hl).2
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),hp,hq,hr⟩
  have hq : 20*(∑ p ∈ I, if R p < (R p).minFac^3 then B (Q p) else 0) ≤ 9*S.card :=
    h₂ n hn
  have hr : 20*(∑ p ∈ I, if Q p < (Q p).minFac^3 then B (R p) else 0) ≤ 9*S.card :=
    h₃ n hn
  omega

theorem main : H1 → H2 → H3 → OMA.R_OeisA236566_conjecture_1_R1.H2 := by
  intro h₁ h₂ h₃ n hn
  have h := h₁ n hn
  have g := lower_bound h₂ h₃ n hn
  dsimp only at h g
  omega

end OMA.R_OeisA236566_conjecture_1_R1_H2_R2
