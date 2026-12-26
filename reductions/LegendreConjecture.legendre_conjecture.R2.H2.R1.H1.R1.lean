import OMAReductions.R_LegendreConjecture_legendre_conjecture_R2_H2_R1

-- Reduction LegendreConjecture.legendre_conjecture.R2.H2.R1.H1.R1 of step LegendreConjecture.legendre_conjecture.R2.H2.R1.H1
-- Credit: @Falcury

/-
Separate the sieve for single primes from the pair estimate.
Charge each for half of a common upper bound for repeated prime factors.
This bound uses only floors. A multiple of p^j in the sifted set has
a cofactor coprime to six, hence of the form 6k+1 or 6k+5.
Discarding the multiple-of-three restriction makes the bound too costly.
Neither remaining estimate needs the distribution of rough numbers
in any residue class modulo a higher prime power.
-/

namespace OMA.R_LegendreConjecture_legendre_conjecture_R2_H2_R1_H1_R1

open Finset

/-- Count by the index of the cofactor among positive integers coprime to six. -/
lemma wheel (s : Finset ℕ) (a b d : ℕ) (hd : 0 < d)
    (hs : ∀ x ∈ s, a < x ∧ x ≤ b ∧ Odd x ∧ ¬ 3 ∣ x) :
    (s.filter (fun x => d ∣ x)).card ≤
      ((b/d + 5)/6 + (b/d + 1)/6) - ((a/d + 5)/6 + (a/d + 1)/6) := by
  let F (t : ℕ) := (t+5)/6 + (t+1)/6
  have strict (u v : ℕ) (h : u < v) (hv : v % 2 = 1) (ht : ¬ 3 ∣ v) : F u < F v := by
    have h2 := Nat.mod_mod_of_dvd v (by decide : 2 ∣ 6)
    have h3 := Nat.mod_mod_of_dvd v (by decide : 3 ∣ 6)
    have h3n : v % 3 ≠ 0 := mt Nat.dvd_of_mod_eq_zero ht
    have hl := Nat.mod_lt v (by decide : 0 < 6)
    have hsix : v % 6 = 1 ∨ v % 6 = 5 := by
      interval_cases v % 6 <;> omega
    have he := Nat.mod_add_div v 6
    unfold F
    rcases hsix with h1|h5 <;> omega
  have aux (x : ℕ) (hx : x ∈ s.filter (fun x => d ∣ x)) :
      x/d*d = x ∧ (x/d)%2 = 1 ∧ ¬ 3 ∣ x/d := by
    obtain ⟨hm,hk⟩ := mem_filter.mp hx
    obtain ⟨_,_,ho,h3⟩ := hs x hm
    have he := Nat.div_mul_cancel hk
    rw [← he] at ho h3
    exact ⟨he, Nat.odd_iff.mp (Nat.odd_mul.mp ho).1, fun h => h3 (dvd_mul_of_dvd_left h _)⟩
  change _ ≤ F (b/d) - F (a/d)
  rw [← Nat.card_Ioc]
  refine card_le_card_of_injOn (fun x => F (x/d)) ?_ ?_
  · intro x hx
    obtain ⟨he,ho,h3⟩ := aux x hx
    obtain ⟨hl,hu,_⟩ := hs x (mem_filter.mp hx).1
    have hlt : a/d < x/d := (Nat.div_lt_iff_lt_mul hd).mpr (by rwa [he])
    have hle : x/d ≤ b/d := Nat.div_le_div_right hu
    exact mem_Ioc.mpr ⟨strict _ _ hlt ho h3, by change F (x/d) ≤ F (b/d); unfold F; omega⟩
  · intro x hx y hy he
    change F (x/d) = F (y/d) at he
    obtain ⟨ex,ox,tx⟩ := aux x hx
    obtain ⟨ey,oy,ty⟩ := aux y hy
    rcases lt_trichotomy (x/d) (y/d) with h|h|h
    · exact False.elim ((strict _ _ h oy ty).ne he)
    · rw [h,ey] at ex
      exact ex.symm
    · exact False.elim ((strict _ _ h ox tx).ne he.symm)

/-- Expand the multiplicity past the first copy and bound just that tail. -/
lemma repeated (n : ℕ) (hn : 2048 < n) (p : ℕ) (hp : p.Prime) :
    let s := (Ioo (n^2) ((n+1)^2)).filter fun x => Odd x ∧ (n+1)^3 < x.minFac^13
    let F (t : ℕ) := (t+5)/6 + (t+1)/6
    let E := if (n+1)^3 < p^13 then
       ∑ j ∈ Icc 2 8, (F ((n^2+2*n)/p^j) - F (n^2/p^j)) else 0
    (∑ x ∈ s, x.factorization p) ≤ (s.filter fun x => p ∣ x).card + E := by
  intro s F E
  have hpos (x : ℕ) (hx : x ∈ s) : 0 < x :=
    lt_of_le_of_lt (Nat.zero_le _) (mem_Ioo.mp (mem_filter.mp hx).1).1
  by_cases h : (n+1)^3 < p^13
  · have hs (x : ℕ) (hx : x ∈ s) :
        n^2 < x ∧ x ≤ n^2+2*n ∧ Odd x ∧ ¬ 3 ∣ x := by
      obtain ⟨hi,ho,hr⟩ := mem_filter.mp hx
      obtain ⟨hl,hu⟩ := mem_Ioo.mp hi
      refine ⟨hl, by nlinarith, ho, ?_⟩
      intro hd
      have h3 := Nat.minFac_le_of_dvd (by decide : 2 ≤ 3) hd
      have hh := Nat.pow_le_pow_left h3 13
      have hl' := Nat.pow_le_pow_left (by omega : 2049 ≤ n+1) 3
      omega
    have expand (x : ℕ) (hx : x ∈ s) :
        x.factorization p = (if p ∣ x then 1 else 0) +
          ∑ j ∈ Icc 2 8, (if p^j ∣ x then 1 else 0 : ℕ) := by
      have hx0 := hpos x hx
      have h8 : x.factorization p ≤ 8 := by
        by_contra! h9
        have hd := (hp.pow_dvd_iff_le_factorization hx0.ne').mpr h9
        have hu := (mem_Ioo.mp (mem_filter.mp hx).1).2
        have hlt := (Nat.le_of_dvd hx0 hd).trans_lt hu
        have low := Nat.pow_le_pow_left h.le 9
        have high := Nat.pow_lt_pow_left hlt (by decide : (13:ℕ) ≠ 0)
        rw [← pow_mul, ← pow_mul, Nat.mul_comm 13 9] at low
        rw [← pow_mul, ← pow_mul] at high
        exact (low.trans_lt high).not_ge (Nat.pow_le_pow_right (by omega) (by decide))
      rw [sum_boole]
      have he : (Icc 2 8).filter (fun j => p^j ∣ x) = Icc 2 (x.factorization p) := by
        ext j
        simp only [mem_filter, mem_Icc, hp.pow_dvd_iff_le_factorization hx0.ne']
        omega
      rw [he, Nat.card_Icc, Nat.cast_id]
      split
      · rename_i hdiv
        have := (hp.dvd_iff_one_le_factorization hx0.ne').mp hdiv
        omega
      · rename_i hdiv
        have := mt (hp.dvd_iff_one_le_factorization hx0.ne').mpr hdiv
        omega
    rw [sum_congr rfl expand, sum_add_distrib, sum_boole, sum_comm]
    simp only [sum_boole]
    unfold E
    rw [if_pos h]
    exact Nat.add_le_add_left (sum_le_sum fun j _ =>
      wheel s (n^2) (n^2+2*n) (p^j) (pow_pos hp.pos _) hs) _
  · have he (x : ℕ) (hx : x ∈ s) : x.factorization p = 0 := by
      by_contra hne
      have hl := Nat.minFac_le_of_dvd hp.two_le (Nat.dvd_of_factorization_pos hne)
      exact h (lt_of_lt_of_le (mem_filter.mp hx).2.2 (Nat.pow_le_pow_left hl _))
    rw [sum_eq_zero he]
    exact Nat.zero_le _

/-- Combine two multiplicative estimates, then lower the total
exponent separately at every prime. -/
lemma combine (n X Y Z : ℕ) (a e b : ℕ → ℕ)
    (h₁ : X * (∏ p ∈ n.primesLE, (n+1)^(a p + e p)) ≤
      Y * (∏ p ∈ n.primesLE, p^(a p + e p)))
    (h₂ : (∏ p ∈ n.primesLE, (n+1)^(e p)) ≤ (∏ p ∈ n.primesLE, p^(e p)) * Z)
    (hb : ∀ p ∈ n.primesLE, b p ≤ a p + e p + e p) :
    X * (∏ p ∈ n.primesLE, (n+1)^(b p)) ≤ Y * (∏ p ∈ n.primesLE, p^(b p)) * Z := by
  let d := fun p => a p + e p + e p - b p
  have he (p : ℕ) (hp : p ∈ n.primesLE) : a p + e p + e p = b p + d p := by
    have := hb p hp
    unfold d
    omega
  have pr (f : ℕ → ℕ) :
      (∏ p ∈ n.primesLE, f p^(a p + e p)) * (∏ p ∈ n.primesLE, f p^(e p)) =
      (∏ p ∈ n.primesLE, f p^(b p)) * (∏ p ∈ n.primesLE, f p^(d p)) := by
    rw [← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun p hp => ?_
    rw [← pow_add, he p hp, pow_add]
  have h := Nat.mul_le_mul h₁ h₂
  rw [mul_assoc, pr (fun _ => n+1), ← mul_assoc _ _ Z, mul_assoc Y,
    pr (fun p => p), ← mul_assoc, ← mul_assoc Y] at h
  have hd : (∏ p ∈ n.primesLE, p^(d p)) ≤ (∏ p ∈ n.primesLE, (n+1)^(d p)) := by
    exact prod_le_prod' fun p hp => Nat.pow_le_pow_left
      (Nat.le_succ_of_le (Nat.mem_primesLE.mp hp).1) _
  apply le_of_mul_le_mul_right _ (show 0 < ∏ p ∈ n.primesLE, (n+1)^(d p) from
    prod_pos fun p _ => by positivity)
  refine h.trans ?_
  rw [mul_right_comm _ _ Z]
  exact Nat.mul_le_mul_left _ hd

/-- Only divisibility by single primes appears in this lower estimate. -/
def H1 : Prop :=
  ∀ n : ℕ, 2048 < n → Even n →
    let s := (Ioo (n^2) ((n+1)^2)).filter fun x => Odd x ∧ (n+1)^3 < x.minFac^13
    let F (t : ℕ) := (t+5)/6 + (t+1)/6
    let E := fun p : ℕ => if (n+1)^3 < p^13 then
       ∑ j ∈ Icc 2 8, (F ((n^2+2*n)/p^j) - F (n^2/p^j)) else 0
    let d := fun p : ℕ => 14 * (s.filter fun x => p ∣ x).card + 7 * E p
    (4^n)^14 * (∏ p ∈ n.primesLE, (n+1)^(d p)) ≤
      (n+1)^(14*s.card) * (∏ p ∈ n.primesLE, p^(d p))

/-- The squarefree pair terms need only cover half of the explicit
repeated-factor cost. -/
def H2 : Prop :=
  ∀ n : ℕ, 2048 < n → Even n →
    let s := (Ioo (n^2) ((n+1)^2)).filter fun x => Odd x ∧ (n+1)^3 < x.minFac^13
    let F (t : ℕ) := (t+5)/6 + (t+1)/6
    let E := fun p : ℕ => if (n+1)^3 < p^13 then
       ∑ j ∈ Icc 2 8, (F ((n^2+2*n)/p^j) - F (n^2/p^j)) else 0
    let Y := ((n.primesLE ×ˢ n.primesLE).filter fun a =>
      a.1 < a.2 ∧ (a.1*a.2)^7 ≤ n^6).image fun a => a.1*a.2
    let c := fun y : ℕ => min ((n+1)^2*y) ((n+1)^14 / y^14)
    (∏ p ∈ n.primesLE, (n+1)^(7*E p)) ≤
      (∏ p ∈ n.primesLE, p^(7*E p)) *
      (∏ y ∈ Y, c y ^ (s.filter (fun x => y ∣ x)).card)

theorem main : H1 → H2 → OMA.R_LegendreConjecture_legendre_conjecture_R2_H2_R1.H1 := by
  intro single pairs n hn he s b Y c
  let F (t : ℕ) := (t+5)/6 + (t+1)/6
  let E := fun p : ℕ => if (n+1)^3 < p^13 then
       ∑ j ∈ Icc 2 8, (F ((n^2+2*n)/p^j) - F (n^2/p^j)) else 0
  refine combine n _ _ _ (fun p => 14 * (s.filter fun x => p ∣ x).card)
    (fun p => 7 * E p) (fun p => 14 * b p) (single n hn he) (pairs n hn he) ?_
  intro p hp
  have h : b p ≤ (s.filter fun x => p ∣ x).card + E p :=
    repeated n hn p (Nat.mem_primesLE.mp hp).2
  omega

end OMA.R_LegendreConjecture_legendre_conjecture_R2_H2_R1_H1_R1
