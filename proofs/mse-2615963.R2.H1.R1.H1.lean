import OMAReductions.R_mse_2615963_R2_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mse_2615963_R2_H1_R1_H1

lemma jacobiSym_prod_left (s : Finset ℕ) (b : ℕ) :
    jacobiSym ((∏ y ∈ s, y : ℕ) : ℤ) b = ∏ y ∈ s, jacobiSym (y : ℤ) b := by
  induction s using Finset.cons_induction with
  | empty => simp [jacobiSym.one_left]
  | cons a s ha ih =>
    rw [Finset.prod_cons, Finset.prod_cons, Nat.cast_mul, jacobiSym.mul_left, ih]

lemma prod_jacobiSym_offDiag (s : Finset ℕ)
    (hodd_s : ∀ x ∈ s, Odd x)
    (hcop : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → Nat.Coprime x y) :
    ∏ x ∈ s, ∏ y ∈ s.erase x, jacobiSym (y : ℤ) x =
      (-1 : ℤ) ^ ((s.filter (fun p => p % 4 = 3)).card.choose 2) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    have ha_odd : Odd a := hodd_s a (Finset.mem_cons_self a s)
    have hs_odd : ∀ x ∈ s, Odd x := fun x hx => hodd_s x (Finset.mem_cons_of_mem hx)
    have hs_cop : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → Nat.Coprime x y :=
      fun x hx y hy hxy => hcop x (Finset.mem_cons_of_mem hx) y (Finset.mem_cons_of_mem hy) hxy
    have hih := ih hs_odd hs_cop
    rw [Finset.prod_cons]
    have herase_a : (Finset.cons a s ha).erase a = s := by
      ext y
      simp only [Finset.mem_erase, Finset.mem_cons]
      constructor
      · rintro ⟨hne, rfl | hy⟩
        · exact absurd rfl hne
        · exact hy
      · intro hy
        exact ⟨fun h => ha (h ▸ hy), Or.inr hy⟩
    rw [herase_a]
    have hinner : ∀ x ∈ s,
        ∏ y ∈ (Finset.cons a s ha).erase x, jacobiSym (y : ℤ) x =
          jacobiSym (a : ℤ) x * ∏ y ∈ s.erase x, jacobiSym (y : ℤ) x := by
      intro x hx
      have hne : a ≠ x := fun h => ha (h ▸ hx)
      have ha_not : a ∉ s.erase x := fun h => ha (Finset.mem_of_mem_erase h)
      have heq : (Finset.cons a s ha).erase x = Finset.cons a (s.erase x) ha_not := by
        ext y
        simp only [Finset.mem_erase, Finset.mem_cons]
        constructor
        · rintro ⟨hyx, rfl | hys⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hyx, hys⟩
        · rintro (rfl | ⟨hyx, hys⟩)
          · exact ⟨hne, Or.inl rfl⟩
          · exact ⟨hyx, Or.inr hys⟩
      rw [heq, Finset.prod_cons]
    rw [Finset.prod_congr rfl hinner, Finset.prod_mul_distrib, ← mul_assoc,
      ← Finset.prod_mul_distrib, hih]
    have hpair : ∀ y ∈ s,
        jacobiSym (y : ℤ) a * jacobiSym (a : ℤ) y = (-1 : ℤ) ^ (y / 2 * (a / 2)) := by
      intro y hy
      have hy_odd : Odd y := hs_odd y hy
      have hne : a ≠ y := fun h => ha (h ▸ hy)
      have hcop_ay : Nat.Coprime a y :=
        hcop a (Finset.mem_cons_self a s) y (Finset.mem_cons_of_mem hy) hne
      have hgcd : (a : ℤ).gcd y = 1 := by
        change Nat.gcd (a : ℤ).natAbs (y : ℤ).natAbs = 1
        simpa using hcop_ay.gcd_eq_one
      rw [jacobiSym.quadratic_reciprocity hy_odd ha_odd, mul_assoc, ← sq,
        jacobiSym.sq_one hgcd, mul_one]
    rw [Finset.prod_congr rfl hpair]
    have ha2 : a % 2 = 1 := Nat.odd_iff.mp ha_odd
    by_cases ha3 : a % 4 = 3
    · have hterm : ∀ y ∈ s,
          (-1 : ℤ) ^ (y / 2 * (a / 2)) = if y % 4 = 3 then (-1 : ℤ) else 1 := by
        intro y hy
        have hy2 : y % 2 = 1 := Nat.odd_iff.mp (hs_odd y hy)
        by_cases hy3 : y % 4 = 3
        · rw [if_pos hy3]
          have hy_div : (y / 2) % 2 = 1 := by omega
          have ha_div : (a / 2) % 2 = 1 := by omega
          have hodd_prod : Odd (y / 2 * (a / 2)) := by
            rw [Nat.odd_iff, Nat.mul_mod, hy_div, ha_div]
          exact hodd_prod.neg_one_pow
        · rw [if_neg hy3]
          have hy_div : (y / 2) % 2 = 0 := by omega
          have heven_prod : Even (y / 2 * (a / 2)) := by
            rw [Nat.even_iff, Nat.mul_mod, hy_div, zero_mul, Nat.zero_mod]
          exact heven_prod.neg_one_pow
      rw [Finset.prod_congr rfl hterm, Finset.prod_ite, Finset.prod_const,
        Finset.prod_const_one, mul_one, ← pow_add]
      have hfilt : ((Finset.cons a s ha).filter (fun p => p % 4 = 3)).card =
          (s.filter (fun p => p % 4 = 3)).card + 1 := by
        rw [Finset.filter_cons, if_pos ha3, Finset.card_cons]
      rw [hfilt, Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    · have hterm : ∀ y ∈ s, (-1 : ℤ) ^ (y / 2 * (a / 2)) = 1 := by
        intro y _
        have ha_div : (a / 2) % 2 = 0 := by omega
        have heven_prod : Even (y / 2 * (a / 2)) := by
          rw [Nat.even_iff, Nat.mul_mod, ha_div, mul_zero, Nat.zero_mod]
        exact heven_prod.neg_one_pow
      rw [Finset.prod_congr rfl hterm, Finset.prod_const_one, one_mul]
      have hfilt : ((Finset.cons a s ha).filter (fun p => p % 4 = 3)).card =
          (s.filter (fun p => p % 4 = 3)).card := by
        rw [Finset.filter_cons, if_neg ha3]
      rw [hfilt]

end OMA.P_mse_2615963_R2_H1_R1_H1

theorem OMA.solution : OMA.R_mse_2615963_R2_H1_R1.H1 := by
  intro n hn hodd hsqf hgiuga
  have hn0 : n ≠ 0 := by omega
  have hn2 : n % 2 = 1 := Nat.odd_iff.mp hodd
  have hodd_pf : ∀ p ∈ n.primeFactors, Odd p := by
    intro p hp
    have hmul : n / p * p = n := Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactors hp)
    have : (n / p * p) % 2 = 1 := hmul.symm ▸ hn2
    rcases Nat.mod_two_eq_zero_or_one p with h0 | h1
    · rw [Nat.mul_mod, h0, mul_zero, Nat.zero_mod] at this
      omega
    · exact Nat.odd_iff.mpr h1
  have hcop_pf : ∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, p ≠ q → Nat.Coprime p q := by
    intro p hp q hq hpq
    exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).mpr hpq
  have hprod_eq := OMA.P_mse_2615963_R2_H1_R1_H1.prod_jacobiSym_offDiag
    n.primeFactors hodd_pf hcop_pf
  have hprod_n : ∏ p ∈ n.primeFactors, p = n := Nat.prod_primeFactors_of_squarefree hsqf
  have hlhs : ∏ p ∈ n.primeFactors, ∏ q ∈ n.primeFactors.erase p, jacobiSym (q : ℤ) p = 1 := by
    refine Finset.prod_eq_one fun p hp => ?_
    rw [← OMA.P_mse_2615963_R2_H1_R1_H1.jacobiSym_prod_left]
    have herase_prod : ∏ q ∈ n.primeFactors.erase p, q = n / p := by
      have hpmul : p * ∏ q ∈ n.primeFactors.erase p, q = n := by
        rw [Finset.mul_prod_erase n.primeFactors (fun q => q) hp]
        exact hprod_n
      have hp0 : 0 < p := (Nat.prime_of_mem_primeFactors hp).pos
      exact Nat.eq_div_of_mul_eq_right hp0.ne' hpmul
    rw [herase_prod]
    have hp_dvd_sub : p ∣ (n / p - 1) := hgiuga p hp
    have hdiv_pos : 1 ≤ n / p := by
      have hp_le : p ≤ n := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)
      exact Nat.div_pos hp_le (Nat.prime_of_mem_primeFactors hp).pos
    have hmod_nat : (n / p) % p = 1 % p := by
      obtain ⟨c, hc⟩ := hp_dvd_sub
      have hnp : n / p = p * c + 1 := by omega
      rw [hnp, Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod]
    have hmod_int : ((n / p : ℕ) : ℤ) % (p : ℕ) = (1 : ℤ) % (p : ℕ) := by
      exact_mod_cast hmod_nat
    rw [jacobiSym.mod_left' hmod_int, jacobiSym.one_left]
  rw [hlhs] at hprod_eq
  set r3 := (n.primeFactors.filter (fun p => p % 4 = 3)).card
  have heven_choose : Even (r3.choose 2) := by
    by_contra hnot
    have hodd_c : Odd (r3.choose 2) := Nat.not_even_iff_odd.mp hnot
    rw [hodd_c.neg_one_pow] at hprod_eq
    omega
  rw [Nat.choose_two_right, Nat.even_iff] at heven_choose
  have hcase : r3 % 4 = 0 ∨ r3 % 4 = 1 ∨ r3 % 4 = 2 ∨ r3 % 4 = 3 := by omega
  rcases hcase with h0 | h1 | h2 | h3
  · exact Or.inl h0
  · exact Or.inr h1
  · exfalso
    set q := r3 / 4
    have hq : r3 = 4 * q + 2 := by omega
    have hq1 : r3 - 1 = 4 * q + 1 := by omega
    have hmul : r3 * (r3 - 1) = 2 * ((2 * q + 1) * (4 * q + 1)) := by
      rw [hq1, hq]
      ring
    have hdiv : r3 * (r3 - 1) / 2 = (2 * q + 1) * (4 * q + 1) := by
      rw [hmul, Nat.mul_div_cancel_left _ (by omega)]
    have h1' : (2 * q + 1) % 2 = 1 := by omega
    have h2' : (4 * q + 1) % 2 = 1 := by omega
    rw [hdiv, Nat.mul_mod, h1', h2'] at heven_choose
    omega
  · exfalso
    set q := r3 / 4
    have hq : r3 = 4 * q + 3 := by omega
    have hq1 : r3 - 1 = 4 * q + 2 := by omega
    have hmul : r3 * (r3 - 1) = 2 * ((4 * q + 3) * (2 * q + 1)) := by
      rw [hq1, hq]
      ring
    have hdiv : r3 * (r3 - 1) / 2 = (4 * q + 3) * (2 * q + 1) := by
      rw [hmul, Nat.mul_div_cancel_left _ (by omega)]
    have h1' : (4 * q + 3) % 2 = 1 := by omega
    have h2' : (2 * q + 1) % 2 = 1 := by omega
    rw [hdiv, Nat.mul_mod, h1', h2'] at heven_choose
    omega
