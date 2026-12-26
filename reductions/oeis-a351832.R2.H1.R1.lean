import OMAReductions.R_oeis_a351832_R2

-- Reduction oeis-a351832.R2.H1.R1 of step oeis-a351832.R2.H1
-- Credit: @JuanARoig

namespace OMA.R_oeis_a351832_R2_H1_R1

open Finset Polynomial

-- S Z T removes small inert prime divisors. Divisibility by primes up to Z
-- is periodic modulo Z!, so the complete period gives a finite reference density.
-- Ask for at least nine tenths of that density at arbitrarily late cutoffs.
def H1 : Prop :=
  ∀ n c : ℕ, n%8 = 3 → c+n = (n+1)^6 →
    let f := fun t : ℕ => (32*t)^6 + c
    let S := fun Z T : ℕ => (range T).filter (fun t =>
      ∀ p ∈ (f t).primeFactors, p%4 = 3 → Z < p)
    ∀ L : ℕ, ∃ Z ≥ L,
      9 * (S Z (Nat.factorial Z)).card * Z^3 ≤
        10 * (S Z (Z^3)).card * Nat.factorial Z

-- Upper estimate on the first moment of distinct inert prime divisors
-- after sifting. The normalization is the complete-period count, not the
-- actual count of survivors. Neither estimate specifies a successful t.
def H2 : Prop :=
  ∀ n c : ℕ, n%8 = 3 → c+n = (n+1)^6 →
    let f := fun t : ℕ => (32*t)^6 + c
    let S := fun Z T : ℕ => (range T).filter (fun t =>
      ∀ p ∈ (f t).primeFactors, p%4 = 3 → Z < p)
    ∃ L : ℕ, ∀ Z ≥ L,
      5 * (∑ t ∈ S Z (Z^3), ((f t).primeFactors.filter (fun p => p%4 = 3)).card) *
        Nat.factorial Z < 9 * (S Z (Nat.factorial Z)).card * Z^3

-- A single distinct inert prime cannot have odd multiplicity in u ≡ 1 mod 4.
theorem inert_parity (u : ℕ) (hu : u%4 = 1)
    (h : (u.primeFactors.filter (fun p => p%4 = 3)).card < 2)
    (p : ℕ) (hp : p.Prime) (hp3 : p%4 = 3) : Even (padicValNat p u) := by
  by_cases hd : p ∣ u
  · have hu0 : u ≠ 0 := by omega
    let : Fact p.Prime := ⟨hp⟩
    obtain ⟨v,hv⟩ := (pow_padicValNat_dvd : p ^ padicValNat p u ∣ u)
    have hn : ¬ p ∣ v := by
      intro hdiv
      apply pow_succ_padicValNat_not_dvd (p := p) hu0
      rw [pow_succ]
      exact (Nat.mul_dvd_mul_left (p ^ padicValNat p u) hdiv).trans (dvd_of_eq hv.symm)
    have hvnorm : ∃ a b : ℕ, v = a^2 + b^2 := by
      apply Nat.eq_sq_add_sq_iff.mpr
      intro q hq hq3
      have hqu : q ∣ u := (Nat.dvd_of_mem_primeFactors hq).trans
        (by rw [hv]; exact dvd_mul_left _ _)
      have heq : p = q := Finset.card_le_one.mp (by omega :
          (u.primeFactors.filter (fun r => r%4 = 3)).card ≤ 1)
        p (mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,hd,hu0⟩,hp3⟩)
        q (mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq,hqu,hu0⟩,hq3⟩)
      exact False.elim (hn (heq.symm ▸ Nat.dvd_of_mem_primeFactors hq))
    by_contra he
    obtain ⟨k,hk⟩ := Nat.not_even_iff_odd.mp he
    have hm : p ^ padicValNat p u % 4 = 3 := by
      rw [hk, pow_succ, pow_mul, Nat.mul_mod, hp3]
      have hs : p^2 % 4 = 1 := by rw [sq,Nat.mul_mod,hp3]
      rw [Nat.pow_mod (p^2),hs,one_pow]
      decide
    have hv3 : v%4 = 3 := by
      have hprod : (p ^ padicValNat p u * v)%4 = 1 := hv ▸ hu
      rw [Nat.mul_mod,hm] at hprod
      omega
    obtain ⟨a,b,hab⟩ := hvnorm
    rw [hab,Nat.add_mod,Nat.pow_mod a,Nat.pow_mod b] at hv3
    have ha := Nat.mod_lt a (show 0 < 4 by decide)
    have hb := Nat.mod_lt b (show 0 < 4 by decide)
    interval_cases a%4 <;> interval_cases b%4 <;> norm_num at hv3
  · rw [padicValNat.eq_zero_of_not_dvd hd]
    exact ⟨0,rfl⟩

theorem first_moment (S : Finset ℕ) (g : ℕ → ℕ) (d : ℕ)
    (h : 5 * (∑ t ∈ S, g t) * d < 10 * S.card * d) :
    ∃ t ∈ S, g t < 2 := by
  by_contra! hall
  have hsum : S.card * 2 ≤ ∑ t ∈ S, g t := by
    simpa using (sum_le_sum hall : (∑ _t ∈ S, (2:ℕ)) ≤ ∑ t ∈ S, g t)
  apply h.not_ge
  calc
    _ = 5 * (S.card * 2) * d := by ring
    _ ≤ _ := Nat.mul_le_mul_right d (Nat.mul_le_mul_left 5 hsum)


theorem main : H1 → H2 → OMA.R_oeis_a351832_R2.H1 := by
  intro lower upper n c P hn hc hP _ hv _
  let f := fun t : ℕ => (32*t)^6 + c
  let S := fun Z T : ℕ => (range T).filter (fun t =>
    ∀ p ∈ (f t).primeFactors, p%4 = 3 → Z < p)
  obtain ⟨L,hL⟩ := upper n c hn hc
  obtain ⟨Z,hZ,hlo⟩ := lower n c hn hc L
  obtain ⟨t,_,ht⟩ := first_moment (S Z (Z^3))
    (fun t => ((f t).primeFactors.filter (fun p => p%4 = 3)).card)
    (Nat.factorial Z) ((hL Z hZ).trans_le hlo)
  have he : eval (t:ℚ) P = (f t:ℚ) := by
    rw [hP]
    simp [f]
  obtain ⟨u,hu,hu4⟩ := hv t
  have heq : f t = u := by exact_mod_cast he.symm.trans hu
  refine ⟨t,f t,he,?_⟩
  intro p hp hp3 _
  exact inert_parity (f t) (by rwa [heq]) ht p hp hp3

end OMA.R_oeis_a351832_R2_H1_R1
