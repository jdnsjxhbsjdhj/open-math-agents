import OMAReductions.R_PartitionParity_ono_swaminathan_quadratic_R1

/-!
# Reduction of PartitionParity.ono_swaminathan.quadratic.R1.H2 via Ono-Swaminathan §4.2

Following Section 4.2 of K. Ono and A. Swaminathan, *Parity of the partition function in quadratic
progressions* (arXiv:2509.09553v4), let
  E(z) = ((E_2(z) - 3 E_2(3 z)) - 2 (E_2(z) - 2 E_2(2 z))) / 24 ∈ M_2(Γ_0(6))
whose n-th Fourier coefficient is
  σ_1(n) - 4 σ_1(n / 2) + 3 σ_1(n / 3) (with non-integral terms interpreted as 0),
and for square-free D, let E_D(z) = ∑_{δ ∣ D} E(δ z) ∈ M_2(Γ_0(6 D)).

This file proves unconditionally in Lean:
1. Equation (4.2): modulo 2, the n-th coefficient of E(z) equals the number of divisors
   m ∣ n coprime to 6 (via a direct bijection splitting odd divisors of n into those
   coprime to 3 and 3 times odd divisors of n / 3).
2. Equation (4.4): for square-free D, modulo 2, the n-th coefficient of E_D(z) equals
   the number of divisors m ∣ n with (m, 6) = 1 and (n / m, D) = 1.
3. Equation (4.5): if p((D m^2 + 1) / 24) were odd for every m coprime to 6, then the
   mod-2 Lambert series F_D(q) would agree coefficient-by-coefficient with E_D(q) for all n ≥ 1.
4. The m = 1 elimination: whenever p((D + 1) / 24) is even, m = 1 immediately witnesses
   the required even value.
5. The elliptic-point obstruction for Γ_0(6 D): -1 is not a square and x^2 + x + 1 has no
   root in ZMod (6 * D) (corresponding to no elliptic points of order 2 or 3).

The remaining non-equality between the mod-2 Lambert series F_D and the Eisenstein series E_D
for D > 1 square-free, D ≡ 23 (mod 24), with p((D + 1) / 24) odd is split into:
- H1: prime D, where E_D(z) = E(z) + E(D z) is a two-term sum and (n / m, D) = 1 is ¬ D ∣ n / m.
- H2: composite square-free D, where E_D(z) = ∑_{δ ∣ D} E(δ z).
-/

namespace OMA.R_PartitionParity_ono_swaminathan_quadratic_R1_H2_R1

open Finset Nat

private theorem sigma1_mod_two (n : ℕ) :
    ((∑ d ∈ n.divisors, (d : ℤ) : ℤ) : ZMod 2) =
      ∑ d ∈ n.divisors, if d % 2 = 1 then (1 : ZMod 2) else 0 := by
  push_cast
  refine Finset.sum_congr rfl fun d _ => ?_
  have hd : d % 2 = 0 ∨ d % 2 = 1 := by omega
  rcases hd with h0 | h1
  · simp [h0, (ZMod.natCast_eq_zero_iff d 2).mpr (Nat.dvd_of_mod_eq_zero h0)]
  · rw [if_pos h1, ← Nat.div_add_mod d 2, h1]
    push_cast
    have h2 : (2 : ZMod 2) = 0 := by decide
    simp [h2]

private theorem two_add_self_zmod2 (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> decide

private theorem e_coeff_mod_two (n : ℕ) (hn : 0 < n) :
    (((∑ d ∈ n.divisors, (d : ℤ))
      - 4 * (if 2 ∣ n then ∑ d ∈ (n / 2).divisors, (d : ℤ) else 0)
      + 3 * (if 3 ∣ n then ∑ d ∈ (n / 3).divisors, (d : ℤ) else 0) : ℤ) : ZMod 2) =
      ∑ m ∈ n.divisors, if m.Coprime 6 then (1 : ZMod 2) else 0 := by
  have h4 : (4 : ZMod 2) = 0 := by decide
  have h3 : (3 : ZMod 2) = 1 := by decide
  have hcast :
      (((∑ d ∈ n.divisors, (d : ℤ))
        - 4 * (if 2 ∣ n then ∑ d ∈ (n / 2).divisors, (d : ℤ) else 0)
        + 3 * (if 3 ∣ n then ∑ d ∈ (n / 3).divisors, (d : ℤ) else 0) : ℤ) : ZMod 2) =
      ((∑ d ∈ n.divisors, (d : ℤ) : ℤ) : ZMod 2) +
        (if 3 ∣ n then ((∑ d ∈ (n / 3).divisors, (d : ℤ) : ℤ) : ZMod 2) else 0) := by
    split_ifs <;> push_cast <;> simp [h4, h3]
  rw [hcast, sigma1_mod_two n]
  have hsplit :
      (∑ d ∈ n.divisors, if d % 2 = 1 then (1 : ZMod 2) else 0) =
        (∑ d ∈ n.divisors, if d.Coprime 6 then (1 : ZMod 2) else 0) +
          (∑ d ∈ n.divisors, if d % 2 = 1 ∧ 3 ∣ d then (1 : ZMod 2) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    have hcop : d.Coprime 6 ↔ d % 2 = 1 ∧ ¬ 3 ∣ d := by
      rw [show (6 : ℕ) = 2 * 3 from rfl, Nat.coprime_mul_iff_right]
      constructor
      · rintro ⟨h2, h3⟩
        refine ⟨?_, ?_⟩
        · have := (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 2)).mp h2.symm
          omega
        · exact (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mp h3.symm
      · rintro ⟨h2, h3⟩
        refine ⟨((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 2)).mpr (by omega)).symm,
          ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr h3).symm⟩
    by_cases h2 : d % 2 = 1 <;> by_cases h3' : 3 ∣ d <;> simp [hcop, h2, h3']
  rw [hsplit]
  have hbij :
      (∑ d ∈ n.divisors, if d % 2 = 1 ∧ 3 ∣ d then (1 : ZMod 2) else 0) =
        if 3 ∣ n then ((∑ d ∈ (n / 3).divisors, (d : ℤ) : ℤ) : ZMod 2) else 0 := by
    by_cases h3n : 3 ∣ n
    · rw [if_pos h3n, sigma1_mod_two (n / 3)]
      have hL :
          (∑ d ∈ n.divisors, if d % 2 = 1 ∧ 3 ∣ d then (1 : ZMod 2) else 0) =
            ∑ d ∈ n.divisors.filter (fun d => d % 2 = 1 ∧ 3 ∣ d), (1 : ZMod 2) := by
        rw [Finset.sum_filter]
      have hR :
          (∑ d ∈ (n / 3).divisors, if d % 2 = 1 then (1 : ZMod 2) else 0) =
            ∑ d ∈ (n / 3).divisors.filter (fun d => d % 2 = 1), (1 : ZMod 2) := by
        rw [Finset.sum_filter]
      rw [hL, hR]
      refine Finset.sum_nbij (fun d => d / 3) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro d hd
        rw [Finset.mem_filter, Nat.mem_divisors] at hd ⊢
        obtain ⟨⟨hdn, _⟩, hodd, hd3⟩ := hd
        have hn3_ne : n / 3 ≠ 0 := by
          have : 3 ≤ n := Nat.le_of_dvd hn h3n
          omega
        refine ⟨⟨?_, hn3_ne⟩, by omega⟩
        obtain ⟨q, hq⟩ := hd3
        obtain ⟨r, hr⟩ := hdn
        refine ⟨r, ?_⟩
        have h1 : d / 3 = q := by omega
        rw [h1]
        have : 3 * (n / 3) = n := Nat.mul_div_cancel' h3n
        nlinarith
      · intro d₁ hd₁ d₂ hd₂ heq
        rw [Finset.mem_coe, Finset.mem_filter] at hd₁ hd₂
        dsimp only at heq
        have h1 : 3 * (d₁ / 3) = d₁ := Nat.mul_div_cancel' hd₁.2.2
        have h2 : 3 * (d₂ / 3) = d₂ := Nat.mul_div_cancel' hd₂.2.2
        omega
      · intro k hk
        rw [Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors] at hk
        obtain ⟨⟨hkn, _⟩, hkodd⟩ := hk
        refine ⟨3 * k, ?_, by dsimp only; omega⟩
        rw [Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors]
        refine ⟨⟨?_, hn.ne'⟩, by omega, ⟨k, rfl⟩⟩
        obtain ⟨r, hr⟩ := hkn
        refine ⟨r, ?_⟩
        have : 3 * (n / 3) = n := Nat.mul_div_cancel' h3n
        nlinarith
    · rw [if_neg h3n]
      refine Finset.sum_eq_zero fun d hd => ?_
      rw [if_neg]
      rintro ⟨_, hd3⟩
      exact h3n (hd3.trans (Nat.dvd_of_mem_divisors hd))
  rw [hbij, add_assoc, two_add_self_zmod2, add_zero]

private theorem squarefree_divisors_card_mod_two (g : ℕ) (hg : Squarefree g) :
    ((g.divisors.card : ℕ) : ZMod 2) = if g = 1 then 1 else 0 := by
  by_cases h1 : g = 1
  · simp [h1]
  · rw [if_neg h1]
    obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd h1
    have hq_ndvd : ¬ p ∣ g / p := by
      intro hd
      have : p * p ∣ g := by
        obtain ⟨k, hk⟩ := hd
        refine ⟨k, ?_⟩
        have hmul : p * (g / p) = g := Nat.mul_div_cancel' hpg
        rw [hk] at hmul
        linarith
      exact hp.not_isUnit (hg p this)
    have hcop : Nat.Coprime p (g / p) :=
      (Nat.Prime.coprime_iff_not_dvd hp).mpr hq_ndvd
    have hcard : g.divisors.card = p.divisors.card * (g / p).divisors.card := by
      conv_lhs => rw [← Nat.mul_div_cancel' hpg]
      exact hcop.card_divisors_mul
    have hpcard : p.divisors.card = 2 := by
      rw [hp.divisors]
      simp [hp.ne_one.symm]
    rw [hcard, hpcard]
    push_cast
    simp [show (2 : ZMod 2) = 0 by decide]

private theorem ed_coeff_mod_two (D n : ℕ) (hD : Squarefree D) (hn : 0 < n) :
    ((∑ δ ∈ D.divisors,
        if δ ∣ n then
          (∑ d ∈ (n / δ).divisors, (d : ℤ))
          - 4 * (if 2 ∣ (n / δ) then ∑ d ∈ ((n / δ) / 2).divisors, (d : ℤ) else 0)
          + 3 * (if 3 ∣ (n / δ) then ∑ d ∈ ((n / δ) / 3).divisors, (d : ℤ) else 0)
        else 0 : ℤ) : ZMod 2) =
      ∑ m ∈ n.divisors, if m.Coprime 6 ∧ (n / m).Coprime D then (1 : ZMod 2) else 0 := by
  rw [Int.cast_sum]
  have hterm :
      (∑ δ ∈ D.divisors,
        if δ ∣ n then
          (((∑ d ∈ (n / δ).divisors, (d : ℤ))
            - 4 * (if 2 ∣ (n / δ) then ∑ d ∈ ((n / δ) / 2).divisors, (d : ℤ) else 0)
            + 3 * (if 3 ∣ (n / δ) then ∑ d ∈ ((n / δ) / 3).divisors, (d : ℤ) else 0) : ℤ) : ZMod 2)
        else 0) =
      ∑ δ ∈ D.divisors,
        if δ ∣ n then
          ∑ m ∈ (n / δ).divisors, if m.Coprime 6 then (1 : ZMod 2) else 0
        else 0 := by
    refine Finset.sum_congr rfl fun δ hδ => ?_
    by_cases hδn : δ ∣ n
    · rw [if_pos hδn, if_pos hδn]
      have hδpos : 0 < δ := Nat.pos_of_mem_divisors hδ
      have hdivpos : 0 < n / δ := Nat.div_pos (Nat.le_of_dvd hn hδn) hδpos
      exact e_coeff_mod_two (n / δ) hdivpos
    · simp [hδn]
  rw [show (∑ δ ∈ D.divisors,
        ((if δ ∣ n then
          (∑ d ∈ (n / δ).divisors, (d : ℤ))
          - 4 * (if 2 ∣ (n / δ) then ∑ d ∈ ((n / δ) / 2).divisors, (d : ℤ) else 0)
          + 3 * (if 3 ∣ (n / δ) then ∑ d ∈ ((n / δ) / 3).divisors, (d : ℤ) else 0)
        else 0 : ℤ) : ZMod 2)) =
      ∑ δ ∈ D.divisors,
        if δ ∣ n then
          (((∑ d ∈ (n / δ).divisors, (d : ℤ))
            - 4 * (if 2 ∣ (n / δ) then ∑ d ∈ ((n / δ) / 2).divisors, (d : ℤ) else 0)
            + 3 * (if 3 ∣ (n / δ) then ∑ d ∈ ((n / δ) / 3).divisors, (d : ℤ) else 0) : ℤ) : ZMod 2)
        else 0 by
    refine Finset.sum_congr rfl fun δ _ => by split_ifs <;> simp]
  rw [hterm]
  have hinner :
      (∑ δ ∈ D.divisors,
        if δ ∣ n then
          ∑ m ∈ (n / δ).divisors, if m.Coprime 6 then (1 : ZMod 2) else 0
        else 0) =
      ∑ δ ∈ D.divisors,
        ∑ m ∈ n.divisors, if δ ∣ (n / m) ∧ m.Coprime 6 then (1 : ZMod 2) else 0 := by
    refine Finset.sum_congr rfl fun δ hδ => ?_
    have hδpos : 0 < δ := Nat.pos_of_mem_divisors hδ
    by_cases hδn : δ ∣ n
    · rw [if_pos hδn]
      symm
      rw [show (∑ m ∈ n.divisors, if δ ∣ n / m ∧ m.Coprime 6 then (1 : ZMod 2) else 0) =
          ∑ m ∈ n.divisors.filter (fun m => δ ∣ n / m), if m.Coprime 6 then (1 : ZMod 2) else 0 by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun m _ => by by_cases h1 : δ ∣ n / m <;> by_cases h2 : m.Coprime 6 <;> simp [h1, h2]]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext m
      simp only [Finset.mem_filter, Nat.mem_divisors, hn.ne', ne_eq]
      have hdiv_ne : n / δ ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hn hδn) hδpos).ne'
      simp only [hdiv_ne, not_false_eq_true, and_true]
      constructor
      · rintro ⟨hmn, hδqm⟩
        obtain ⟨k, hk⟩ := hδqm
        have hmul : m * (n / m) = n := Nat.mul_div_cancel' hmn
        rw [hk] at hmul
        refine ⟨k, ?_⟩
        have hδmul : δ * (n / δ) = n := Nat.mul_div_cancel' hδn
        have : δ * (m * k) = δ * (n / δ) := by linarith
        exact Nat.eq_of_mul_eq_mul_left hδpos this.symm
      · intro hmd
        obtain ⟨k, hk⟩ := hmd
        have hδmul : δ * (n / δ) = n := Nat.mul_div_cancel' hδn
        have hmn : m ∣ n := ⟨δ * k, by rw [← hδmul, hk]; ring⟩
        refine ⟨hmn, ?_⟩
        have hmpos : 0 < m := Nat.pos_of_dvd_of_pos hmn hn
        have hdiv : n / m = δ * k := Nat.div_eq_of_eq_mul_left hmpos (by rw [← hδmul, hk]; ring)
        rw [hdiv]
        exact ⟨k, rfl⟩
    · rw [if_neg hδn]
      symm
      refine Finset.sum_eq_zero fun m hm => ?_
      rw [if_neg]
      rintro ⟨hδqm, _⟩
      have hmn : m ∣ n := Nat.dvd_of_mem_divisors hm
      have hqm_dvd : n / m ∣ n := ⟨m, (Nat.div_mul_cancel hmn).symm⟩
      exact hδn (hδqm.trans hqm_dvd)
  rw [hinner, Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases hmc : m.Coprime 6
  · rw [show (∑ δ ∈ D.divisors, if δ ∣ n / m ∧ m.Coprime 6 then (1 : ZMod 2) else 0) =
        ∑ δ ∈ D.divisors, if δ ∣ n / m then (1 : ZMod 2) else 0 by
      refine Finset.sum_congr rfl fun δ _ => by
        by_cases hd : δ ∣ n / m
        · rw [if_pos ⟨hd, hmc⟩, if_pos hd]
        · rw [if_neg (fun h => hd h.1), if_neg hd]]
    rw [show (if m.Coprime 6 ∧ (n / m).Coprime D then (1 : ZMod 2) else 0) =
        if (n / m).Coprime D then (1 : ZMod 2) else 0 by
      by_cases hc : (n / m).Coprime D
      · rw [if_pos ⟨hmc, hc⟩, if_pos hc]
      · rw [if_neg (fun h => hc h.2), if_neg hc]]
    rw [show (∑ δ ∈ D.divisors, if δ ∣ n / m then (1 : ZMod 2) else 0) =
        ∑ δ ∈ (Nat.gcd D (n / m)).divisors, (1 : ZMod 2) by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext δ
      have hgcd_ne : Nat.gcd D (n / m) ≠ 0 := by
        intro h
        exact hD.ne_zero (Nat.eq_zero_of_gcd_eq_zero_left h)
      simp only [Finset.mem_filter, Nat.mem_divisors, hD.ne_zero, hgcd_ne, ne_eq, not_false_eq_true,
        and_true, Nat.dvd_gcd_iff]]
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    have hsf_g : Squarefree (Nat.gcd D (n / m)) := hD.squarefree_of_dvd (Nat.gcd_dvd_left D (n / m))
    rw [squarefree_divisors_card_mod_two _ hsf_g]
    simp [Nat.Coprime, Nat.gcd_comm]
  · rw [if_neg (fun h => hmc h.1)]
    refine Finset.sum_eq_zero fun δ _ => by
      rw [if_neg (fun h => hmc h.2)]

private theorem no_elliptic_order_two (D : ℕ) : ¬ ∃ x : ZMod (6 * D), x ^ 2 + 1 = 0 := by
  rintro ⟨x, hx⟩
  have h3 : 3 ∣ 6 * D := ⟨2 * D, by ring⟩
  let f : ZMod (6 * D) →+* ZMod 3 := ZMod.castHom h3 (ZMod 3)
  have h := congrArg f hx
  simp only [map_add, map_pow, map_one, map_zero] at h
  have hno : ∀ y : ZMod 3, y ^ 2 + 1 ≠ 0 := by decide
  exact hno (f x) h

private theorem no_elliptic_order_three (D : ℕ) : ¬ ∃ x : ZMod (6 * D), x ^ 2 + x + 1 = 0 := by
  rintro ⟨x, hx⟩
  have h2 : 2 ∣ 6 * D := ⟨3 * D, by ring⟩
  let f : ZMod (6 * D) →+* ZMod 2 := ZMod.castHom h2 (ZMod 2)
  have h := congrArg f hx
  simp only [map_add, map_pow, map_one, map_zero] at h
  have hno : ∀ y : ZMod 2, y ^ 2 + y + 1 ≠ 0 := by decide
  exact hno (f x) h

private theorem odd_to_zmod2 (a : ℕ) (h : ¬ Even a) : (a : ZMod 2) = 1 := by
  obtain ⟨k, hk⟩ := (Nat.even_or_odd a).resolve_left h
  rw [hk]
  push_cast
  simp [show (2 : ZMod 2) = 0 by decide]

/-- Prime D case of the Ono-Swaminathan §4.2 Lambert-vs-Eisenstein obstruction. -/
def H1 : Prop :=
  ∀ D : ℕ, D.Prime → D % 24 = 23 →
    Odd (Nat.partitionNumber ((D + 1) / 24)) →
    ∃ n : ℕ, 0 < n ∧
      (∑ m ∈ n.divisors,
        if m.Coprime 6 ∧ ¬ D ∣ (n / m) then
          (Nat.partitionNumber ((D * m ^ 2 + 1) / 24) : ZMod 2)
        else 0) ≠
      (((∑ d ∈ n.divisors, (d : ℤ))
        - 4 * (if 2 ∣ n then ∑ d ∈ (n / 2).divisors, (d : ℤ) else 0)
        + 3 * (if 3 ∣ n then ∑ d ∈ (n / 3).divisors, (d : ℤ) else 0)
        + if D ∣ n then
            (∑ d ∈ (n / D).divisors, (d : ℤ))
            - 4 * (if 2 ∣ (n / D) then ∑ d ∈ ((n / D) / 2).divisors, (d : ℤ) else 0)
            + 3 * (if 3 ∣ (n / D) then ∑ d ∈ ((n / D) / 3).divisors, (d : ℤ) else 0)
          else 0 : ℤ) : ZMod 2)

/-- Composite square-free D case of the Ono-Swaminathan §4.2 Lambert-vs-Eisenstein obstruction. -/
def H2 : Prop :=
  ∀ D : ℕ, 1 < D → Squarefree D → ¬ D.Prime → D % 24 = 23 →
    Odd (Nat.partitionNumber ((D + 1) / 24)) →
    ∃ n : ℕ, 0 < n ∧
      (∑ m ∈ n.divisors,
        if m.Coprime 6 ∧ (n / m).Coprime D then
          (Nat.partitionNumber ((D * m ^ 2 + 1) / 24) : ZMod 2)
        else 0) ≠
      ((∑ δ ∈ D.divisors,
        if δ ∣ n then
          (∑ d ∈ (n / δ).divisors, (d : ℤ))
          - 4 * (if 2 ∣ (n / δ) then ∑ d ∈ ((n / δ) / 2).divisors, (d : ℤ) else 0)
          + 3 * (if 3 ∣ (n / δ) then ∑ d ∈ ((n / δ) / 3).divisors, (d : ℤ) else 0)
        else 0 : ℤ) : ZMod 2)

theorem main : H1 → H2 → OMA.R_PartitionParity_ono_swaminathan_quadratic_R1.H2 := by
  intro h1 h2 D hD hsq h23
  rcases Nat.even_or_odd (Nat.partitionNumber ((D + 1) / 24)) with heven | hodd
  · exact ⟨1, by decide, by simpa using heven⟩
  · by_contra hall
    push Not at hall
    have hnot : ∀ m : ℕ, m.Coprime 6 → ¬ Even (Nat.partitionNumber ((D * m ^ 2 + 1) / 24)) := by
      intro m hm he
      exact hall m hm he
    by_cases hprime : D.Prime
    · obtain ⟨n, hn, hne⟩ := h1 D hprime h23 hodd
      apply hne
      have hED := ed_coeff_mod_two D n hsq hn
      rw [hprime.divisors] at hED
      have h1_dvd : (1 : ℕ) ∣ n := one_dvd n
      simp only [Finset.sum_pair hprime.ne_one.symm, h1_dvd, ite_true, Nat.div_one] at hED
      rw [show (∑ m ∈ n.divisors,
            if m.Coprime 6 ∧ ¬ D ∣ n / m then
              (Nat.partitionNumber ((D * m ^ 2 + 1) / 24) : ZMod 2)
            else 0) =
          ∑ m ∈ n.divisors,
            if m.Coprime 6 ∧ (n / m).Coprime D then (1 : ZMod 2) else 0 by
        refine Finset.sum_congr rfl fun m _ => ?_
        have hcop : (n / m).Coprime D ↔ ¬ D ∣ n / m :=
          Nat.coprime_comm.trans (Nat.Prime.coprime_iff_not_dvd hprime)
        simp only [hcop]
        split_ifs with hc
        · exact odd_to_zmod2 _ (hnot m hc.1)
        · rfl]
      exact hED.symm
    · obtain ⟨n, hn, hne⟩ := h2 D hD hsq hprime h23 hodd
      apply hne
      rw [show (∑ m ∈ n.divisors,
            if m.Coprime 6 ∧ (n / m).Coprime D then
              (Nat.partitionNumber ((D * m ^ 2 + 1) / 24) : ZMod 2)
            else 0) =
          ∑ m ∈ n.divisors,
            if m.Coprime 6 ∧ (n / m).Coprime D then (1 : ZMod 2) else 0 by
        refine Finset.sum_congr rfl fun m _ => ?_
        split_ifs with hc
        · exact odd_to_zmod2 _ (hnot m hc.1)
        · rfl]
      exact (ed_coeff_mod_two D n hsq hn).symm

end OMA.R_PartitionParity_ono_swaminathan_quadratic_R1_H2_R1
