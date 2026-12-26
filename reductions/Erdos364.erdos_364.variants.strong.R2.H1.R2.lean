import OMAReductions.R_Erdos364_erdos_364_variants_strong_R2

namespace OMA.R_Erdos364_erdos_364_variants_strong_R2_H1_R2

/-- The scale must supply every missing second copy of a prime. -/
def H1 : Prop :=
  ∀ g t R : ℕ, R ^ 2 ∣ g ^ 2 * t →
    (∀ p : ℕ, p.Prime → p ∣ t → p ∣ R) →
    (∏ p ∈ t.primeFactors, p) ∣ R ∧ (∏ p ∈ t.primeFactors.filter (fun p => ¬ p ^ 2 ∣ t), p) ∣ g

/-- Only finitely many primitive upper endpoints can violate the
constant-one estimate with the multiplicity-one correction. -/
def H2 : Prop :=
  ∀ e : ℕ, 0 < e →
    {z : ℕ | ∃ x : ℕ, 0 < x ∧ x < z ∧ x.Coprime z ∧
      (∏ p ∈ (x * z).primeFactors.filter (fun p => ¬ p ^ 2 ∣ (x * z)), p) * ((z - x) * (∏ p ∈ (x * z).primeFactors, p)) ^ (e + 1) < z ^ e}.Finite

theorem scale_divisibility : H1 := by
  intro g t R hd hs
  constructor
  · apply Finset.prod_primes_dvd
    · exact fun p hp => (Nat.mem_primeFactors.mp hp).1.prime
    · intro p hp
      obtain ⟨h, hpt, _⟩ := Nat.mem_primeFactors.mp hp
      exact hs p h hpt
  · apply Finset.prod_primes_dvd
    · exact fun p hp => (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1.prime
    · intro p hp
      obtain ⟨hm, hn⟩ := Finset.mem_filter.mp hp
      obtain ⟨h, hpt, _⟩ := Nat.mem_primeFactors.mp hm
      by_contra hng
      have hc : Nat.Coprime (p ^ 2) (g ^ 2) :=
        ((h.coprime_iff_not_dvd.mpr hng).pow_left 2).pow_right 2
      exact hn (hc.dvd_of_dvd_mul_left ((pow_dvd_pow_of_dvd (hs p h hpt) 2).trans hd))

theorem main : H1 → H2 → OMA.R_Erdos364_erdos_364_variants_strong_R2.H1 := by
  intro hscale hfin e he
  obtain ⟨B, hB⟩ := (hfin e he).bddAbove
  let A := B ^ e + 1
  refine ⟨A, ?_⟩
  intro m n R hm hmn hd hs
  let g := m.gcd n
  let x := m / g
  let z := n / g
  have hn : 0 < n := by omega
  have hg : 0 < g := Nat.gcd_pos_of_pos_left n hm
  have hx : g * x = m := Nat.mul_div_cancel' (Nat.gcd_dvd_left m n)
  have hz : g * z = n := Nat.mul_div_cancel' (Nat.gcd_dvd_right m n)
  have hx0 : 0 < x := Nat.div_pos (Nat.gcd_le_left n hm) hg
  have hxz : x < z := Nat.lt_of_mul_lt_mul_left (by rwa [hx, hz] : g * x < g * z)
  have hc : x.Coprime z := Nat.coprime_div_gcd_div_gcd hg
  have ht : g ^ 2 * (x * z) = m * n := by
    rw [← hx, ← hz]
    ring
  have hR : 0 < R := Nat.pos_of_dvd_of_pos
    (dvd_trans (dvd_pow_self R (by decide : 2 ≠ 0)) hd) (Nat.mul_pos hm hn)
  obtain ⟨hr, hu⟩ := hscale g (x * z) R (ht.symm ▸ hd)
    (fun p hp hpt => hs p hp (ht ▸ hpt.mul_left (g ^ 2)))
  have hrle := Nat.le_of_dvd hR hr
  have hule := Nat.le_of_dvd hg hu
  have hprim : z ^ e ≤ A * (g * ((z - x) * R) ^ (e + 1)) := by
    by_cases hb : (∏ p ∈ (x * z).primeFactors.filter (fun p => ¬ p ^ 2 ∣ (x * z)), p) * ((z - x) * (∏ p ∈ (x * z).primeFactors, p)) ^ (e + 1) < z ^ e
    · have hzB : z ≤ B := hB (show z ∈ {v : ℕ | ∃ u : ℕ, 0 < u ∧ u < v ∧ u.Coprime v ∧
          (∏ p ∈ (u * v).primeFactors.filter (fun p => ¬ p ^ 2 ∣ (u * v)), p) * ((v - u) * (∏ p ∈ (u * v).primeFactors, p)) ^ (e + 1) < v ^ e} from
          ⟨x, hx0, hxz, hc, hb⟩)
      have hgap := Nat.sub_pos_of_lt hxz
      exact le_trans (Nat.pow_le_pow_left hzB e)
        (le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ (by positivity)))
    · apply le_trans (le_of_not_gt hb)
      apply le_trans _ (Nat.le_mul_of_pos_left _ (show 0 < A by unfold A; omega))
      exact Nat.mul_le_mul hule (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hrle) _)
  have hgap : n - m = g * (z - x) := by rw [Nat.mul_sub, hz, hx]
  calc
    n ^ e = g ^ e * z ^ e := by rw [← mul_pow, hz]
    _ ≤ g ^ e * (A * (g * ((z - x) * R) ^ (e + 1))) := Nat.mul_le_mul_left _ hprim
    _ = A * ((n - m) * R) ^ (e + 1) := by
      rw [hgap, mul_assoc g (z - x), mul_pow g, pow_succ g]
      ring

end OMA.R_Erdos364_erdos_364_variants_strong_R2_H1_R2
