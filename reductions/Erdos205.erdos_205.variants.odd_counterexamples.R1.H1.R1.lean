import OMAReductions.R_Erdos205_erdos_205_variants_odd_counterexamples_R1

/-! Reduce the gcd bound to a finite covering by exponent classes and prove the CRT step. -/
namespace OMA.R_Erdos205_erdos_205_variants_odd_counterexamples_R1_H1_R1

open scoped ArithmeticFunction.Omega

/-- Open finite covering problem. Each odd prime pays for one freely chosen
class modulo a period of two. Restricting to distinct primes may lose
solutions that need repeated prime factors. -/
def H1 : Prop :=
  ∀ N : ℕ, ∃ (s : Finset ℕ) (d a : ℕ → ℕ),
    N ≤ ∏ p ∈ s, p ∧
    (∀ p ∈ s, Nat.Prime p ∧ Odd p ∧ 0 < d p ∧ 2 ^ d p ≡ 1 [MOD p]) ∧
    ∀ k : ℕ, 2 ^ k < 4 * (∏ p ∈ s, p) →
      Real.log (Real.log ((4 * (∏ p ∈ s, p) : ℕ) : ℝ)) ≤
        ((s.filter fun p => k % d p = a p).card : ℝ)

/-- Simultaneous interpolation of arbitrary local residues. -/
def H2 : Prop :=
  ∀ (s : Finset ℕ) (b : ℕ → ℕ), (∀ p ∈ s, Nat.Prime p) →
    ∃ r : ℕ, ∀ p ∈ s, r ≡ b p [MOD p]

theorem crt : H2 := by
  intro s b hp
  obtain ⟨r, hr⟩ := Nat.chineseRemainderOfFinset b (fun p => p) s
    (fun p h => (hp p h).ne_zero)
    (fun p h q g hne => (Nat.coprime_primes (hp p h) (hp q g)).mpr hne)
  exact ⟨r, hr⟩

lemma periodic (k d p : ℕ) (h : 2 ^ d ≡ 1 [MOD p]) :
    2 ^ k ≡ 2 ^ (k % d) [MOD p] := by
  have ht := (h.pow (k / d)).mul_left (2 ^ (k % d))
  rwa [← pow_mul, ← pow_add, Nat.mod_add_div, one_pow, mul_one] at ht

theorem main : H1 → H2 →
    OMA.R_Erdos205_erdos_205_variants_odd_counterexamples_R1.H1 := by
  intro cover combine N
  obtain ⟨s, d, a, hN, hs, hc⟩ := cover N
  obtain ⟨r, hr⟩ := combine s (fun p => 2 ^ a p) (fun p h => (hs p h).1)
  let M := ∏ p ∈ s, p
  have ho : Odd M := by
    change Odd (∏ p ∈ s, p)
    apply Finset.prod_induction _ Odd (fun _ _ hx hy => hx.mul hy) odd_one
    exact fun p h => (hs p h).2.1
  refine ⟨M, r, ho, hN, ?_⟩
  intro k hk
  let z := (r : ℤ) - 2 ^ k
  let g := Nat.gcd M z.natAbs
  have hg : g ≠ 0 := by
    exact Nat.ne_of_gt (Nat.gcd_pos_of_pos_left _ ho.pos)
  have sub : (s.filter fun p => k % d p = a p) ⊆ g.primeFactorsList.toFinset := by
    intro p hp
    obtain ⟨h, he⟩ := Finset.mem_filter.mp hp
    have ht := periodic k (d p) p (hs p h).2.2.2
    rw [he] at ht
    have hz : (p : ℤ) ∣ z := by
      simpa [z] using (ht.trans (hr p h).symm).dvd
    apply List.mem_toFinset.mpr
    apply (Nat.mem_primeFactorsList hg).mpr
    refine ⟨(hs p h).1, Nat.dvd_gcd (Finset.dvd_prod_of_mem (fun i => i) h) ?_⟩
    rw [← Int.dvd_natAbs, Int.natCast_dvd_natCast] at hz
    exact hz
  apply (hc k hk).trans
  change _ ≤ (Ω g : ℝ)
  rw [ArithmeticFunction.cardFactors_apply]
  exact Nat.cast_le.mpr ((Finset.card_le_card sub).trans (List.toFinset_card_le _))

end OMA.R_Erdos205_erdos_205_variants_odd_counterexamples_R1_H1_R1
