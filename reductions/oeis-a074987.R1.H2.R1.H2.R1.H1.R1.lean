import OMAReductions.R_oeis_a074987_R1_H2_R1_H2_R1

-- Credit: @kimihiro64
-- Uses: @MBimrose, merged R1 (and parallel R3, for the 79 and 547 absent-prime swaps).
-- Mathematical source: Kevin Ford, The distribution of totients, section 7.3,
-- Lemma 7.2 of https://www.ford126.web.illinois.edu/wwwpapers/totients.pdf .
-- Here the hypothesized exclusion concerns only mates m <= 2*n.
-- The block and its reverse exchange are both verified inside that cutoff.

namespace TotientBlockAudit

private theorem mul_exact_if_support (c d : ℕ) (H : ∀ p : ℕ, p.Prime → p ∣ d → p ∣ c) :
    (c*d).totient = d*c.totient := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    rcases eq_or_ne d 0 with rfl | hd
    · simp
    rcases eq_or_ne d 1 with rfl | h1
    · simp
    obtain ⟨p,hp,k,rfl⟩ := Nat.exists_prime_and_dvd h1
    have hpos : 0 < k := by
      by_contra h
      have : k = 0 := by omega
      simp [this] at hd
    have hk : k < p*k := by
      simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hpos
    have hc := H p hp (dvd_mul_right p k)
    rw [show c*(p*k) = p*(c*k) by ring,
      Nat.totient_mul_of_prime_of_dvd hp (dvd_mul_of_dvd_left hc k), ih k hk]
    · ring
    · intro q hq hqd
      exact H q hq (dvd_mul_of_dvd_right hqd p)

/-- The support-preserving Carmichael--Klee substitution is local in the ratio m/n. -/
theorem force_block {n b d q : ℕ} (hn : 0 < n) (hq : q.Prime)
    (hnd : n = b*d) (hφ : n.totient = (q-1)*b.totient)
    (hsize : q ≤ 2*d)
    (hret : ∀ p : ℕ, p.Prime → p ∣ q-1 → p ∣ n)
    (no : ¬ ∃ m : ℕ, m ≠ n ∧ m ≤ 2*n ∧ m.totient = n.totient) : q^2 ∣ n := by
  have qtwo := hq.two_le
  by_contra hs
  apply no
  by_cases hqn : q ∣ n
  · obtain ⟨c,hc⟩ := hqn
    have hcpos : 0 < c := by
      by_contra h
      have hc0 : c = 0 := by omega
      simp [hc0] at hc
      omega
    have hqc : ¬q ∣ c := by
      rintro ⟨k,hk⟩
      exact hs ⟨k, by rw [hc,hk,pow_two,mul_assoc]⟩
    have hsup : ∀ p : ℕ, p.Prime → p ∣ q-1 → p ∣ c := by
      intro p hp hpd
      have plt : p < q := by have := Nat.le_of_dvd (by omega : 0 < q-1) hpd; omega
      have hcop : p.Coprime q := by
        apply Nat.Coprime.symm
        apply hq.coprime_iff_not_dvd.mpr
        intro hd
        exact (not_lt_of_ge (Nat.le_of_dvd hp.pos hd)) plt
      exact hcop.dvd_of_dvd_mul_left (hc ▸ hret p hp hpd)
    have hlt : c*(q-1) < n := by
      rw [hc,mul_comm q]
      exact Nat.mul_lt_mul_of_pos_left (by omega) hcpos
    refine ⟨c*(q-1), hlt.ne, by omega, ?_⟩
    rw [mul_exact_if_support c (q-1) hsup,hc,Nat.totient_mul_of_prime_of_not_dvd hq hqc]
  · have hqb : ¬q ∣ b := fun hb => hqn (hnd.symm ▸ dvd_mul_of_dvd_left hb d)
    have hne : q*b ≠ n := fun he => hqn ⟨b, he.symm⟩
    refine ⟨q*b, hne, ?_, ?_⟩
    · calc q*b ≤ (2*d)*b := Nat.mul_le_mul_right b hsize
           _ = 2*(b*d) := by ring
           _ = 2*n := by rw [← hnd]
    · rw [Nat.totient_mul_of_prime_of_not_dvd hq hqb, hφ]

theorem force_at_nine {n k c : ℕ} (hn : 0 < n) (hk : 0 < k)
    (heq : n = (2*k*c)*9) (h3 : ¬3 ∣ 2*k*c)
    (hc : ∀ p : ℕ, p.Prime → p ∣ 2*k → p ∣ c)
    (hq : (12*k+1).Prime)
    (no : ¬ ∃ m : ℕ, m ≠ n ∧ m ≤ 2*n ∧ m.totient = n.totient) : (12*k+1)^2 ∣ n := by
  have hr : (12*k+1)-1=12*k := by omega
  have hcop : (2*k*c).Coprime 9 := by
    have hdr := (Nat.prime_three.coprime_iff_not_dvd.mpr h3).symm
    simpa using Nat.Coprime.pow_right 2 hdr
  have hsub : n.totient = ((12*k+1)-1)*c.totient := by
    rw [heq,Nat.totient_mul hcop,hr,show 2*k*c = c*(2*k) by ring,
      mul_exact_if_support c (2*k) hc, show Nat.totient 9 = 6 by decide]
    ring
  apply force_block hn hq (d := 18*k) (b := c) (by rw [heq]; ring) hsub (by omega) ?_ no
  intro p hp hd
  rw [hr,show 12*k=6*(2*k) by ring] at hd
  rw [heq]
  rcases hp.dvd_mul.mp hd with h6 | h2k
  · rcases hp.dvd_mul.mp (show p ∣ 2*3 from h6) with h2 | h3p
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h2 k) c) 9
    · exact dvd_mul_of_dvd_right (h3p.trans (by decide : 3 ∣ (9:ℕ))) _
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h2k c) 9


theorem force_scaled {n k a : ℕ} (hn : 0 < n) (hk : 0 < k)
    (hd : 36*k*a ∣ n) (h3 : ¬27 ∣ n)
    (hka : ∀ p : ℕ, p.Prime → p ∣ k → p ∣ a)
    (hq : (12*k+1).Prime)
    (no : ¬ ∃ m : ℕ, m ≠ n ∧ m ≤ 2*n ∧ m.totient = n.totient) : (12*k+1)^2 ∣ n := by
  obtain ⟨b,hb⟩ := hd
  let c := 2*a*b
  have heq : n = (2*k*c)*9 := by rw [hb]; dsimp [c]; ring
  have h3c : ¬3 ∣ 2*k*c := by
    rintro ⟨e,he⟩
    exact h3 ⟨e, by rw [heq,he]; ring⟩
  apply force_at_nine hn hk heq h3c ?_ hq no
  intro p hp hpd
  rcases hp.dvd_mul.mp hpd with h2 | hpd
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h2 a) b
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hka p hp hpd) 2) b

theorem force_157 {n : ℕ} (hn : 0 < n) (hd : 36*13^2 ∣ n) (h3 : ¬27 ∣ n)
    (no : ¬ ∃ m : ℕ, m ≠ n ∧ m ≤ 2*n ∧ m.totient = n.totient) : 157^2 ∣ n := by
  exact force_scaled (k := 13) (a := 13) hn (by decide) hd h3 (fun _ _ hp => hp) (by decide) no

theorem force_2029 {n : ℕ} (hn : 0 < n) (hd : 36*13^3 ∣ n) (h3 : ¬27 ∣ n)
    (no : ¬ ∃ m : ℕ, m ≠ n ∧ m ≤ 2*n ∧ m.totient = n.totient) : 2029^2 ∣ n := by
  have hka : ∀ p : ℕ, p.Prime → p ∣ 13^2 → p ∣ 13 := by
    intro p hp hpd
    exact hp.dvd_of_dvd_pow hpd
  exact force_scaled (k := 13^2) (a := 13) hn (by decide) hd h3 hka (by norm_num) no


end TotientBlockAudit
namespace OMA.R_oeis_a074987_R1_H2_R1_H2_R1_H1_R1

/-- Exact 13-adic valuation two, after the forced block substitutions. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → 1806^2 ∣ n → ¬8 ∣ n →
  (∀ p ∈ ([5, 13, 17, 19, 29, 37, 73, 97, 109, 113, 127, 163, 173, 193, 197, 257] : List ℕ),
    p ∣ n → p^2 ∣ n) → ¬27 ∣ n → 13 ∣ n →
  ¬13^3 ∣ n → 157^2 ∣ n → (∀ k a : ℕ, 0 < k → 36*k*a ∣ n →
    (∀ p : ℕ, p.Prime → p ∣ k → p ∣ a) → (12*k+1).Prime → (12*k+1)^2 ∣ n) →
  ∃ m : ℕ, m ≠ n ∧ m ≤ 2*n ∧ m.totient = n.totient

/-- Higher 13-adic valuation, with the additional forced square 2029^2. -/
def H2 : Prop := ∀ n : ℕ, 0 < n → 1806^2 ∣ n → ¬8 ∣ n →
  (∀ p ∈ ([5, 13, 17, 19, 29, 37, 73, 97, 109, 113, 127, 163, 173, 193, 197, 257] : List ℕ),
    p ∣ n → p^2 ∣ n) → ¬27 ∣ n → 13 ∣ n →
  13^3 ∣ n → 157^2 ∣ n → 2029^2 ∣ n → (∀ k a : ℕ, 0 < k → 36*k*a ∣ n →
    (∀ p : ℕ, p.Prime → p ∣ k → p ∣ a) → (12*k+1).Prime → (12*k+1)^2 ∣ n) →
  ∃ m : ℕ, m ≠ n ∧ m ≤ 2*n ∧ m.totient = n.totient

theorem main : H1 → H2 → OMA.R_oeis_a074987_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 n hn hb h8 hsq h27 h13
  by_contra hh
  have h36 : 36 ∣ n := (by decide : (36:ℕ) ∣ 1806^2).trans hb
  have h13sq : 13^2 ∣ n := hsq 13 (by decide) h13
  have h157 := TotientBlockAudit.force_157 hn
    ((by decide : Nat.Coprime 36 (13^2)).mul_dvd_of_dvd_of_dvd h36 h13sq) h27 hh
  have hc : ∀ k a : ℕ, 0 < k → 36*k*a ∣ n →
      (∀ p : ℕ, p.Prime → p ∣ k → p ∣ a) → (12*k+1).Prime → (12*k+1)^2 ∣ n := by
    intro k a hk hd hsup hp
    exact TotientBlockAudit.force_scaled hn hk hd h27 hsup hp hh
  by_cases hv : 13^3 ∣ n
  · have h2029 := TotientBlockAudit.force_2029 hn
      ((by decide : Nat.Coprime 36 (13^3)).mul_dvd_of_dvd_of_dvd h36 hv) h27 hh
    exact hh (h2 n hn hb h8 hsq h27 h13 hv h157 h2029 hc)
  · exact hh (h1 n hn hb h8 hsq h27 h13 hv h157 hc)

end OMA.R_oeis_a074987_R1_H2_R1_H2_R1_H1_R1
