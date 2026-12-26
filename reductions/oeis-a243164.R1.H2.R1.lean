import OMAReductions.R_oeis_a243164_R1

/-!
For a prime modulus q whose half-order is prime, quadratic residuosity
and the single residue −1 determine whether a residue is primitive.
-/

namespace OMA.R_oeis_a243164_R1_H2_R1

/-- At a safe prime, primitive residues are the nonsquares other than minus one. -/
def H1 : Prop :=
  ∀ q r : ℕ, q.Prime → r.Prime → q = 2*r+1 → ∀ x : ZMod q,
    IsPrimitiveRoot x (q-1) ↔ ¬IsSquare x ∧ x ≠ -1

/-- At safe primes where two does not give the required residue, search for another prime multiplier. -/
def H2 : Prop :=
  ∀ n : ℕ, 2000 < n →
    let q := Nat.nth Nat.Prime (n-1)
    (q/2).Prime →
    (IsSquare (((2*n : ℕ) : ZMod q)) ∨ ((2*n : ℕ) : ZMod q) = -1) →
    ∃ p : ℕ, p.Prime ∧ p < n ∧
      ¬IsSquare (((p*n : ℕ) : ZMod q)) ∧ ((p*n : ℕ) : ZMod q) ≠ -1

/-- The remaining moduli have composite half-order. -/
def H3 : Prop :=
  ∀ n : ℕ, 2000 < n →
    let q := Nat.nth Nat.Prime (n-1)
    ¬(q/2).Prime →
    ∃ p : ℕ, p.Prime ∧ p < n ∧ IsPrimitiveRoot ((p*n : ℕ) : ZMod q) (q-1)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a243164_R1.H2 := by
  intro criterion safeRest other n hn
  let q := Nat.nth Nat.Prime (n-1)
  have hq : q.Prime := Nat.prime_nth_prime _
  change ∃ p : ℕ, p.Prime ∧ p < n ∧ IsPrimitiveRoot ((p*n : ℕ) : ZMod q) (q-1)
  by_cases hr : (q/2).Prime
  · have hq₂ : q ≠ 2 := by
      have lower := hr.two_le
      omega
    have odd : q % 2 = 1 := Nat.odd_iff.mp (hq.odd_of_ne_two hq₂)
    have hs : q = 2*(q/2)+1 := by omega
    by_cases h : IsSquare (((2*n : ℕ) : ZMod q)) ∨ ((2*n : ℕ) : ZMod q) = -1
    · obtain ⟨p,hp,hpn,hns,hne⟩ := safeRest n hn hr h
      exact ⟨p,hp,hpn,(criterion q (q/2) hq hr hs _).mpr ⟨hns,hne⟩⟩
    · exact ⟨2,Nat.prime_two,by omega,
        (criterion q (q/2) hq hr hs _).mpr
          ⟨fun hsq => h (Or.inl hsq), fun he => h (Or.inr he)⟩⟩
  · exact other n hn hr

end OMA.R_oeis_a243164_R1_H2_R1
