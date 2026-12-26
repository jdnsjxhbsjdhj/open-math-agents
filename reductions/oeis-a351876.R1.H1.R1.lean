import OMAReductions.R_oeis_a351876_R1

-- Reduction of the two-adic branch of the decimal digit-cube conjecture.
-- Credit: @KishanBagaria

namespace OMA.R_oeis_a351876_R1_H1_R1

open OMA.S_oeis_a351876

private theorem prime_bound (L : List ℕ) (digs : ∀ d∈L, 0<d ∧ d<10)
    (p : ℕ) (hp : p.Prime) (divides : p∣L.prod) : p<10 := by
  induction L with
  | nil => exact False.elim (hp.not_dvd_one divides)
  | cons d ds ih =>
    obtain hd | hds := hp.dvd_mul.mp (show p∣d*ds.prod from divides)
    · exact (Nat.le_of_dvd (digs d (by simp)).1 hd).trans_lt (digs d (by simp)).2
    · exact ih (fun k hk => digs k (by simp [hk])) hds

/-- A cube in this branch cannot have nonzero digit product 25 times a
power of ten. Equivalently, digits 3,6,7,9 are absent and the number of
fives exceeds the total two-adic digit valuation by exactly two in any
putative exception. -/
def H1 : Prop := ∀ a b e z : ℕ,
  ((Nat.digits 10 ((2^a*3^b*7^e)^3)).filter (fun d => d ≠ 0)).prod ≠ 25*10^z

/-- Classify the penultimate layer among all cubes of positive 7-smooth
integers. The known first-hit-nine cube is 25^3, up to trailing zeros. -/
def H2 : Prop := ∀ q : ℕ, 0 < q → (∀ p ∈ q.primeFactors, p < 10) →
  iterNonzeroDigitCube (q^3) 9=1 → iterNonzeroDigitCube (q^3) 8≠1 →
    ∃ z : ℕ, q=25*10^z

/-- Multiplying the cube root 25 by a power of ten preserves its first visit at step
nine. This proves that H1 is a necessary exclusion for the target. -/
theorem known_layer (z : ℕ) :
    iterNonzeroDigitCube ((25*10^z)^3) 9=1 ∧ iterNonzeroDigitCube ((25*10^z)^3) 8≠1 := by
  have e : (25*10^z)^3 = 10^(z*3)*15625 := by rw [mul_pow,pow_mul]; ring
  rw [e,OMA.DigitCube.zeros 15625 (z*3) 8 (by decide),
    OMA.DigitCube.zeros 15625 (z*3) 7 (by decide)]
  decide +kernel

theorem exclusion_necessary (target : OMA.R_oeis_a351876_R1.H1) : H1 := by
  intro a b e z eq
  let c := (2^a*3^b*7^e)^3
  have first : nonzeroDigitCube c=(25*10^z)^3 := congrArg (·^3) eq
  obtain ⟨hit,late⟩ := known_layer z
  have ten : iterNonzeroDigitCube c 10=1 := by rw [OMA.DigitCube.iter_shift c 9,first];exact hit
  have nine : iterNonzeroDigitCube c 9=1 := target a b e ten
  rw [OMA.DigitCube.iter_shift c 8,first] at nine
  exact late nine

theorem main : H1 → H2 → OMA.R_oeis_a351876_R1.H1 := by
  intro exclude classify a b e
  let c := (2^a*3^b*7^e)^3
  let ds := (Nat.digits 10 c).filter (fun d => d ≠ 0)
  change iterNonzeroDigitCube c 10=1 → iterNonzeroDigitCube c 9=1
  rw [OMA.DigitCube.iter_shift c 9,OMA.DigitCube.iter_shift c 8]
  change iterNonzeroDigitCube (ds.prod^3) 9=1 → iterNonzeroDigitCube (ds.prod^3) 8=1
  intro hit
  by_contra late
  have digs (d : ℕ) (mem : d∈ds) : 0<d ∧ d<10 := by
    obtain ⟨hd,nz⟩ := List.mem_filter.mp mem
    exact ⟨Nat.pos_of_ne_zero (by simpa using nz),Nat.digits_lt_base (by decide) hd⟩
  have pos : 0<ds.prod := by apply Nat.pos_of_ne_zero; simp [ds]
  obtain ⟨z,eq⟩ := classify ds.prod pos (fun p hp =>
    prime_bound ds digs p (Nat.mem_primeFactors.mp hp).1 (Nat.mem_primeFactors.mp hp).2.1) hit late
  exact exclude a b e z eq

end OMA.R_oeis_a351876_R1_H1_R1
