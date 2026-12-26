import OMAReductions.R_oeis_a387947_R1_H2_R1_H1_R1

-- Reduction oeis-a387947.R1.H2.R1.H1.R1.H2.R2 of step oeis-a387947.R1.H2.R1.H1.R1.H2
-- Credit: @erubboli

/-!
Finite Fourier reduction of the restricted binary Goldbach step.
Write 2p + 2 = 4m. Look for primes 4a+1 and 4b+3; they are automatically
distinct, and a+b+1 = m is equivalent to a+b+1 = 0 modulo m in the box.

The exact orthogonality identity `frequency_count` counts these pairs.
The principal term is the product of prime counts in two progressions.
H1 is a lower bound for this product with slack (the asymptotic constant
is 4). H2 asks only for a one-sided bound on the *signed* contribution of
all remaining modes at the indicated moduli. Both estimates are inputs;
in particular no binary Goldbach estimate is claimed here.
-/

namespace OMA.R_oeis_a387947_R1_H2_R1_H1_R1_H2_R2

open Finset ZMod

/-- A prime-count estimate in the two odd residue classes mod 4. -/
def H1 : Prop := ∀ m : ℕ, 1000 < m →
    let A := (range m).filter fun a => (4*a+1).Prime
    let B := (range m).filter fun b => (4*b+3).Prime
    3*(m:ℝ)^2 ≤ (Real.log m)^2 * (A.card * (B.card:ℝ))

/-- Nonprincipal frequencies, only when 2m−1 is prime. -/
def H2 : Prop := ∀ m : ℕ, ∀ hm : 1000 < m, (2*m-1).Prime →
    letI : NeZero m := ⟨by omega⟩
    let A := (range m).filter fun a => (4*a+1).Prime
    let B := (range m).filter fun b => (4*b+3).Prime
    (-3)*(m:ℝ)^2 < (Real.log m)^2 *
      Complex.re (∑ k ∈ univ.erase (0 : ZMod m),
        (∑ a ∈ A, stdAddChar (k*(a : ZMod m))) * (∑ b ∈ B, stdAddChar (k*((b : ZMod m)+1))))

/-- Orthogonality with the shift on the second factor. The identity works
for arbitrary subsets of the box, independently of primality. -/
lemma frequency_count (m : ℕ) [NeZero m] (A B : Finset ℕ)
    (ha : A ⊆ range m) (hb : B ⊆ range m) :
    (∑ k : ZMod m, (∑ a ∈ A, stdAddChar (k*(a : ZMod m))) * (∑ b ∈ B, stdAddChar (k*((b : ZMod m)+1)))) =
      (m : ℂ) * ↑((A ×ˢ B).filter (fun ab => ab.1+ab.2+1 = m)).card := by
  have expand (k : ZMod m) :
      (∑ a ∈ A, stdAddChar (k*(a : ZMod m))) * (∑ b ∈ B, stdAddChar (k*((b : ZMod m)+1))) =
      ∑ ab ∈ A ×ˢ B, stdAddChar (k*((ab.1+ab.2+1:ℕ) : ZMod m)) := by
    rw [sum_mul_sum, sum_product]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    simp only [Nat.cast_add, Nat.cast_one, ← AddChar.map_add_eq_mul, ← mul_add, add_assoc]
  simp_rw [expand]
  rw [sum_comm, ← sum_boole, mul_sum]
  refine sum_congr rfl ?_
  rintro ⟨a,b⟩ hab
  have h1 := mem_range.mp (ha (mem_product.mp hab).1)
  have h2 := mem_range.mp (hb (mem_product.mp hab).2)
  have iff : m ∣ a+b+1 ↔ a+b+1 = m := by
    refine ⟨fun h => Nat.eq_of_dvd_of_lt_two_mul (by omega) h (by omega),?_⟩
    intro h
    rw [h]
  rw [AddChar.sum_mulShift _ (isPrimitive_stdAddChar m), ZMod.card]
  simp only [ZMod.natCast_eq_zero_iff, iff]
  split <;> simp

lemma pair_exists (m : ℕ) (hm : 1000 < m) (hp : (2*m-1).Prime) (h₁ : H1) (h₂ : H2) :
    ∃ a b : ℕ, (4*a+1).Prime ∧ (4*b+3).Prime ∧ a+b+1=m := by
  have : NeZero m := ⟨by omega⟩
  let A := (range m).filter fun a => (4*a+1).Prime
  let B := (range m).filter fun b => (4*b+3).Prime
  let F (k : ZMod m) := (∑ a ∈ A, stdAddChar (k*(a : ZMod m))) * (∑ b ∈ B, stdAddChar (k*((b : ZMod m)+1)))
  have hz : (F 0).re = A.card * (B.card:ℝ) := by
    simp [F, AddChar.map_zero_eq_one]
  have hminor : -3*(m:ℝ)^2 < (Real.log m)^2 * (∑ k ∈ univ.erase (0 : ZMod m), F k).re :=
    h₂ m hm hp
  have hmajor : 3*(m:ℝ)^2 ≤ (Real.log m)^2 * (F 0).re := by rw [hz]; exact h₁ m hm
  have pos : 0 < (Real.log m)^2 * (∑ k, F k).re := by
    rw [← sum_erase_add _ _ (mem_univ (0 : ZMod m)),Complex.add_re,mul_add]
    linarith only [hminor,hmajor]
  have count := frequency_count m A B (filter_subset _ _) (filter_subset _ _)
  change ∑ k, F k = _ at count
  have hn : ((A ×ˢ B).filter fun ab => ab.1+ab.2+1 = m).Nonempty := by
    by_contra he
    rw [count,not_nonempty_iff_eq_empty.mp he] at pos
    simp at pos
  obtain ⟨⟨a,b⟩,hab⟩ := hn
  obtain ⟨hmem,he⟩ := mem_filter.mp hab
  obtain ⟨ha,hb⟩ := mem_product.mp hmem
  exact ⟨a,b,(mem_filter.mp ha).2,(mem_filter.mp hb).2,he⟩

theorem main : H1 → H2 → OMA.R_oeis_a387947_R1_H2_R1_H1_R1.H2 := by
  intro h₁ h₂ p hp hp2 _ hlarge
  obtain ⟨j,hj⟩ := hp.odd_of_ne_two (by omega)
  have hm : 2*(j+1)-1 = p := by omega
  obtain ⟨a,b,h1,h2,he⟩ := pair_exists (j+1) (by omega) (hm.symm ▸ hp) h₁ h₂
  by_cases h : 4*a+1 < 4*b+3
  · exact ⟨_,_,h2,h1,h,by omega⟩
  · exact ⟨_,_,h1,h2,by omega,by omega⟩

end OMA.R_oeis_a387947_R1_H2_R1_H1_R1_H2_R2
