import OMAReductions.R_Erdos687_erdos_687_parts_iii_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @tharunekam
-- Reduce density amplification to oscillation inside small-prime residue
-- classes and an estimate for the number of distinct classes attained.
-- The minor-arc statistic and its thresholds are those of the parent.
namespace OMA.R_Erdos687_erdos_687_parts_iii_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Filter Finset Real

/-- Small primes through x / (floor(log2 x)+1) determine the statistic
within a fixed fraction of its natural scale. -/
def H1 : Prop :=
  ∀ θ : ℝ, 0 < θ → θ < 1 → ∀ ε : ℝ, 0 < ε → ε < 1 →
    ∀ᶠ x : ℕ in Filter.atTop,
      let L := ⌈(x : ℝ) ^ (1 + ε)⌉₊ / 2
      let D := L / (Nat.log 2 L + 1)
      let P := (Finset.range (x + 1)).filter Nat.Prime
      let Q := ∏ p ∈ P, p
      let m := ∏ p ∈ P.filter (fun p => p ≤ x / (Nat.log 2 x + 1)), p
      let T := fun M : ℕ =>
        ∑ d ∈ Q.divisors.filter (fun d => D < d),
          ((ArithmeticFunction.moebius d : ℝ) / (Nat.totient d : ℝ)) *
            ∑ r ∈ (Finset.range d).filter (fun r => Nat.Coprime r d),
              Real.cos (2 * Real.pi * (r : ℝ) * ((M + L : ℕ) : ℝ) / (d : ℝ)) *
                (‖∑ u ∈ Finset.range L,
                  Complex.exp (((2 * Real.pi * (r : ℝ) * (u : ℝ) / (d : ℝ) : ℝ) : ℂ) * Complex.I)‖ ^ 2 /
                  (L : ℝ))
      ∀ a < Q, ∀ b < Q, a % m = b % m → |T a - T b| < θ * (L : ℝ) / 4

/-- Deep troughs are represented in sufficiently many distinct classes
modulo the product of the small primes. Each attained class is counted once. -/
def H2 : Prop :=
  ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ η : ℝ, 0 < η →
    ∀ᶠ x : ℕ in Filter.atTop,
      let L := ⌈(x : ℝ) ^ (1 + ε)⌉₊ / 2
      let D := L / (Nat.log 2 L + 1)
      let P := (Finset.range (x + 1)).filter Nat.Prime
      let Q := ∏ p ∈ P, p
      let m := ∏ p ∈ P.filter (fun p => p ≤ x / (Nat.log 2 x + 1)), p
      let T := fun M : ℕ =>
        ∑ d ∈ Q.divisors.filter (fun d => D < d),
          ((ArithmeticFunction.moebius d : ℝ) / (Nat.totient d : ℝ)) *
            ∑ r ∈ (Finset.range d).filter (fun r => Nat.Coprime r d),
              Real.cos (2 * Real.pi * (r : ℝ) * ((M + L : ℕ) : ℝ) / (d : ℝ)) *
                (‖∑ u ∈ Finset.range L,
                  Complex.exp (((2 * Real.pi * (r : ℝ) * (u : ℝ) / (d : ℝ) : ℝ) : ℂ) * Complex.I)‖ ^ 2 /
                  (L : ℝ))
      let A := (Finset.range Q).filter fun M => T M < -((3 * θ / 4) * (L : ℝ))
      (Q : ℝ) ^ η ≤ A.card →
        (m : ℝ) / Real.sqrt (L : ℝ) ≤ (A.image (fun a => a % m)).card

/-- Every attained remainder contributes a whole block of lifts, even when
the starting sublevel has just one representative of that remainder. -/
lemma count_fibres {m n : ℕ} (hm : 0 < m) (A B : Finset ℕ)
    (spread : ∀ a ∈ A, ∀ b < m*n, b % m = a % m → b ∈ B) :
    (A.image fun a => a % m).card * n ≤ B.card := by
  classical
  let R := A.image fun a => a % m
  let U := R ×ˢ Finset.range n
  let enc : ℕ × ℕ → ℕ := fun t => t.1 + m * t.2
  have resid {t : ℕ × ℕ} (ht : t ∈ U) : t.1 < m := by
    obtain ⟨a, _, he⟩ := Finset.mem_image.mp (Finset.mem_product.mp ht).1
    exact he ▸ Nat.mod_lt a hm
  have decode {t : ℕ × ℕ} (ht : t ∈ U) : enc t % m = t.1 := by
    dsimp [enc]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (resid ht)]
  have hmem : Set.MapsTo enc (↑U : Set (ℕ × ℕ)) (↑B : Set ℕ) := by
    intro t ht
    have h2 := Finset.mem_range.mp (Finset.mem_product.mp ht).2
    obtain ⟨a, ha, hr⟩ := Finset.mem_image.mp (Finset.mem_product.mp ht).1
    apply spread a ha (enc t) _ ((decode ht).trans hr.symm)
    calc
      enc t < m + m * t.2 := Nat.add_lt_add_right (resid ht) _
      _ = m * (t.2 + 1) := by ring
      _ ≤ m * n := Nat.mul_le_mul_left m h2
  have hinj : Set.InjOn enc (↑U : Set (ℕ × ℕ)) := by
    intro s hs t ht eq
    have hfst : s.1 = t.1 := (decode hs).symm.trans ((congrArg (fun v => v % m) eq).trans (decode ht))
    have hval : s.1 + m * s.2 = t.1 + m * t.2 := eq
    rw [hfst] at hval
    have hmul := Nat.add_left_cancel hval
    exact Prod.ext hfst (Nat.eq_of_mul_eq_mul_left hm hmul)
  simpa only [U, R, Finset.card_product, Finset.card_range] using Finset.card_le_card_of_injOn enc hmem hinj


theorem main : H1 → H2 → OMA.R_Erdos687_erdos_687_parts_iii_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  classical
  intro oscillation projection
  obtain ⟨θ, hθ, hθ1, proj⟩ := projection
  refine ⟨θ, hθ, hθ1, ?_⟩
  intro ε hε hε1 η hη
  filter_upwards [oscillation θ hθ hθ1 ε hε hε1, proj ε hε hε1 η hη] with x osc project
  let L := ⌈(x : ℝ) ^ (1 + ε)⌉₊ / 2
  let D := L / (Nat.log 2 L + 1)
  let P := (Finset.range (x + 1)).filter Nat.Prime
  let Q := ∏ p ∈ P, p
  let m := ∏ p ∈ P.filter (fun p => p ≤ x / (Nat.log 2 x + 1)), p
  let T := fun M : ℕ =>
    ∑ d ∈ Q.divisors.filter (fun d => D < d),
      ((ArithmeticFunction.moebius d : ℝ) / (Nat.totient d : ℝ)) *
        ∑ r ∈ (Finset.range d).filter (fun r => Nat.Coprime r d),
          Real.cos (2 * Real.pi * (r : ℝ) * ((M + L : ℕ) : ℝ) / (d : ℝ)) *
            (‖∑ u ∈ Finset.range L,
              Complex.exp (((2 * Real.pi * (r : ℝ) * (u : ℝ) / (d : ℝ) : ℝ) : ℂ) * Complex.I)‖ ^ 2 /
              (L : ℝ))
  let A := (Finset.range Q).filter fun M => T M < -((3 * θ / 4) * (L : ℝ))
  let B := (Finset.range Q).filter fun M => T M < -((θ / 2) * (L : ℝ))
  change ∀ a < Q, ∀ b < Q, a % m = b % m → |T a - T b| < θ * (L : ℝ) / 4 at osc
  change (Q : ℝ) ^ η ≤ A.card → (m : ℝ) / Real.sqrt (L : ℝ) ≤
    (A.image (fun a => a % m)).card at project
  change (Q : ℝ) ^ η ≤ A.card → (Q : ℝ) / Real.sqrt (L : ℝ) ≤ B.card
  intro many
  have hm : 0 < m := by
    apply Finset.prod_pos
    intro p hp
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.pos
  have hdiv : m ∣ Q :=
    Finset.prod_dvd_prod_of_subset _ _ id (Finset.filter_subset _ P)
  obtain ⟨n, hn⟩ := hdiv
  have lifts : ∀ a ∈ A, ∀ b < m*n, b % m = a % m → b ∈ B := by
    intro a ha b hb hba
    have ha' := Finset.mem_filter.mp ha
    have hbq : b < Q := by rwa [hn]
    have hvar := osc b hbq a (Finset.mem_range.mp ha'.1) hba
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hbq, ?_⟩
    have hdiff := (le_abs_self (T b - T a)).trans hvar.le
    have hdeep : T a < -((3 * θ / 4) * (L : ℝ)) := ha'.2
    nlinarith
  have hcount := count_fibres hm A B lifts
  calc
    (Q : ℝ) / Real.sqrt (L : ℝ) = ((m : ℝ) / Real.sqrt (L : ℝ)) * (n : ℝ) := by
      rw [hn, Nat.cast_mul]
      ring
    _ ≤ ((A.image (fun a => a % m)).card : ℝ) * n :=
      mul_le_mul_of_nonneg_right (project many) (Nat.cast_nonneg n)
    _ ≤ (B.card : ℝ) := by exact_mod_cast hcount

end OMA.R_Erdos687_erdos_687_parts_iii_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
