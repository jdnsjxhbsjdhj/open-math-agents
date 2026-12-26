import OMAReductions.R_Erdos604_erdos_604_variants_average_R1_H2_R1

/-!
Count ordered pairs of equal radii on a retained set of endpoints.
The geometric problem only needs control of collisions after discarding
up to half the points, including the pin. In particular no bound on the
second moment of the discarded circle populations is required.
-/

namespace OMA.R_Erdos604_erdos_604_variants_average_R1_H2_R1_H2_R1

open Finset Erdos604
open scoped EuclideanGeometry Classical

/-- A finite counting inequality for any retained set at a pin. -/
def H1 : Prop :=
  ∀ (A B : Finset ℝ²) (x : ℝ²), x ∈ A → B ⊆ A.erase x →
    B.card ^ 2 ≤ A.sup (distinctDistancesFrom A) *
      (∑ u ∈ B, ∑ v ∈ B, if dist v x = dist u x then 1 else 0)

theorem counting : H1 := by
  intro A B x hx sub
  have rays : ((A.erase x).image fun v => dist v x).card = distinctDistancesFrom A x := by
    unfold distinctDistancesFrom
    congr! 5
  have h := card_le_card (image_subset_image (f := fun v => dist v x) sub)
  rw [rays] at h
  exact (E604Energy.fiber_count B (fun v => dist v x)).trans
    (Nat.mul_le_mul_right _ (h.trans (le_sup (f := distinctDistancesFrom A) hx)))

/-- Trimmed isosceles triple estimate at one apex, including diagonal pairs. -/
def H2 : Prop :=
  ∃ C N : ℕ, 1 ≤ C ∧ 1 ≤ N ∧ ∀ n : ℕ, N ≤ n → ∀ A : Finset ℝ², A.card = n →
    let M := A.offDiag.sup fun p => (A.filter fun x => dist p.2 x = dist p.1 x).card
    n < M ^ 2 → (M : ℝ) ^ 2 * Real.log (n : ℝ) < (n : ℝ) ^ 2 →
    ∃ x ∈ A, ∃ B : Finset ℝ², B ⊆ A.erase x ∧ n ≤ 2 * B.card ∧
      ((∑ u ∈ B, ∑ v ∈ B, if dist v x = dist u x then 1 else 0 : ℕ) : ℝ) ^ 2 ≤
        (C : ℝ) * Real.log n * (n : ℝ) ^ 2

theorem main : H1 → H2 → OMA.R_Erdos604_erdos_604_variants_average_R1_H2_R1.H2 := by
  rintro count ⟨C,N,hC,hN,estimate⟩
  refine ⟨16*C,N,by omega,hN,?_⟩
  intro n hn A size M lo hi
  obtain ⟨x,hx,B,sub,mass,energy⟩ := estimate n hn A size lo hi
  let D := A.sup (distinctDistancesFrom A)
  let E : ℕ := ∑ u ∈ B, ∑ v ∈ B, if dist v x = dist u x then 1 else 0
  have h : n^2 ≤ 4 * D * E := calc
    _ ≤ (2 * B.card)^2 := Nat.pow_le_pow_left mass 2
    _ = 4 * B.card^2 := by ring
    _ ≤ 4 * (D * E) := Nat.mul_le_mul_left 4 (count A B x hx sub)
    _ = _ := by ring
  have hr : (n : ℝ)^2 ≤ 4 * (D : ℝ) * (E : ℝ) := by exact_mod_cast h
  have pos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  apply le_of_mul_le_mul_right _ (pow_pos pos 2)
  calc
    _ = ((n : ℝ)^2)^2 := by ring
    _ ≤ (4 * (D : ℝ) * (E : ℝ))^2 := pow_le_pow_left₀ (by positivity) hr 2
    _ = (4 * (D : ℝ))^2 * (E : ℝ)^2 := mul_pow _ _ _
    _ ≤ (4 * (D : ℝ))^2 * ((C : ℝ) * Real.log n * (n : ℝ)^2) :=
      mul_le_mul_of_nonneg_left energy (sq_nonneg _)
    _ = _ := by dsimp [D]; push_cast; ring

end OMA.R_Erdos604_erdos_604_variants_average_R1_H2_R1_H2_R1
