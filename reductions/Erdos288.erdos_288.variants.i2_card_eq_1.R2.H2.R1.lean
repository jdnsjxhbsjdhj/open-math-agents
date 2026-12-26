import OMAReductions.R_Erdos288_erdos_288_variants_i2_card_eq_1_R2

namespace OMA.R_Erdos288_erdos_288_variants_i2_card_eq_1_R2_H2_R1

open Finset


-- Each prime in the upper half occurs to exponent exactly one.
def H1 : Prop :=
  ∀ b p : ℕ, p.Prime → p ≤ b → b < 2 * p → ¬ p ∣ ((Icc 1 (b : ℕ)).lcm id : ℕ) / p

-- A divisor of the LCM must meet simultaneous residue conditions
-- independent of the starting point of the interval.
def H2 : Prop :=
  ∃ B : ℕ, ∀ b m : ℕ, m ∣ ((Icc 1 (b : ℕ)).lcm id : ℕ) →
    (∀ p : ℕ, p.Prime → p ≤ b → b < 2 * p →
      (¬ p ∣ m) ∧ p ∣ m + ((Icc 1 (b : ℕ)).lcm id : ℕ) / p) → b ≤ B

lemma multiple {b x : ℕ} (hx : 0 < x) (hxb : x ≤ b) : x ∣ ((Icc 1 (b : ℕ)).lcm id : ℕ) :=
  dvd_lcm (f := id) (mem_Icc.mpr ⟨hx, hxb⟩)

lemma clearTerm {b : ℕ} (x : ℕ+) (hx : (x : ℕ) ≤ b) :
    (((Icc 1 (b : ℕ)).lcm id : ℕ) : ℚ) * ((x : ℕ) : ℚ)⁻¹ = ((((Icc 1 (b : ℕ)).lcm id : ℕ) / (x : ℕ) : ℕ) : ℚ) := by
  rw [← div_eq_mul_inv, Nat.cast_div (multiple x.pos hx) (by exact_mod_cast x.ne_zero)]

theorem main : H1 → H2 → OMA.R_Erdos288_erdos_288_variants_i2_card_eq_1_R2.H2 := by
  classical
  rintro h1 ⟨B, hB⟩
  refine ((Set.finite_Iic (⟨B+1, by omega⟩ : ℕ+)).prod
    (Set.finite_Iic (⟨B+1, by omega⟩ : ℕ+))).subset ?_
  intro pair
  change ℕ+ × ℕ+ at pair
  obtain ⟨a,b⟩ := pair
  rintro ⟨hab,d,n,he⟩
  dsimp only at hab he
  let S : Finset ℕ+ := (Set.Icc a b).toFinset
  let f := fun x : ℕ+ => ((Icc 1 (b : ℕ)).lcm id : ℕ) / (x : ℕ)
  let A := ∑ x ∈ S, f x
  have hc : (A : ℚ) + (((Icc 1 (b : ℕ)).lcm id : ℕ) : ℚ) * ((d : ℕ) : ℚ)⁻¹ =
      (((Icc 1 (b : ℕ)).lcm id : ℕ) : ℚ) * (n : ℕ) := by
    change (∑ x ∈ S, ((x : ℕ) : ℚ)⁻¹) + ((d : ℕ) : ℚ)⁻¹ = (n : ℕ) at he
    rw [← he, mul_add, mul_sum]
    congr 1
    unfold A
    rw [Nat.cast_sum]
    exact sum_congr rfl fun x hx => (clearTerm x (Set.mem_toFinset.mp hx).2).symm
  have hle : A ≤ ((Icc 1 (b : ℕ)).lcm id : ℕ) * (n : ℕ) := by
    have h : (A : ℚ) ≤ (((Icc 1 (b : ℕ)).lcm id : ℕ) : ℚ) * (n : ℕ) := by rw [← hc]; exact le_add_of_nonneg_right (by positivity)
    exact_mod_cast h
  let m := ((Icc 1 (b : ℕ)).lcm id : ℕ) * (n : ℕ) - A
  have hm : m + A = ((Icc 1 (b : ℕ)).lcm id : ℕ) * (n : ℕ) := Nat.sub_add_cancel hle
  have hd : m ∣ ((Icc 1 (b : ℕ)).lcm id : ℕ) := by
    refine ⟨d, ?_⟩
    have heq : (m : ℚ) = (((Icc 1 (b : ℕ)).lcm id : ℕ) : ℚ) * ((d : ℕ) : ℚ)⁻¹ := by
      unfold m
      rw [Nat.cast_sub hle, Nat.cast_mul]
      linarith
    have h : (((Icc 1 (b : ℕ)).lcm id : ℕ) : ℚ) = (m : ℚ) * (d : ℕ) := by
      rw [heq, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
    exact_mod_cast h
  have hb : (b : ℕ) ≤ B := by
    apply hB b m hd
    intro p hp hpb hbp
    let q : ℕ+ := ⟨p,hp.pos⟩
    have hq : q ∈ S := Set.mem_toFinset.mpr ⟨show (a : ℕ) ≤ p by omega, hpb⟩
    have hrest : p ∣ ∑ x ∈ S.erase q, f x := by
      apply dvd_sum
      intro x hx
      have hx' : (x : ℕ) ≤ (b : ℕ) := (Set.mem_toFinset.mp (mem_of_mem_erase hx)).2
      have hne : (x : ℕ) ≠ p := fun e => (mem_erase.mp hx).1 (Subtype.ext e)
      have hnd : ¬ p ∣ (x : ℕ) := by
        intro h
        have := Nat.le_of_dvd x.pos h
        have := Nat.le_of_dvd (show 0 < (x : ℕ) - p by omega) (Nat.dvd_sub h (dvd_refl p))
        omega
      have ht := multiple hp.pos hpb
      rw [← Nat.div_mul_cancel (multiple x.pos hx')] at ht
      exact (hp.dvd_mul.mp ht).resolve_right hnd
    have ht : p ∣ m + A := hm.symm ▸ dvd_mul_of_dvd_left (multiple hp.pos hpb) (n : ℕ)
    unfold A at ht
    rw [← add_sum_erase _ _ hq, ← add_assoc] at ht
    have hr : p ∣ m + ((Icc 1 (b : ℕ)).lcm id : ℕ) / p := (Nat.dvd_add_iff_left hrest).mpr ht
    exact ⟨fun h => h1 b p hp hpb hbp ((Nat.dvd_add_iff_right h).mpr hr), hr⟩
  change (a : ℕ) ≤ B + 1 ∧ (b : ℕ) ≤ B + 1
  omega

end OMA.R_Erdos288_erdos_288_variants_i2_card_eq_1_R2_H2_R1
