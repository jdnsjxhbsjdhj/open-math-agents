import OMAReductions.R_Erdos325_erdos_325_variants_weaker_R1

namespace OMA.R_Erdos325_erdos_325_variants_weaker_R1_H1_R2

open Finset Filter Asymptotics R_Erdos325_erdos_325_variants_weaker_R1

/-- Classical divisor estimate. For a fixed sum m, a+b divides m for odd k,
and for even k one can use the sum of two squares representation bound. -/
def H1 : Prop :=
  ∀ η > (0 : ℝ), ∀ k : ℕ, 3 ≤ k → k < 26 → ∃ C > (0 : ℝ), ∀ B : ℕ, 1 ≤ B →
    ∀ m : ℕ, (((Icc 1 B ×ˢ Icc 1 B).filter
      fun p => p.1 ^ k + p.2 ^ k = m).card : ℝ) ≤ C * (B : ℝ) ^ η

/-- A tail bound for the number of distinct possible first coordinates.
Only a positive fraction of input triples needs to avoid the heavy sums. -/
def H2 : Prop :=
  ∀ η > (0 : ℝ), ∀ k : ℕ, 3 ≤ k → k < 26 → ∃ D > (0 : ℝ), ∀ B : ℕ, 1 ≤ B →
    let box := Icc 1 B ×ˢ Icc 1 B ×ˢ Icc 1 B
    let total := fun t : ℕ × ℕ × ℕ => t.1 ^ k + t.2.1 ^ k + t.2.2 ^ k
    let choices := fun n : ℕ => (box.filter fun t => total t = n).image Prod.fst
    (B : ℝ) ^ 3 ≤ D * ((box.filter fun t =>
      ((choices (total t)).card : ℝ) ≤ D * (B : ℝ) ^ η).card : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos325_erdos_325_variants_weaker_R1.H1 := by
  intro hp ht ε hε k hk hk'
  let η := ε / 2
  have hη : 0 < η := half_pos hε
  obtain ⟨C, hC, pair⟩ := hp η hη k hk hk'
  obtain ⟨D, hD, tail⟩ := ht η hη k hk hk'
  refine IsBigO.of_bound (216 * D * D * C) ?_
  filter_upwards [eventually_ge_atTop (6 ^ k)] with x hx
  obtain ⟨B, hb, hbx, hscale⟩ := exists_B k (by omega) x hx
  let box (B : ℕ) := Icc 1 B ×ˢ Icc 1 B ×ˢ Icc 1 B

  let total (k : ℕ) (t : ℕ × ℕ × ℕ) := t.1 ^ k + t.2.1 ^ k + t.2.2 ^ k

  let choices (k B n : ℕ) :=
    ((box B).filter fun t => total k t = n).image Prod.fst
  let G := (box B).filter fun t =>
    ((choices k B (total k t)).card : ℝ) ≤ D * (B : ℝ) ^ η
  let S := G.image (total k)
  have sub : G ⊆ box B := filter_subset _ _
  have bound (n : ℕ) (hn : n ∈ S) :
      ((G.filter fun t => total k t = n).card : ℝ) ≤
        D * (B : ℝ) ^ η * (C * (B : ℝ) ^ η) := by
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hn
    let F := G.filter fun t => total k t = total k u
    have cover : Set.MapsTo Prod.fst (F : Set (ℕ × ℕ × ℕ))
        (choices k B (total k u)) := by
      intro t ht'
      obtain ⟨hg, he⟩ := mem_filter.mp ht'
      exact mem_image_of_mem _ (mem_filter.mpr ⟨sub hg, he⟩)
    change (F.card : ℝ) ≤ _
    rw [card_eq_sum_card_fiberwise cover, Nat.cast_sum]
    refine le_trans (sum_le_card_nsmul _ _ (C * (B : ℝ) ^ η) ?_) ?_
    · intro a _
      refine le_trans ?_ (pair B hb (total k u - a ^ k))
      apply Nat.cast_le.mpr
      apply card_le_card_of_injOn Prod.snd
      · rintro ⟨b,c,d⟩ ht'
        obtain ⟨hf, ha⟩ := mem_filter.mp ht'
        obtain ⟨hg, he⟩ := mem_filter.mp hf
        refine mem_filter.mpr ⟨(mem_product.mp (sub hg)).2, ?_⟩
        dsimp only [total] at ha he ⊢
        subst b
        omega
      · intro t ht' v hv he
        exact Prod.ext ((mem_filter.mp ht').2.trans (mem_filter.mp hv).2.symm) he
    · rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (mem_filter.mp hu).2 (by positivity)
  have count : (G.card : ℝ) ≤ (S.card : ℝ) *
      (D * (B : ℝ) ^ η * (C * (B : ℝ) ^ η)) := by
    rw [card_eq_sum_card_fiberwise (f := total k) (t := S)
      (fun t ht' => mem_image_of_mem _ ht'), Nat.cast_sum]
    simpa only [nsmul_eq_mul] using sum_le_card_nsmul S _ _ bound
  have hs : (S.card : ℝ) ≤ Erdos325.cardIsSumThreePowerBelow k x :=
    Nat.cast_le.mpr ((card_le_card (image_mono (total k) sub)).trans (card_image_le k B x hbx))
  have hle : (B : ℝ) ≤ x := by
    exact_mod_cast (show B ≤ x from le_trans (Nat.le_self_pow (by omega : k ≠ 0) B) (by omega))
  have hx0 : (0 : ℝ) < x := lt_of_lt_of_le (by positivity) hle
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
    Real.rpow_sub hx0, div_le_iff₀ (by positivity)]
  calc
    _ ≤ 216 * (D * ((S.card : ℝ) * (D * (B : ℝ) ^ η * (C * (B : ℝ) ^ η)))) :=
      hscale.trans (by gcongr; exact (tail B hb).trans (by gcongr))
    _ = 216 * D * D * C * S.card * (B : ℝ) ^ ε := by
      rw [show (B : ℝ) ^ ε = (B : ℝ) ^ η * (B : ℝ) ^ η by
        rw [← Real.rpow_add (by positivity), show η + η = ε from add_halves ε]]
      ring
    _ ≤ _ := by gcongr

end OMA.R_Erdos325_erdos_325_variants_weaker_R1_H1_R2
