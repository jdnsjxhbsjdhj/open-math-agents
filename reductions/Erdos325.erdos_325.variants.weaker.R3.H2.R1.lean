import OMAReductions.R_Erdos325_erdos_325_variants_weaker_R3

/-!
Separate the projective counting problem from the summation over integral multiples.
In the positive orthant each rational ray has one primitive representative.
We recover this representative by maximizing the scale among all factorizations.
-/
namespace OMA.R_Erdos325_erdos_325_variants_weaker_R3_H2_R1

open Finset

/-- Projective estimate at height B, counting only primitive representatives. -/
def H1 : Prop :=
  by
    classical
    let Pair := (Fin 3 → ℕ) × (Fin 3 → ℕ)

    let scale (d : ℕ) (q : Pair) : Pair :=
      (fun i => d * q.1 i, fun i => d * q.2 i)

    let primitive (q : Pair) : Prop :=
      ∀ e : ℕ, 1 < e → ∀ r : Pair, scale e r ≠ q

    let collisions (k B : ℕ) : Finset Pair :=
      ((Fintype.piFinset fun _ : Fin 3 => Icc 1 B) ×ˢ
        (Fintype.piFinset fun _ : Fin 3 => Icc 1 B)).filter fun p : Pair =>
        (∑ i, p.1 i ^ k) = ∑ i, p.2 i ^ k ∧ ∀ i j, p.1 i ≠ p.2 j
    let points (k B : ℕ) := (collisions k B).filter primitive
    exact ∀ k : ℕ, 26 ≤ k → ∃ s : ℝ, 1 < s ∧ s < 3 ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ B : ℕ, 1 ≤ B → ((points k B).card : ℝ) ≤ C * (B : ℝ) ^ s

/-- Elementary summation estimate from convergence of the p-series. -/
def H2 : Prop :=
  ∀ s : ℝ, 1 < s → ∃ A : ℝ, ∀ B : ℕ, 1 ≤ B →
    (∑ d ∈ Icc 1 B, ((B / d : ℕ) : ℝ) ^ s) ≤ A * (B : ℝ) ^ s

theorem main : H1 → H2 → OMA.R_Erdos325_erdos_325_variants_weaker_R3.H2 := by
  classical
  let Pair := (Fin 3 → ℕ) × (Fin 3 → ℕ)

  let scale (d : ℕ) (q : Pair) : Pair :=
    (fun i => d * q.1 i, fun i => d * q.2 i)

  let primitive (q : Pair) : Prop :=
    ∀ e : ℕ, 1 < e → ∀ r : Pair, scale e r ≠ q

  let collisions (k B : ℕ) : Finset Pair :=
    ((Fintype.piFinset fun _ : Fin 3 => Icc 1 B) ×ˢ
      (Fintype.piFinset fun _ : Fin 3 => Icc 1 B)).filter fun p : Pair =>
      (∑ i, p.1 i ^ k) = ∑ i, p.2 i ^ k ∧ ∀ i j, p.1 i ≠ p.2 j
  let points (k B : ℕ) := (collisions k B).filter primitive
  intro h1 h2 k hk
  obtain ⟨s, hs, hs3, C, hc, hC⟩ := h1 k hk
  obtain ⟨A, hA⟩ := h2 s hs
  refine ⟨3 - s, by linarith, C * A, ?_⟩
  intro B hB
  rw [sub_sub_cancel]
  have cover :
      collisions k B ⊆ (Icc 1 B).biUnion fun d => (points k (B / d)).image (scale d) := by
    intro p hp
    obtain ⟨hm, heq, hdis⟩ := mem_filter.mp hp
    obtain ⟨hl, hr⟩ := mem_product.mp hm
    have bound (e : ℕ) (r : Pair) (h : scale e r = p) : e ≤ B := by
      have h0 := mem_Icc.mp (Fintype.mem_piFinset.mp hl 0)
      rw [← h] at h0
      change 1 ≤ e * r.1 0 ∧ e * r.1 0 ≤ B at h0
      have hpos : 0 < r.1 0 := Nat.pos_of_mul_pos_left h0.1
      exact (Nat.le_mul_of_pos_right e hpos).trans h0.2
    let S := (Icc 1 B).filter fun d => ∃ q : Pair, scale d q = p
    have one : scale 1 p = p := by simp [scale]
    have hn : S.Nonempty :=
      ⟨1, mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, bound 1 p one⟩, p, one⟩⟩
    let d := S.max' hn
    obtain ⟨hd, q, hq⟩ := mem_filter.mp (show d ∈ S from S.max'_mem hn)
    have hd0 : 0 < d := (mem_Icc.mp hd).1
    have hprim : primitive q := by
      intro e he r h
      have h' : scale (d * e) r = p := by
        rw [← hq, ← h]
        simp [scale, mul_assoc]
      have lt : d < d * e := by simpa using Nat.mul_lt_mul_of_pos_left he hd0
      exact (not_le.mpr lt) (Finset.le_max' S (d * e)
        (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, bound _ _ h'⟩, r, h'⟩))
    refine mem_biUnion.mpr ⟨d, hd, mem_image.mpr ⟨q, ?_, hq⟩⟩
    rw [← hq] at hl hr heq hdis
    simp only [scale, mul_pow, ← Finset.mul_sum] at heq
    have small (x : ℕ) (hx : d * x ∈ Icc 1 B) : x ∈ Icc 1 (B / d) := by
      obtain ⟨h1,h2⟩ := mem_Icc.mp hx
      exact mem_Icc.mpr ⟨Nat.pos_of_mul_pos_left h1,
        (Nat.le_div_iff_mul_le hd0).mpr (by rwa [mul_comm])⟩
    dsimp only [points]
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨?_, ?_⟩,
      Nat.eq_of_mul_eq_mul_left (pow_pos hd0 k) heq, ?_⟩, hprim⟩
    · exact Fintype.mem_piFinset.mpr fun i => small _ (Fintype.mem_piFinset.mp hl i)
    · exact Fintype.mem_piFinset.mpr fun i => small _ (Fintype.mem_piFinset.mp hr i)
    · intro i j hij
      exact hdis i j (congrArg (d * ·) hij)

  have hcard : (collisions k B).card ≤ ∑ d ∈ Icc 1 B, (points k (B / d)).card :=
    (card_le_card cover).trans (card_biUnion_le.trans
      (sum_le_sum fun _ _ => card_image_le))
  calc
    ((collisions k B).card : ℝ) ≤ ∑ d ∈ Icc 1 B, ((points k (B / d)).card : ℝ) := by
      exact_mod_cast hcard
    _ ≤ ∑ d ∈ Icc 1 B, C * ((B / d : ℕ) : ℝ) ^ s := by
      apply sum_le_sum
      intro d hd
      obtain ⟨hd0, hdB⟩ := mem_Icc.mp hd
      exact hC _ ((Nat.le_div_iff_mul_le hd0).mpr (by simpa using hdB))
    _ ≤ C * A * (B : ℝ) ^ s := by
      rw [← Finset.mul_sum, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hA B hB) hc

end OMA.R_Erdos325_erdos_325_variants_weaker_R3_H2_R1
