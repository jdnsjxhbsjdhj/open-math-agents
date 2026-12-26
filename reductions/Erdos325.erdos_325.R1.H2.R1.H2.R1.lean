import OMAReductions.R_Erdos325_erdos_325_R1_H2_R1

open Finset
open scoped Pointwise

namespace OMA.R_Erdos325_erdos_325_R1_H2_R1_H2_R1

/-- Count only primitive integral representatives of projective points. -/
def H1 : Prop :=
  let scale (d : ℕ) (p : ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ))) : ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) :=
    ((d*p.1.1, d*p.1.2.1, d*p.1.2.2), (d*p.2.1, d*p.2.2.1, d*p.2.2.2))

  let collisions (k B : ℕ) : Finset ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) :=
    ((Icc 1 B ×ˢ Icc 1 B ×ˢ Icc 1 B) ×ˢ
      (Icc 1 B ×ˢ Icc 1 B ×ˢ Icc 1 B)).filter fun p : ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) =>
      p.1.1 ^ k + p.1.2.1 ^ k + p.1.2.2 ^ k = p.2.1 ^ k + p.2.2.1 ^ k + p.2.2.2 ^ k ∧
        ¬ [p.2.1, p.2.2.1, p.2.2.2].Perm [p.1.1, p.1.2.1, p.1.2.2]

  let primitive (k B : ℕ) : Finset ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) :=
    (collisions k B).filter fun p => @decide (∀ d : ℕ, 2 ≤ d → ∀ q : ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)), p ≠ scale d q) (Classical.propDecidable _) = true

  ∀ k : ℕ, 26 ≤ k → ∃ m A : ℕ, 1 ≤ m ∧
  ∀ B : ℕ, (primitive k B).card ^ m ≤ A * B ^ (3 * m - 1)

/-- Summing over dilations preserves the moment bound since the growth
exponent is at least two, so the reciprocal-square series suffices. -/
def H2 : Prop := ∀ (f : ℕ → ℕ) (m A : ℕ), 1 ≤ m →
  (∀ B : ℕ, f B ^ m ≤ A * B ^ (3 * m - 1)) →
  ∃ C : ℕ, ∀ B : ℕ, (∑ d ∈ Icc 1 B, f (B / d)) ^ m ≤ C * B ^ (3 * m - 1)

theorem main : H1 → H2 → OMA.R_Erdos325_erdos_325_R1_H2_R1.H2 := by
  classical
  let scale (d : ℕ) (p : ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ))) : ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) :=
    ((d*p.1.1, d*p.1.2.1, d*p.1.2.2), (d*p.2.1, d*p.2.2.1, d*p.2.2.2))

  let collisions (k B : ℕ) : Finset ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) :=
    ((Icc 1 B ×ˢ Icc 1 B ×ˢ Icc 1 B) ×ˢ
      (Icc 1 B ×ˢ Icc 1 B ×ˢ Icc 1 B)).filter fun p : ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) =>
      p.1.1 ^ k + p.1.2.1 ^ k + p.1.2.2 ^ k = p.2.1 ^ k + p.2.2.1 ^ k + p.2.2.2 ^ k ∧
        ¬ [p.2.1, p.2.2.1, p.2.2.2].Perm [p.1.1, p.1.2.1, p.1.2.2]

  let primitive (k B : ℕ) : Finset ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) :=
    (collisions k B).filter fun p => @decide (∀ d : ℕ, 2 ≤ d → ∀ q : ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)), p ≠ scale d q) (Classical.propDecidable _) = true

  have shrink (k B d : ℕ) (hd : 2 ≤ d) (q : ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)))
      (h : scale d q ∈ collisions k B) : q ∈ collisions k (B / d) := by
    have hp : 0 < d := by omega
    have aux (x : ℕ) (hx : 1 ≤ d*x ∧ d*x ≤ B) : 1 ≤ x ∧ x ≤ B / d := by
      refine ⟨?_, (Nat.le_div_iff_mul_le hp).2 (by rw [mul_comm]; exact hx.2)⟩
      by_contra! hz
      have : x = 0 := by omega
      simp [this] at hx
    simp only [collisions, mem_filter, mem_product, mem_Icc, scale] at h ⊢
    obtain ⟨⟨⟨a,b,c⟩,e,f,g⟩, he, hn⟩ := h
    refine ⟨⟨⟨aux _ a, aux _ b, aux _ c⟩, aux _ e, aux _ f, aux _ g⟩, ?_, ?_⟩
    · simp only [mul_pow, ← mul_add] at he
      exact Nat.eq_of_mul_eq_mul_left (pow_pos hp k) he
    · intro ht
      exact hn (ht.map (fun x => d*x))

  have decompose (k B : ℕ) (p : ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ))) (h : p ∈ collisions k B) :
      ∃ d ∈ Icc 1 B, ∃ q ∈ primitive k (B / d), scale d q = p := by
    induction B using Nat.strong_induction_on generalizing p with
    | h B ih =>
      have hb : 1 ≤ B := by
        simp only [collisions, mem_filter, mem_product, mem_Icc] at h
        exact le_trans h.1.1.1.1 h.1.1.1.2
      by_cases ht : ∀ d : ℕ, 2 ≤ d → ∀ q : ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)), p ≠ scale d q
      · refine ⟨1, mem_Icc.mpr ⟨le_rfl, hb⟩, p, ?_, by simp [scale]⟩
        rw [Nat.div_one]
        exact mem_filter.mpr ⟨h, decide_eq_true ht⟩
      push Not at ht
      obtain ⟨d, hd, q, rfl⟩ := ht
      obtain ⟨e, he, r, hr, hrq⟩ :=
        ih (B / d) (Nat.div_lt_self hb hd) q (shrink k B d hd q h)
      obtain ⟨he1, he2⟩ := mem_Icc.mp he
      refine ⟨d*e, mem_Icc.mpr ⟨Nat.mul_pos (by omega) he1, ?_⟩, r, ?_, ?_⟩
      · rw [mul_comm]
        exact (Nat.le_div_iff_mul_le (by omega : 0 < d)).mp he2
      · rwa [Nat.div_div_eq_div_mul] at hr
      · rw [← hrq]
        simp [scale, mul_assoc]

  intro h₁ h₂ k hk
  obtain ⟨m,A,hm,ha⟩ := h₁ k hk
  obtain ⟨C,hc⟩ := h₂ (fun N => (primitive k N).card) m A hm ha
  refine ⟨m,C,hm,fun B => le_trans (Nat.pow_le_pow_left ?_ m) (hc B)⟩
  change (collisions k B).card ≤ ∑ d ∈ Icc 1 B, (primitive k (B / d)).card
  let F := fun d => (primitive k (B / d)).image (scale d)
  have hs : collisions k B ⊆ (Icc 1 B).biUnion F := by
    intro p hp
    obtain ⟨d,hd,q,hq,eq⟩ := decompose k B p hp
    exact mem_biUnion.mpr ⟨d,hd,mem_image.mpr ⟨q,hq,eq⟩⟩
  exact (card_le_card hs).trans (card_biUnion_le.trans
    (sum_le_sum fun _ _ => card_image_le))

end OMA.R_Erdos325_erdos_325_R1_H2_R1_H2_R1
