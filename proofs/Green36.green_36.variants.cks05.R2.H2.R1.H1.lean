import OMAReductions.R_Green36_green_36_variants_cks05_R2_H2_R1
import Mathlib
-- Credit: @MonMothma1ABY

/-!
# Powers of a finite simultaneous double product family

Use the coordinatewise product construction of Cohn, Kleinberg, Szegedy and
Umans, Lemma 4.2. For the group-size lower bound a single diagonal sumset
already has the right size, since the sums in that pair have unique representations.
-/

open Filter Finset
open scoped Pointwise

namespace AmplifySDPP

/-- Membership in a sum of coordinate boxes can be witnessed one coordinate at a time.
This is the box identity used in @emirhanbakir's parent reduction. -/
private lemma box_sum {k : ℕ} {H : Type} [AddCommGroup H] [DecidableEq H] [DecidableEq (Fin k → H)]
    (A B : Fin k → Finset H) :
    Fintype.piFinset A + Fintype.piFinset B = Fintype.piFinset (fun i => A i + B i) := by
  ext x
  simp only [Finset.mem_add, Fintype.mem_piFinset]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩ i
    exact ⟨a i, ha i, b i, hb i, rfl⟩
  · intro hx
    choose a ha b hb eq using hx
    exact ⟨a, ha, b, hb, funext eq⟩

private lemma pow_swap (n k : ℕ) (r : ℝ) :
    ((↑(n ^ k) : ℝ) ^ r) = ((n : ℝ) ^ r) ^ k := by
  rw [Nat.cast_pow, ← Real.rpow_natCast_mul (Nat.cast_nonneg n), mul_comm,
    Real.rpow_mul_natCast (Nat.cast_nonneg n)]


theorem amplify : OMA.R_Green36_green_36_variants_cks05_R2_H2_R1.H1 := by
  classical
  rintro ε n _ hn ⟨H, _, _, A, B, hH, hpair, hsum, hdis⟩
  let _ := Fintype.ofFinite H
  have lower : (n : ℝ) ^ (2 - ε) ≤ Nat.card H := by
    let i : Fin n := ⟨0, by omega⟩
    apply (hpair i).trans
    have h : (A i).card * (B i).card ≤ Nat.card H := by
      rw [← hsum, Nat.card_eq_fintype_card]
      exact card_le_univ _
    exact_mod_cast h
  apply frequently_atTop.mpr
  intro k
  have big : k ≤ n ^ k := (Nat.lt_two_pow_self (n := k)).le.trans (Nat.pow_le_pow_left hn _)
  let e : Fin (n ^ k) ≃ (Fin k → Fin n) := Fintype.equivOfCardEq (by simp)
  let box (F : Fin n → Finset H) (i : Fin (n ^ k)) :=
    Fintype.piFinset fun j => F (e i j)
  refine ⟨n ^ k, big, Fin k → H, inferInstance, inferInstance, box A, box B,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [Nat.card_fun, Nat.card_fin, pow_swap, Nat.cast_pow]
    exact pow_le_pow_left₀ (by positivity) lower k
  · rw [Nat.card_fun, Nat.card_fin, pow_swap, Nat.cast_pow]
    exact pow_le_pow_left₀ (by positivity) hH k
  · intro i
    rw [pow_swap]
    simp only [box, Fintype.card_piFinset, Nat.cast_prod, ← prod_mul_distrib]
    simpa only [prod_const, card_univ, Fintype.card_fin] using
      (prod_le_prod (s := univ) (f := fun _ : Fin k => (n : ℝ) ^ (2 - ε))
        (g := fun j => ((A (e i j)).card : ℝ) * (B (e i j)).card)
        (fun _ _ => by positivity) (fun j _ => hpair (e i j)))
  · intro i
    simp only [box, box_sum, Fintype.card_piFinset, hsum, prod_mul_distrib]
  · -- Distinct words differ somewhere, where the original disjointness applies.
    intro i j l hil
    obtain ⟨t, ht⟩ := Function.ne_iff.mp (e.injective.ne hil)
    apply disjoint_left.mpr
    intro x h₁ h₂
    simp only [box, box_sum, Fintype.mem_piFinset] at h₁ h₂
    exact disjoint_left.mp (hdis (e i t) (e j t) (e l t) ht) (h₁ t) (h₂ t)

end AmplifySDPP

theorem OMA.solution : OMA.R_Green36_green_36_variants_cks05_R2_H2_R1.H1 :=
  AmplifySDPP.amplify

