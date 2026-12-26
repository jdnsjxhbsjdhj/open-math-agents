import OMAStatements.S_mo_282398
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_282398 Matrix

lemma ext_iff' (mu : ℂ) (A B : Matrix (Fin 3) (Fin 3) ℂ) (c : ℂ)
    (h : ∀ x u, D mu A B x u = c * F mu x u) (a b d p q r : ℂ) :
    (A 0 0 * a + A 0 1 * b + A 0 2 * d) * (p ^ 2 + mu * (q * r)) +
    (A 1 0 * a + A 1 1 * b + A 1 2 * d) * (q ^ 2 + mu * (p * r)) +
    (A 2 0 * a + A 2 1 * b + A 2 2 * d) * (r ^ 2 + mu * (p * q)) +
    ((B 0 0 * p + B 0 1 * q + B 0 2 * r) * (2 * a * p + mu * (b * r + d * q)) +
    (B 1 0 * p + B 1 1 * q + B 1 2 * r) * (2 * b * q + mu * (a * r + d * p)) +
    (B 2 0 * p + B 2 1 * q + B 2 2 * r) * (2 * d * r + mu * (a * q + b * p))) =
    c * (a * p ^ 2 + b * q ^ 2 + d * r ^ 2 + mu * (a * q * r + b * p * r + d * p * q)) := by
  have := h ![a, b, d] ![p, q, r]
  simpa [D, F, Fx, Fu, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using this

def f0 : (Fin 4 → ℂ) →ₗ[ℂ] Data where
  toFun t := (!![t 3 - 2 * t 0, 0, 0; 0, t 3 - 2 * t 1, 0; 0, 0, t 3 - 2 * t 2],
    !![t 0, 0, 0; 0, t 1, 0; 0, 0, t 2], t 3)
  map_add' s t := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
    · ext i j; fin_cases i <;> fin_cases j <;> simp
    · simp
  map_smul' s t := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
    · ext i j; fin_cases i <;> fin_cases j <;> simp
    · simp

def f1 : (Fin 2 → ℂ) →ₗ[ℂ] Data where
  toFun t := (!![t 0, 0, 0; 0, t 0, 0; 0, 0, t 0],
    !![t 1, 0, 0; 0, t 1, 0; 0, 0, t 1], t 0 + 2 * t 1)
  map_add' s t := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · ext i j; fin_cases i <;> fin_cases j <;> simp
    · ext i j; fin_cases i <;> fin_cases j <;> simp
    · simp; ring
  map_smul' s t := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · ext i j; fin_cases i <;> fin_cases j <;> simp
    · ext i j; fin_cases i <;> fin_cases j <;> simp
    · simp; ring

lemma f0_inj : Function.Injective f0 := by
  intro s t h
  have h1 := congrArg (fun p : Data => p.2.1) h
  have h2 := congrArg (fun p : Data => p.2.2) h
  have a := congrFun (congrFun h1 0) 0
  have b := congrFun (congrFun h1 1) 1
  have c := congrFun (congrFun h1 2) 2
  simp [f0] at a b c h2
  ext i; fin_cases i <;> simp [a, b, c, h2]

lemma f1_inj : Function.Injective f1 := by
  intro s t h
  have a := congrFun (congrFun (congrArg (fun p : Data => p.1) h) 0) 0
  have b := congrFun (congrFun (congrArg (fun p : Data => p.2.1) h) 0) 0
  simp [f1] at a b
  ext i; fin_cases i <;> simp [a, b]

lemma smooth (mu : ℂ) (hmu : mu ^ 3 ≠ -1) (p q r : ℂ)
    (h0 : p ^ 2 + mu * (q * r) = 0) (h1 : q ^ 2 + mu * (p * r) = 0)
    (h2 : r ^ 2 + mu * (p * q) = 0) : p = 0 ∧ q = 0 ∧ r = 0 := by
  have key : (mu ^ 3 + 1) * (p * q * r) ^ 2 = 0 := by
    linear_combination (q ^ 2 * r ^ 2) * h0 - (mu * q * r) * r ^ 2 * h1 +
      (mu ^ 2 * q * r * p * r) * h2
  have hm : mu ^ 3 + 1 ≠ 0 := fun h => hmu (by linear_combination h)
  have h3 : p * q * r = 0 := by simpa [hm] using key
  rcases mul_eq_zero.1 h3 with h3 | h3
  · rcases mul_eq_zero.1 h3 with h3 | h3 <;> subst h3 <;> simp_all
  · subst h3; simp_all

end OMA_Helpers

open OMA_Helpers OMA.S_mo_282398 Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_282398.main := by
  refine ⟨?_, ⟨LinearMap.range f0, ?_, ?_⟩, ⟨LinearMap.range f1, ?_, ?_⟩⟩
  · rintro mu hmu x u - hu ⟨h, -⟩
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    simp [Fx] at h0 h1 h2
    obtain ⟨a, b, c⟩ := smooth mu hmu _ _ _ h0 h1 h2
    exact hu (by ext i; fin_cases i <;> simp [a, b, c])
  · rintro ⟨A, B, c⟩
    constructor
    · rintro ⟨t, ht⟩ x u
      rw [← ht]
      simp [f0, D, F, Fx, Fu, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      ring
    · intro h
      have H := ext_iff' 0 A B c h
      refine ⟨![B 0 0, B 1 1, B 2 2, c], ?_⟩
      have a1 := H 1 0 0 1 0 0
      have a2 := H 1 0 0 0 1 0
      have a3 := H 1 0 0 0 0 1
      have a4 := H 1 0 0 1 1 0
      have a5 := H 1 0 0 1 0 1
      have b1 := H 0 1 0 1 0 0
      have b2 := H 0 1 0 0 1 0
      have b3 := H 0 1 0 0 0 1
      have b4 := H 0 1 0 1 1 0
      have b5 := H 0 1 0 0 1 1
      have c1 := H 0 0 1 1 0 0
      have c2 := H 0 0 1 0 1 0
      have c3 := H 0 0 1 0 0 1
      have c4 := H 0 0 1 1 0 1
      have c5 := H 0 0 1 0 1 1
      clear H h
      ring_nf at a1 a2 a3 a4 a5 b1 b2 b3 b4 b5 c1 c2 c3 c4 c5
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · ext i j; fin_cases i <;> fin_cases j <;> simp [f0] <;> grind
      · ext i j; fin_cases i <;> fin_cases j <;> simp [f0] <;> grind
      · simp [f0]
  · rw [LinearMap.finrank_range_of_inj f0_inj]; simp
  · rintro ⟨A, B, c⟩
    constructor
    · rintro ⟨t, ht⟩ x u
      rw [← ht]
      simp [f1, D, F, Fx, Fu, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      ring
    · intro h
      have H := ext_iff' 1 A B c h
      refine ⟨![A 0 0, B 0 0], ?_⟩
      have a1 := H 1 0 0 1 0 0
      have a2 := H 1 0 0 0 1 0
      have a3 := H 1 0 0 0 0 1
      have a4 := H 1 0 0 1 1 0
      have a5 := H 1 0 0 1 0 1
      have a6 := H 1 0 0 0 1 1
      have b1 := H 0 1 0 1 0 0
      have b2 := H 0 1 0 0 1 0
      have b3 := H 0 1 0 0 0 1
      have b4 := H 0 1 0 1 1 0
      have b5 := H 0 1 0 0 1 1
      have b6 := H 0 1 0 1 0 1
      have c1 := H 0 0 1 1 0 0
      have c2 := H 0 0 1 0 1 0
      have c3 := H 0 0 1 0 0 1
      have c4 := H 0 0 1 1 0 1
      have c5 := H 0 0 1 0 1 1
      have c6 := H 0 0 1 1 1 0
      clear H h
      ring_nf at a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 c1 c2 c3 c4 c5 c6
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · ext i j; fin_cases i <;> fin_cases j <;> simp [f1] <;> grind
      · ext i j; fin_cases i <;> fin_cases j <;> simp [f1] <;> grind
      · simp [f1]; grind
  · rw [LinearMap.finrank_range_of_inj f1_inj]; simp
