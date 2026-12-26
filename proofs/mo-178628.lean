import OMAStatements.S_mo_178628
import Mathlib

open OMA.S_mo_178628

theorem OMA.solution : type_of% @OMA.S_mo_178628.main := by
  refine ⟨?_, ?_, ?_⟩
  · -- (1) Skew-symmetrization of a Hochschild 2-cocycle is a biderivation
    intro R _ B hB
    refine ⟨fun a => by simp [skewBracket], fun a b => by simp [skewBracket], ?_⟩
    intro a b c
    have h1 := hB a b c
    have h2 := hB b a c
    have h3 := hB b c a
    unfold skewBracket
    rw [mul_comm b a, mul_comm a c] at h2
    linear_combination h1 - h2 + h3
  · -- (2) Hochschild 2-coboundary is a 2-cocycle preserving the Poisson bracket
    intro R _ φ B
    refine ⟨?_, ?_⟩
    · intro a b c
      unfold hochCobound
      ring
    · intro a b
      unfold skewBracket hochCobound
      ring
  · -- (3) Order-h^2 Jacobi identity from antisymmetrization (B2 cancels)
    intro R _ P B2 hP hPn hB2 hassoc a b c
    have h1 := hassoc a b c
    have h2 := hassoc b c a
    have h3 := hassoc c a b
    have h4 := hassoc a c b
    have h5 := hassoc c b a
    have h6 := hassoc b a c
    have hsum : (P (P a b) c - P a (P b c)) + (P (P b c) a - P b (P c a)) +
        (P (P c a) b - P c (P a b)) - (P (P a c) b - P a (P c b)) -
        (P (P c b) a - P c (P b a)) - (P (P b a) c - P b (P a c)) = 0 := by
      rw [h1, h2, h3, h4, h5, h6]
      have e1 : B2 c b = B2 b c := hB2 b c
      have e2 : B2 b a = B2 a b := hB2 a b
      have e3 : B2 a c = B2 c a := hB2 c a
      have e4 : B2 (a * b) c = B2 c (a * b) := hB2 c (a * b)
      have e5 : B2 (b * c) a = B2 a (b * c) := hB2 a (b * c)
      have e6 : B2 (c * a) b = B2 b (c * a) := hB2 b (c * a)
      have e7 : B2 (a * c) b = B2 b (c * a) := by rw [mul_comm a c, e6]
      have e8 : B2 (c * b) a = B2 a (b * c) := by rw [mul_comm c b, e5]
      have e9 : B2 (b * a) c = B2 c (a * b) := by rw [mul_comm b a, e4]
      have f1 : B2 b (a * c) = B2 b (c * a) := by rw [mul_comm a c]
      have f2 : B2 c (b * a) = B2 c (a * b) := by rw [mul_comm b a]
      have f3 : B2 a (c * b) = B2 a (b * c) := by rw [mul_comm c b]
      rw [e1, e2, e3, e4, e5, e6, e7, e8, e9, f1, f2, f3]
      ring
    have s1 : P a (P b c) = -P (P b c) a := hP (P b c) a
    have s2 : P b (P c a) = -P (P c a) b := hP (P c a) b
    have s3 : P c (P a b) = -P (P a b) c := hP (P a b) c
    have s4 : P (P a c) b = -P (P c a) b := by rw [hP c a, hPn]
    have s5 : P (P c b) a = -P (P b c) a := by rw [hP b c, hPn]
    have s6 : P (P b a) c = -P (P a b) c := by rw [hP a b, hPn]
    have s7 : P a (P c b) = P (P b c) a := by rw [hP (P c b) a, s5, neg_neg]
    have s8 : P c (P b a) = P (P a b) c := by rw [hP (P b a) c, s6, neg_neg]
    have s9 : P b (P a c) = P (P c a) b := by rw [hP (P a c) b, s4, neg_neg]
    rw [s1, s2, s3, s4, s5, s6, s7, s8, s9] at hsum
    linear_combination hsum
