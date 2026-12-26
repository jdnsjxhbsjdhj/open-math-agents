import OMAStatements.S_arxiv_2511_21014
import Mathlib

namespace OMA_Helpers

theorem comm_all {K A : Type*} [CommRing K] [Ring A] [Algebra K A]
    (q r : K) (h : q * r = 1) (x y z : A)
    (h1 : q • (x * y) - r • (y * x) = (q ^ 2 - r ^ 2) • z)
    (h2 : q • (z * x) - r • (x * z) = (q ^ 2 - r ^ 2) • y)
    (h3 : q • (y * z) - r • (z * y) = (q ^ 2 - r ^ 2) • x) (g : A)
    (hg : g = x ∨ g = y ∨ g = z) :
    g * (q ^ 2 • (x * x) + r ^ 2 • (y * y) + q ^ 2 • (z * z) - q • (x * (y * z))) =
    (q ^ 2 • (x * x) + r ^ 2 • (y * y) + q ^ 2 • (z * z) - q • (x * (y * z))) * g := by
  have e1 : y * x = q ^ 2 • (x * y) - (q * (q ^ 2 - r ^ 2)) • z := by
    rw [mul_smul, ← h1]
    match_scalars <;> grind
  have e2 : z * x = r ^ 2 • (x * z) + (r * (q ^ 2 - r ^ 2)) • y := by
    rw [mul_smul, ← h2]
    match_scalars <;> grind
  have e3 : z * y = q ^ 2 • (y * z) - (q * (q ^ 2 - r ^ 2)) • x := by
    rw [mul_smul, ← h3]
    match_scalars <;> grind
  have f1 : ∀ t, y * (x * t) = q ^ 2 • (x * (y * t)) - (q * (q ^ 2 - r ^ 2)) • (z * t) := by
    intro t
    rw [← mul_assoc, e1]
    simp only [sub_mul, smul_mul_assoc, mul_assoc]
  have f2 : ∀ t, z * (x * t) = r ^ 2 • (x * (z * t)) + (r * (q ^ 2 - r ^ 2)) • (y * t) := by
    intro t
    rw [← mul_assoc, e2]
    simp only [add_mul, smul_mul_assoc, mul_assoc]
  have f3 : ∀ t, z * (y * t) = q ^ 2 • (y * (z * t)) - (q * (q ^ 2 - r ^ 2)) • (x * t) := by
    intro t
    rw [← mul_assoc, e3]
    simp only [sub_mul, smul_mul_assoc, mul_assoc]
  rcases hg with rfl | rfl | rfl <;>
  · simp only [mul_add, mul_sub, add_mul, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc,
      e1, e2, e3, f1, f2, f3]
    match_scalars <;> grind

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_arxiv_2511_21014.main := by
  intro K A _ _ _ q r h x y z h1 h2 h3
  have hx : x ∈ Algebra.adjoin K ({x, y, z} : Set A) := Algebra.subset_adjoin (by simp)
  have hy : y ∈ Algebra.adjoin K ({x, y, z} : Set A) := Algebra.subset_adjoin (by simp)
  have hz : z ∈ Algebra.adjoin K ({x, y, z} : Set A) := Algebra.subset_adjoin (by simp)
  unfold OMA.S_arxiv_2511_21014.casimir
  constructor
  · exact sub_mem (add_mem (add_mem (Subalgebra.smul_mem _ (mul_mem hx hx) _)
      (Subalgebra.smul_mem _ (mul_mem hy hy) _)) (Subalgebra.smul_mem _ (mul_mem hz hz) _))
      (Subalgebra.smul_mem _ (mul_mem hx (mul_mem hy hz)) _)
  · rw [Subalgebra.mem_centralizer_iff]
    intro g hg
    have hle : Algebra.adjoin K ({x, y, z} : Set A) ≤ Subalgebra.centralizer K
        {q ^ 2 • (x * x) + r ^ 2 • (y * y) + q ^ 2 • (z * z) - q • (x * (y * z))} := by
      refine Algebra.adjoin_le ?_
      intro a ha
      rw [SetLike.mem_coe, Subalgebra.mem_centralizer_iff]
      intro b hb
      rw [Set.mem_singleton_iff.mp hb]
      exact (OMA_Helpers.comm_all q r h x y z h1 h2 h3 a (by simpa using ha)).symm
    exact ((Subalgebra.mem_centralizer_iff K).mp (hle hg) _ rfl).symm
