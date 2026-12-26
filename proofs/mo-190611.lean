import OMAStatements.S_mo_190611
import Mathlib

section
open OMA.S_mo_190611

namespace OMA190611

instance {G : Z2CommAlg.{u} R} {p} : AddCommGroup (G.A p) := G.instACG p

instance {G : Z2CommAlg.{u} R} {p} : Module R (G.A p) := G.instMod p

lemma bdeg_add_two (n : ℕ) : bdeg (n + 2) = bdeg n := by
  simp [bdeg, show (2 : ZMod 2) = 0 from rfl]

lemma castSmul190611 {G : Z2CommAlg.{u} R} {p q : ZMod 2} (h : p = q) (r : R) (x : G.A p) :
    cast (congrArg G.A h) (r • x) = r • cast (congrArg G.A h) x := by
  subst h; rfl

lemma dblZero190611 {p q r : ZMod 2} (a b c : Polynomial ℚ) :
    (if p = 1 ∧ q + r + bdeg 1 = 1 then a * (if q = 1 ∧ r = 1 then b * c else 0) else 0) = 0 := by
  split_ifs <;> simp_all [bdeg]

noncomputable def scale190611 {n m : ℕ} (hdeg : bdeg n = bdeg m) (G : Z2CommAlg.{u} R) (c : R)
    (P : ShiftedPoissonStr n G) : ShiftedPoissonStr m G := by
  refine ⟨fun a b => c • cast (by rw [hdeg]) (P.br a b), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;>
    generalize bdeg m = d at * <;> subst hdeg <;>
    simp only [cast_eq, P.br_add_right, P.br_add_left, P.br_smul_right, P.br_smul_left, smul_add,
      smul_smul]
  · rw [mul_comm]
  · rw [mul_comm]
  · rw [P.skew, castSmul190611 (by ring), smul_comm]
  · rw [castSmul190611 (by ring), castSmul190611 (by ring), castSmul190611 (by ring),
      smul_comm _ (c * c), smul_comm _ (c * c), smul_comm _ (c * c), ← smul_add, ← smul_add,
      P.jacobi, smul_zero]
  · rw [P.leibniz, smul_add, G.smul_mul, G.mul_smul, castSmul190611 (by ring),
      castSmul190611 (by ring), smul_comm c]

lemma scaleInv190611 {n m : ℕ} (hdeg : bdeg n = bdeg m) (G : Z2CommAlg.{u} R) (c1 c2 : R)
    (hc : c2 * c1 = 1) (P : ShiftedPoissonStr n G) :
    scale190611 hdeg.symm G c2 (scale190611 hdeg G c1 P) = P := by
  cases P
  dsimp only [scale190611]
  congr 1
  funext p q a b
  rw [castSmul190611 (by rw [hdeg]), smul_smul, hc, one_smul, cast_cast, cast_eq]

end OMA190611

open OMA190611

theorem OMA.solution : type_of% @OMA.S_mo_190611.main :=
  ⟨bdeg_add_two, fun n G => by
    have h : μ * μinv = 1 := by
      unfold μ μinv; rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]
    have hdeg := (bdeg_add_two n).symm
    refine ⟨⟨scale190611 hdeg G μ, scale190611 hdeg.symm G μinv,
      scaleInv190611 hdeg G μ μinv ((mul_comm _ _).trans h), scaleInv190611 hdeg.symm G μinv μ h⟩,
      fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun G' P P' Q' f hQ' hlin => ?_⟩
    have hc : ∀ {s t} (e : s = t) (x : G.A s) (y : G'.A s),
        f s x = y ↔ f t (μ • cast (congrArg G.A e) x) = μ • cast (congrArg G'.A e) y := by
      intro s t e; subst e; intro x y
      rw [cast_eq, cast_eq, hlin, (IsUnit.of_mul_eq_one _ h).smul_left_cancel]
    exact forall₄_congr fun _ _ _ _ => by rw [hQ']; exact hc (by rw [hdeg]) _ _, by
    refine ⟨⟨fun _ => Polynomial ℚ, fun _ => inferInstance, fun _ => inferInstance, fun _ _ => 0, 0,
      by simp, by simp, by simp, by simp, by simp⟩,
      ⟨fun {p q} a b => if p = 1 ∧ q = 1 then a * b else 0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      fun Q h => by simpa using congrArg (Polynomial.eval 0) (@h 1 1 1 1)⟩ <;> intros <;>
      (try simp only [dblZero190611]) <;> split_ifs <;>
      simp_all [bdeg, mul_add, mul_comm, mul_left_comm]⟩

end
