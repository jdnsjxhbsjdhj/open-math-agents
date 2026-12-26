import OMAStatements.S_mo_266011
import Mathlib

namespace OMA_H_S
open MvPolynomial MonomialOrder
variable {k : Type} [Field k]

lemma bw {a b} {p : MvPolynomial (Fin 4) k} :
    IsWeightedHomogeneous ![1,1,0,0] p a ∧ IsWeightedHomogeneous ![0,0,1,1] p b ↔
      ∀ d ∈ p.support, d 0 + d 1 = a ∧ d 2 + d 3 = b := by
  simp [IsWeightedHomogeneous, Finsupp.weight_eq_sum, Fin.sum_univ_four, imp_and, forall_and]

lemma low {w : Fin 4 → ℕ} {F g : MvPolynomial (Fin 4) k} {a} (hF : IsWeightedHomogeneous w F 3)
    (h : IsWeightedHomogeneous w g a) (ha : a < 3) : F ∣ g → g = 0 := by
  rintro ⟨c, rfl⟩
  by_contra hne
  have := h (lex.coeff_degree_ne_zero_iff.2 hne)
  rw [lex.degree_mul' hne, map_add,
    hF (lex.coeff_degree_ne_zero_iff.2 (left_ne_zero_of_mul hne))] at this
  omega

end OMA_H_S

open MvPolynomial OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_mo_266011.main := by
  intro k _ f₀ f₁ f₂ f₃ h0 h1 h2 h3 _ hf3 F bihom I
  have e : ∀ f : MvPolynomial (Fin 4) k, (∀ d ∈ f.support, d 0 = 0 ∧ d 1 = 0 ∧ d 2 + d 3 = 3) →
      ∀ d ∈ f.support, d 0 + d 1 = 0 ∧ d 2 + d 3 = 3 := fun f hf d hd => by have := hf d hd; omega
  obtain ⟨a0, b0⟩ := bw.2 (e _ h0)
  obtain ⟨a1, b1⟩ := bw.2 (e _ h1)
  obtain ⟨a2, b2⟩ := bw.2 (e _ h2)
  obtain ⟨a3, b3⟩ := bw.2 (e _ h3)
  have x := isWeightedHomogeneous_X k ![1,1,0,0]
  have y := isWeightedHomogeneous_X k ![0,0,1,1]
  have wF :=
    ((((x 0).pow 3).mul a0).add ((((x 0).pow 2).mul (x 1)).mul a1)).add
      (((x 0).mul ((x 1).pow 2)).mul a2) |>.add (((x 1).pow 3).mul a3)
  have z : aeval (Function.update (X (R := k)) 0 0) f₃ ≠ 0 := by
    convert hf3
    conv_rhs => rw [← aeval_X_left_apply f₃]
    refine eval₂Hom_congr' rfl (fun j hj _ => Function.update_of_ne ?_ _ _) rfl
    rintro rfl
    obtain ⟨d, hd, hjd⟩ := mem_vars 0 |>.1 hj
    simp [(h3 d hd).1] at hjd
  have pX0 : Prime (X 0 : MvPolynomial (Fin 4) k) := X_prime
  have cancel : ∀ (N : ℕ) (g : MvPolynomial (Fin 4) k), X 0 ^ N * g ∈ I → F ∣ g := by
    intro N g hg
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 hg
    obtain ⟨e, he⟩ := pX0.pow_dvd_of_dvd_mul_left N (fun ⟨c, hc⟩ => z (by
      simpa [F, X_ne_zero] using congrArg (aeval (Function.update (X (R := k)) 0 0)) hc)) ⟨g, hc.symm⟩
    exact ⟨e, mul_left_cancel₀ (pow_ne_zero N pX0.ne_zero) (by rw [hc, he]; ring)⟩
  refine ⟨?_, fun m r₁ r₂ hr₁ hr₂ ⟨N, hN⟩ =>
    sub_eq_zero.1 (low wF ((bw.2 hr₁).1.sub (bw.2 hr₂).1) (by omega) (cancel N _ hN)), ?_, by omega⟩
  · intro m hm d₀ d₁ P Q hP hQ ⟨N, hN⟩
    have E : X 1 ^ d₁ * P = X 0 ^ d₀ * Q := by
      simpa [X_ne_zero, sub_eq_zero] using low
        (((((y 0).pow 3).mul b0).add ((((y 0).pow 2).mul (y 1)).mul b1)).add
          (((y 0).mul ((y 1).pow 2)).mul b2) |>.add (((y 1).pow 3).mul b3))
        ((((y 0).mul (y 1)).pow N).mul (((y 1).pow d₁).mul (bw.2 hP).2 |>.sub
          (((y 0).pow d₀).mul (bw.2 hQ).2))) (by simp; omega) (Ideal.mem_span_singleton.1 hN)
    obtain ⟨r, rfl⟩ := pX0.pow_dvd_of_dvd_mul_left d₀
      (mt pX0.dvd_of_dvd_pow (by simp)) ⟨Q, E⟩
    refine ⟨r, ?_, 0, by simp, by
      simp [mul_left_cancel₀ (pow_ne_zero d₀ pX0.ne_zero) (E.symm.trans (mul_left_comm _ _ _))]⟩
    intro d hd
    have := hP (Finsupp.single 0 d₀ + d)
      (by simpa [X_pow_eq_monomial, coeff_monomial_mul] using hd)
    simp at this
    omega
  · intro m hm
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
    have Px := ((x 2).pow n).mul ((x 1).mul ((x 0).mul a2 |>.add ((x 1).mul a3)))
    refine ⟨2, 1, _, _, bw.1 ⟨Px, by
      simpa using ((y 2).pow n).mul ((y 1).mul ((y 0).mul b2 |>.add ((y 1).mul b3)))⟩,
      bw.1 ⟨(((x 2).pow n).mul ((x 0).mul a0 |>.add ((x 1).mul a1))).neg, by
      simpa using (((y 2).pow n).mul ((y 0).mul b0 |>.add ((y 1).mul b1))).neg⟩,
      Ideal.mem_span_singleton.2 ⟨X 2 ^ n, by simp only [F]; ring⟩, fun ⟨r, hr, N, hN⟩ => z ?_⟩
    simpa [X_ne_zero] using congrArg (aeval (Function.update (X (R := k)) 0 0))
      (sub_eq_zero.1 (low wF (Px.sub (((x 0).pow 2).mul (bw.2 hr).1)) (by simp) (cancel N _ hN)))
