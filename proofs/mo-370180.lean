import OMAStatements.S_mo_370180
import Mathlib

namespace OMA_Helpers
open MvPolynomial OMA.S_mo_370180

lemma pcomm (h : Obs) : pderiv (1 : Fin 2) (pderiv 0 h) = pderiv 0 (pderiv 1 h) := by
  have := Derivation.congr_fun (MvPolynomial.derivation_ext (D₁ := ⁅pderiv (R := ℂ) (1 : Fin 2), pderiv 0⁆) (D₂ := 0)
    (by intro i; fin_cases i <;> simp [Derivation.commutator_apply, pderiv_X, Pi.single_apply])) h
  simpa [Derivation.commutator_apply, sub_eq_zero] using this

lemma preQ_apply (c : ℂ) (f φ : Obs) :
    preQ c f φ = c • pb f φ + (f - X 1 * pderiv 1 f) * φ := rfl

lemma part1 (c : ℂ) (d : ℕ) : IsDirac c d (preQ c) := by
  refine ⟨?_, ?_⟩
  · refine LinearMap.ext fun φ => ?_
    rw [preQ_apply]
    simp [pb]
  · intro f g _ _
    refine LinearMap.ext fun φ => ?_
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply, preQ_apply, pb,
      smul_eq_C_mul, map_add, map_sub, Derivation.leibniz, smul_eq_mul, pderiv_C, pcomm,
      pderiv_X_self, pderiv_X_of_ne (show (1 : Fin 2) ≠ 0 by decide)]
    ring

lemma part2 (c : ℂ) : ¬ Irred (preQ c (X 0)) (preQ c (X 1)) := by
  intro h
  obtain ⟨z, hz⟩ := h (LinearMap.mulLeft ℂ (X 1 : Obs) + c • (pderiv (R := ℂ) (0 : Fin 2)).toLinearMap) (by
      refine LinearMap.ext fun φ => ?_
      simp only [LinearMap.add_apply, Module.End.mul_apply, LinearMap.smul_apply, preQ_apply, pb,
        LinearMap.mulLeft_apply, Derivation.coeFn_coe,
        smul_eq_C_mul, map_add, map_sub, Derivation.leibniz, smul_eq_mul, pderiv_C, pcomm,
        pderiv_X_self, pderiv_X_of_ne (show (1 : Fin 2) ≠ 0 by decide),
        pderiv_X_of_ne (show (0 : Fin 2) ≠ 1 by decide), map_zero, Derivation.map_one_eq_zero]
      ring) (by
      refine LinearMap.ext fun φ => ?_
      simp only [LinearMap.add_apply, Module.End.mul_apply, LinearMap.smul_apply, preQ_apply, pb,
        LinearMap.mulLeft_apply, Derivation.coeFn_coe,
        smul_eq_C_mul, map_add, map_sub, Derivation.leibniz, smul_eq_mul, pderiv_C, pcomm,
        pderiv_X_self, pderiv_X_of_ne (show (1 : Fin 2) ≠ 0 by decide),
        pderiv_X_of_ne (show (0 : Fin 2) ≠ 1 by decide), map_zero, Derivation.map_one_eq_zero]
      ring)
  have h1 := LinearMap.congr_fun hz 1
  simp [Module.algebraMap_end_apply, smul_eq_C_mul] at h1
  have h2 := congrArg (MvPolynomial.eval (fun _ => (0 : ℂ))) h1
  have h3 := congrArg (MvPolynomial.eval (fun _ => (1 : ℂ))) h1
  simp at h2 h3
  rw [← h2] at h3
  exact one_ne_zero h3

lemma part4 (c : ℂ) (hc : c ≠ 0) :
    Irred (LinearMap.mulLeft ℂ (Polynomial.X : Polynomial ℂ)) ((-c) • (Polynomial.derivative : Module.End ℂ (Polynomial ℂ))) := by
  intro T hx hp
  have h1 : ∀ f, T (Polynomial.X * f) = Polynomial.X * T f := fun f => LinearMap.congr_fun hx f
  have h2 := LinearMap.congr_fun hp 1
  simp [hc] at h2
  have h3 := Polynomial.eq_C_of_natDegree_eq_zero h2
  refine ⟨(T 1).coeff 0, ?_⟩
  refine Polynomial.lhom_ext' fun n => LinearMap.ext_ring ?_
  have : ∀ n : ℕ, T (Polynomial.X ^ n) = Polynomial.X ^ n * T 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', h1, ih, mul_assoc]
  simp only [LinearMap.comp_apply, Polynomial.monomial_one_right_eq_X_pow, this,
    Module.algebraMap_end_apply, Polynomial.smul_eq_C_mul]
  rw [← h3, mul_comm]

lemma pbf (a b a' b' : ℕ) : pb (X 0 ^ a * X 1 ^ b) (X 0 ^ a' * X 1 ^ b') =
      ((a : Obs) * X 0 ^ (a-1) * X 1 ^ b) * ((b' : Obs) * X 0 ^ a' * X 1 ^ (b'-1))
      - ((b : Obs) * X 0 ^ a * X 1 ^ (b-1)) * ((a' : Obs) * X 0 ^ (a'-1) * X 1 ^ b') := by
  simp only [pb, Derivation.leibniz, Derivation.leibniz_pow, pderiv_X_self, smul_eq_mul, nsmul_eq_mul,
    pderiv_X_of_ne (show (1 : Fin 2) ≠ 0 by decide),
    pderiv_X_of_ne (show (0 : Fin 2) ≠ 1 by decide)]
  ring

lemma dg (a b : ℕ) (h : a + b ≤ 3) : (X 0 ^ a * X 1 ^ b : Obs).totalDegree ≤ 3 := by
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_X_pow, totalDegree_X_pow]; exact h

section
variable {A : Type} [Ring A] [Algebra ℂ A]

lemma scal {x y : A} (hI : Irred x y) {T S u v : A} (h1 : T * x - x * T = u) (h1' : S * x - x * S = u)
    (h2 : T * y - y * T = v) (h2' : S * y - y * S = v) : ∃ z : ℂ, T = S + z • 1 := by
  obtain ⟨z, hz⟩ := hI (T - S)
    (by rw [sub_mul, mul_sub, ← sub_eq_zero, ← sub_eq_zero.2 (h1.trans h1'.symm)]; abel)
    (by rw [sub_mul, mul_sub, ← sub_eq_zero, ← sub_eq_zero.2 (h2.trans h2'.symm)]; abel)
  exact ⟨z, by rw [← Algebra.algebraMap_eq_smul_one, ← hz]; abel⟩

lemma kill {c k : ℂ} (hc : c ≠ 0) (hk : k ≠ 0) {T S H : A} (hT : ∃ z : ℂ, T = S + z • 1)
    (h1 : T * H - H * T = c • k • T) (h2 : S * H - H * S = c • k • S) : T = S := by
  obtain ⟨z, hT⟩ := hT
  have e : c • k • T = c • k • S := by
    rw [← h1, ← h2, hT]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    abel
  exact smul_right_injective A hk (smul_right_injective A hc e)

lemma ids (c : ℂ) (x y H U V : A) (R : x * y = y * x + c • 1) (hH : H = y * x + (c / 2) • 1)
    (hU : U = y * (x * x) + c • x) (hV : V = y * (y * x) + c • y) :
    ((x*x)*x - x*(x*x) = c • (0:ℂ) • 1 ∧ (x*x)*y - y*(x*x) = c • (2:ℂ) • x) ∧
    ((y*y)*x - x*(y*y) = c • (-2:ℂ) • y ∧ (y*y)*y - y*(y*y) = c • (0:ℂ) • 1) ∧
    (x*x)*(y*y) - (y*y)*(x*x) = c • (4:ℂ) • H ∧
    ((x*x)*H - H*(x*x) = c • (2:ℂ) • (x*x) ∧ (y*y)*H - H*(y*y) = c • (-2:ℂ) • (y*y)) ∧
    ((x*x*x)*x - x*(x*x*x) = c • (0:ℂ) • 1 ∧ (x*x*x)*y - y*(x*x*x) = c • (3:ℂ) • (x*x) ∧
      (x*x*x)*H - H*(x*x*x) = c • (3:ℂ) • (x*x*x)) ∧
    ((y*y*y)*x - x*(y*y*y) = c • (-3:ℂ) • (y*y) ∧ (y*y*y)*y - y*(y*y*y) = c • (0:ℂ) • 1 ∧
      (y*y*y)*H - H*(y*y*y) = c • (-3:ℂ) • (y*y*y)) ∧
    (U*x - x*U = c • (-1:ℂ) • (x*x) ∧ U*y - y*U = c • (2:ℂ) • H ∧ U*H - H*U = c • (1:ℂ) • U) ∧
    (V*x - x*V = c • (-2:ℂ) • H ∧ V*y - y*V = c • (1:ℂ) • (y*y) ∧ V*H - H*V = c • (-1:ℂ) • V) ∧
    (x*x*x)*(y*y*y) - (y*y*y)*(x*x*x) = (3:ℂ) • (U*V - V*U) + (3*c^3) • 1 := by
  have R' : ∀ w, x * (y * w) = y * (x * w) + c • w := by
    intro w
    rw [← mul_assoc, R, add_mul, mul_assoc, smul_mul_assoc, one_mul]
  subst hH hU hV
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩ <;>
  · simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
      mul_assoc, smul_add, R, R']
    module

set_option maxHeartbeats 1600000 in
lemma part3 [Nontrivial A] (c : ℂ) (hc : c ≠ 0) (Q : Obs →ₗ[ℂ] A) (hQ : IsDirac c 3 Q) :
    ¬ Irred (Q (X 0)) (Q (X 1)) := by
  intro hI
  obtain ⟨hQ1, hQ⟩ := hQ
  obtain ⟨M, hM⟩ : ∃ M : ℕ → ℕ → A, ∀ a b, M a b = Q (X 0 ^ a * X 1 ^ b) := ⟨_, fun _ _ => rfl⟩
  have K : ∀ (a b a' b' : ℕ) (k : ℂ) (m n : ℕ), a + b ≤ 3 → a' + b' ≤ 3 →
      (((a : Obs) * X 0 ^ (a-1) * X 1 ^ b) * ((b' : Obs) * X 0 ^ a' * X 1 ^ (b'-1))
      - ((b : Obs) * X 0 ^ a * X 1 ^ (b-1)) * ((a' : Obs) * X 0 ^ (a'-1) * X 1 ^ b') : Obs) = C k * (X 0 ^ m * X 1 ^ n) →
      M a b * M a' b' - M a' b' * M a b = c • k • M m n := by
    intro a b a' b' k m n h h' e
    rw [hM, hM, hM, hQ _ _ (dg a b h) (dg a' b' h'), pbf, e, ← smul_eq_C_mul, map_smul]
  have ex : Q (X 0) = M 1 0 := by simp [hM]
  have ey : Q (X 1) = M 0 1 := by simp [hM]
  have e1 : M 0 0 = 1 := by simpa [hM] using hQ1
  rw [ex, ey] at hI
  have hxy := K 1 0 0 1 1 0 0 (by simp) (by simp) (by simp)
  have a1 := K 2 0 1 0 0 0 0 (by simp) (by simp) (by simp)
  have a2 := K 2 0 0 1 2 1 0 (by simp) (by simp) (by simp [map_ofNat])
  have b1 := K 0 2 1 0 (-2) 0 1 (by simp) (by simp) (by simp [map_ofNat])
  have b2 := K 0 2 0 1 0 0 0 (by simp) (by simp) (by simp)
  have h1 := K 2 0 0 2 4 1 1 (by simp) (by simp) (by simp [map_ofNat]; ring)
  have a3 := K 2 0 1 1 2 2 0 (by simp) (by simp) (by simp [map_ofNat]; ring)
  have b3 := K 0 2 1 1 (-2) 0 2 (by simp) (by simp) (by simp [map_ofNat]; ring)
  have c1 := K 3 0 1 0 0 0 0 (by simp) (by simp) (by simp)
  have c2 := K 3 0 0 1 3 2 0 (by simp) (by simp) (by simp [map_ofNat])
  have c3 := K 3 0 1 1 3 3 0 (by simp) (by simp) (by simp [map_ofNat]; ring)
  have d1 := K 0 3 1 0 (-3) 0 2 (by simp) (by simp) (by simp [map_ofNat])
  have d2 := K 0 3 0 1 0 0 0 (by simp) (by simp) (by simp)
  have d3 := K 0 3 1 1 (-3) 0 3 (by simp) (by simp) (by simp [map_ofNat]; ring)
  have f1 := K 2 1 1 0 (-1) 2 0 (by simp) (by simp) (by simp)
  have f2 := K 2 1 0 1 2 1 1 (by simp) (by simp) (by simp [map_ofNat]; try ring)
  have f3 := K 2 1 1 1 1 2 1 (by simp) (by simp) (by simp; ring)
  have g1 := K 1 2 1 0 (-2) 1 1 (by simp) (by simp) (by simp [map_ofNat]; try ring)
  have g2 := K 1 2 0 1 1 0 2 (by simp) (by simp) (by simp)
  have g3 := K 1 2 1 1 (-1) 1 2 (by simp) (by simp) (by simp; ring)
  have m1 := K 3 0 0 3 9 2 2 (by simp) (by simp) (by simp [map_ofNat]; ring)
  have m2 := K 2 1 1 2 3 2 2 (by simp) (by simp) (by simp [map_ofNat]; ring)
  rw [e1] at hxy a1 b2 c1 d2
  clear K hQ hQ1 ex ey e1 hM Q
  rw [one_smul, sub_eq_iff_eq_add'] at hxy
  obtain ⟨⟨A1, A2⟩, ⟨B1, B2⟩, H1, ⟨A3, B3⟩, ⟨C1, C2, C3⟩, ⟨D1, D2, D3⟩, ⟨F1, F2, F3⟩, ⟨G1, G2, G3⟩, E⟩ :=
    ids c (M 1 0) (M 0 1) _ _ _ hxy rfl rfl rfl
  obtain ⟨α, hα⟩ := scal hI a1 A1 a2 A2
  obtain ⟨β, hβ⟩ := scal hI b1 B1 b2 B2
  have hH := smul_right_injective A (by norm_num : (4 : ℂ) ≠ 0) (smul_right_injective A hc (h1.symm.trans
    (Eq.trans (by
      rw [hα, hβ]
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
      module) H1)))
  rw [← hH] at A3 B3 C3 D3 F2 F3 G1 G3
  have hA := kill hc two_ne_zero ⟨α, hα⟩ a3 A3
  have hB := kill hc (by norm_num) ⟨β, hβ⟩ b3 B3
  rw [hA] at c2 f1
  rw [hB] at d1 g2
  have hC := kill hc three_ne_zero (scal hI c1 C1 c2 C2) c3 C3
  have hD := kill hc (by norm_num) (scal hI d1 D1 d2 D2) d3 D3
  have hU := kill hc one_ne_zero (scal hI f1 F1 f2 F2) f3 F3
  have hV := kill hc (by norm_num) (scal hI g1 G1 g2 G2) g3 G3
  rw [← hC, ← hD, ← hU, ← hV, m1, m2] at E
  have E' : (3 * c ^ 3) • (1 : A) = 0 := by
    have : (3 * c ^ 3) • (1 : A) = (c • (9:ℂ) • M 2 2) - (3:ℂ) • c • (3:ℂ) • M 2 2 := by rw [E]; abel
    rw [this]; module
  rcases smul_eq_zero.1 E' with h | h
  · simp [hc] at h
  · exact one_ne_zero h
end
end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_370180.main := by
  refine ⟨OMA_Helpers.part1, OMA_Helpers.part2, ?_, ?_⟩
  · intro A _ _ _ c hc Q hQ
    exact OMA_Helpers.part3 c hc Q hQ
  · intro c hc
    refine ⟨OMA_Helpers.part4 c hc, ?_⟩
    rintro ⟨Q, hQ, h0, h1⟩
    refine OMA_Helpers.part3 c hc Q hQ ?_
    rw [h0, h1]
    exact OMA_Helpers.part4 c hc
