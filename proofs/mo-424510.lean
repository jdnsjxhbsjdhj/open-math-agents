import OMAStatements.S_mo_424510
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_424510

lemma core {A : Type} [Ring A] (a b c d : Bool) (zi wj zk wl d1 d2 : A)
    (h1 : sbr b c wj zk = d1) (h2 : sbr d a wl zi = d2)
    (h3 : sbr a c zi zk = 0) (h4 : sbr b d wj wl = 0) :
    sbr (xor a b) (xor c d) (zi * wj) (zk * wl)
      = zi * d1 * wl - sgn (xor a b) (xor c d) • (zk * d2 * wj) := by
  have e : zi * zk * (wj * wl) = (sgn a c • (zk * zi)) * (sgn b d • (wl * wj)) := by
    rw [sub_eq_zero.mp h3, sub_eq_zero.mp h4]
  subst h1 h2
  clear h3 h4
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [sbr, sgn, mul_sub, sub_mul, mul_add, add_mul, mul_assoc] at e ⊢ <;>
    simp [e] <;> abel

lemma core2 {A : Type} [Ring A] (a b c : Bool) (zi wj zk d1 : A)
    (h1 : sbr b c wj zk = d1) (h3 : sbr a c zi zk = 0) :
    sbr (xor a b) c (zi * wj) zk = zi * d1 := by
  have e : zi * zk * wj = (sgn a c • (zk * zi)) * wj := by
    rw [sub_eq_zero.mp h3]
  subst h1
  clear h3
  cases a <;> cases b <;> cases c <;>
    simp [sbr, sgn, mul_sub, sub_mul, mul_add, add_mul, mul_assoc] at e ⊢ <;>
    simp [e] <;> abel

abbrev E := Module.End ℚ (MvPolynomial (Fin 4) ℚ)
noncomputable def z (i : Fin 4) : E := LinearMap.mulLeft ℚ (MvPolynomial.X i)
noncomputable def w (i : Fin 4) : E := (MvPolynomial.pderiv (R := ℚ) i).toLinearMap

lemma wz (i j : Fin 4) : w i * z j - z j * w i = if i = j then 1 else 0 := by
  refine LinearMap.ext fun f => ?_
  split_ifs with h
  · subst h
    simp [w, z, Derivation.leibniz]
  · simp [w, z, Derivation.leibniz, MvPolynomial.pderiv_X_of_ne (Ne.symm h)]

lemma zz (i j : Fin 4) : z i * z j - z j * z i = 0 := by
  refine LinearMap.ext fun f => ?_
  simp [z]
  ring

lemma ww (i j : Fin 4) : w i * w j - w j * w i = 0 := by
  have h : ⁅MvPolynomial.pderiv (R := ℚ) i, MvPolynomial.pderiv (R := ℚ) j⁆ = 0 := by
    apply MvPolynomial.derivation_ext
    intro k
    simp [Derivation.commutator_apply, MvPolynomial.pderiv_X, Pi.single_apply, apply_ite]
  refine LinearMap.ext fun f => ?_
  have := congrArg (fun D => D f) h
  simpa [Derivation.commutator_apply, w] using this

noncomputable def Z : Fin 4 ⊕ Unit → Matrix (Fin 2) (Fin 2) E :=
  Sum.elim (fun i => !![z i, 0; 0, z i]) (fun _ => !![0, 1; 0, 0])
noncomputable def W : Fin 4 ⊕ Unit → Matrix (Fin 2) (Fin 2) E :=
  Sum.elim (fun i => !![w i, 0; 0, w i]) (fun _ => !![0, 0; 1, 0])

lemma ex : IsSupertwistor par Z W := by
  refine ⟨?_, ?_, ?_⟩
  · rintro (i | i) (j | j)
    · have := wz i j
      ext1 a b
      fin_cases a <;> fin_cases b <;> by_cases h : i = j <;>
        simp_all [sbr, sgn, par, Z, W]
    all_goals
      ext1 a b
      fin_cases a <;> fin_cases b <;> simp [sbr, sgn, par, Z, W]
  · rintro (i | i) (j | j)
    · have := zz i j
      ext1 a b
      fin_cases a <;> fin_cases b <;> simp_all [sbr, sgn, par, Z]
    all_goals
      ext1 a b
      fin_cases a <;> fin_cases b <;> simp [sbr, sgn, par, Z]
  · rintro (i | i) (j | j)
    · have := ww i j
      ext1 a b
      fin_cases a <;> fin_cases b <;> simp_all [sbr, sgn, par, W]
    all_goals
      ext1 a b
      fin_cases a <;> fin_cases b <;> simp [sbr, sgn, par, W]

end OMA_Helpers

open OMA.S_mo_424510 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_424510.main := by
  refine ⟨?_, ⟨Matrix (Fin 2) (Fin 2) E, inferInstance, inferInstance, Z, W, ex⟩⟩
  intro A ι _ _ _ p Z W h
  have H : ∀ i j k l, sbr (deg p i j) (deg p k l) (gen Z W i j) (gen Z W k l)
        = (if j = k then gen Z W i l else 0)
          - sgn (deg p i j) (deg p k l) • (if l = i then gen Z W k j else 0) := by
    intro i j k l
    have := core (p i) (p j) (p k) (p l) _ _ _ _ _ _ (h.1 j k) (h.1 l i) (h.2.1 i k) (h.2.2 j l)
    simpa [gen, deg, mul_ite, ite_mul] using this
  refine ⟨H, ?_, ?_⟩
  · intro i j k
    have := core2 (p i) (p j) (p k) _ _ _ _ (h.1 j k) (h.2.1 i k)
    simpa [gen, deg, mul_ite] using this
  · intro i j
    have h2 : ∀ k, gen Z W k k * gen Z W i j - gen Z W i j * gen Z W k k
        = (if k = i then gen Z W k j else 0) - (if j = k then gen Z W i k else 0) := by
      intro k
      simpa [sbr, sgn, deg] using H k k i j
    rw [Commute, SemiconjBy, ← sub_eq_zero, Finset.sum_mul, Finset.mul_sum,
      ← Finset.sum_sub_distrib, Finset.sum_congr rfl (fun k _ => h2 k)]
    simp
