import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @drdedge

/-!
# Polynomial congruences for a simultaneous weight-two lift

Fix a finite family of cusp forms. At each depth take a possibly
different integral combination and test the normalisation, Euler
recurrences, multiplicativity and finitely many prime traces up to
that depth. At depth s, the difference between the two sides of
each equation must be an integer multiple of 3^s.

The coefficient maps are linear in the chosen weights. Consequently
these tests form a system of polynomial equations of degree at most
two. A polynomial solvability principle gives a single complex
combination satisfying all equations exactly.
-/

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R1_H3_R1

open Filter NumberField UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup MeasureTheory
open scoped Classical Topology ModularForm MatrixGroups UpperHalfPlane nonZeroDivisors Manifold
noncomputable section

/-- At each precision only a finite list of equations is required. -/
def H1 : Prop :=
  letI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let eig (M : ℕ) (h : CuspForm ((Gamma0 M).map (mapGL ℝ)) 2) : Prop :=
    let c := fun n => (qExpansion 1 h).coeff n
    c 1 = 1 ∧ (∀ m n : ℕ, m.Coprime n → c (m * n) = c m * c n) ∧
    (∀ p : ℕ, p.Prime → ¬ p ∣ M → ∀ k : ℕ,
      c (p ^ (k + 2)) = c p * c (p ^ (k + 1)) - (p : ℂ) * c (p ^ k)) ∧
    (∀ p : ℕ, p.Prime → p ∣ M → ∀ k : ℕ, c (p ^ (k + 1)) = c p * c (p ^ k))
  ∀ (W : WeierstrassCurve ℤ), W.Δ ≠ 0 → IsCoprime W.c₄ W.Δ →
    (¬ ∃ x : ℚ, 3 * x ^ 4 + (W.b₂ : ℚ) * x ^ 3 + 3 * (W.b₄ : ℚ) * x ^ 2 +
      3 * (W.b₆ : ℚ) * x + (W.b₈ : ℚ) = 0) →
    let N : ℕ := ∏ p ∈ W.Δ.natAbs.primeFactors, p
    let ap (p : ℕ) : ℤ := (p : ℤ) + 1 - Nat.card (W.map (Int.castRingHom (ZMod p))).toAffine.Point
    (∃ M : ℕ, 0 < M ∧ M ∣ N ∧
      ∃ g : CuspForm ((Gamma0 M).map (mapGL ℝ)) 2,
        eig M g ∧ (∀ n : ℕ, IsIntegral ℤ ((qExpansion 1 g).coeff n)) ∧
        ∃ (A : Subring ℂ) (hA : ∀ n : ℕ, (qExpansion 1 g).coeff n ∈ A)
          (φ : A →+* AlgebraicClosure (ZMod 3)),
          ∀ p : ℕ, p.Prime → ¬ p ∣ 3 * N →
            φ ⟨(qExpansion 1 g).coeff p, hA p⟩ = (ap p : AlgebraicClosure (ZMod 3))) →
    ∃ (d : ℕ) (F : Fin d → CuspForm ((Gamma0 N).map (mapGL ℝ)) 2),
      ∀ s : ℕ, ∃ z : Fin d → ℤ,
        let c := fun n => ∑ i, (z i : ℂ) * (qExpansion 1 (F i)).coeff n
        let ok := fun a : ℂ => ∃ b : ℤ, a = (3 : ℂ)^s*(b : ℂ)
        ok (c 1-1) ∧
        (∀ m n : ℕ, m ≤ s → n ≤ s → m.Coprime n → ok (c (m*n)-c m*c n)) ∧
        (∀ p k : ℕ, p ≤ s → k ≤ s → p.Prime → ¬ p ∣ N →
          ok (c (p^(k+2))-(c p*c (p^(k+1))-(p : ℂ)*c (p^k)))) ∧
        (∀ p k : ℕ, p ≤ s → k ≤ s → p.Prime → p ∣ N →
          ok (c (p^(k+1))-c p*c (p^k))) ∧
        ∀ p : ℕ, p ≤ s → p.Prime → ¬ p ∣ 3*N → ok (c p-(ap p : ℂ))

/-- Exact solvability from integral solutions to increasing systems
of polynomial congruences. -/
def H2 : Prop :=
  ∀ (d : ℕ) (I : Type) (r : I → ℕ) (P : I → MvPolynomial (Fin d) ℂ)
    (m : ℕ), 2 ≤ m →
    (∀ n : ℕ, ∃ x : Fin d → ℤ, ∀ i, r i ≤ n →
      ∃ z : ℤ, MvPolynomial.eval (fun j => (x j : ℂ)) (P i) = (m : ℂ)^n*(z : ℂ)) →
    ∃ x : Fin d → ℂ, ∀ i, MvPolynomial.eval x (P i) = 0

open MvPolynomial

set_option maxHeartbeats 1800000 in
theorem main : H1 → H2 → OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R1.H3 := by
  intro hmod hpoly W hd hc hir N ap hg
  obtain ⟨d,F,hF⟩ := hmod W hd hc hir hg
  let c (n : ℕ) : MvPolynomial (Fin d) ℂ :=
    ∑ i, X i * C ((qExpansion 1 (F i)).coeff n)
  have hcval (x : Fin d → ℂ) (n : ℕ) :
      eval x (c n) = ∑ i, x i * (qExpansion 1 (F i)).coeff n := by
    simp [c]
  let I := Unit ⊕ (ℕ × ℕ) ⊕ (ℕ × ℕ) ⊕ (ℕ × ℕ) ⊕ ℕ
  let bound (u : ℕ × ℕ) := max u.1 u.2
  let r : I → ℕ := Sum.elim (fun _ => 0)
    (Sum.elim bound (Sum.elim bound (Sum.elim bound id)))
  let M (u : ℕ × ℕ) := if u.1.Coprime u.2 then c (u.1*u.2)-c u.1*c u.2 else 0
  let G (u : ℕ × ℕ) := if u.1.Prime ∧ ¬ u.1 ∣ N then
    c (u.1^(u.2+2))-(c u.1*c (u.1^(u.2+1))-C (u.1 : ℂ)*c (u.1^u.2)) else 0
  let B (u : ℕ × ℕ) := if u.1.Prime ∧ u.1 ∣ N then
    c (u.1^(u.2+1))-c u.1*c (u.1^u.2) else 0
  let A (p : ℕ) := if p.Prime ∧ ¬ p ∣ 3*N then c p - C (ap p : ℂ) else 0
  let P : I → MvPolynomial (Fin d) ℂ := Sum.elim (fun _ => c 1-1)
    (Sum.elim M (Sum.elim G (Sum.elim B A)))
  obtain ⟨x,hx⟩ := hpoly d I r P 3 (by decide) (by
    intro s
    obtain ⟨z,h1,hM,hG,hB,hA⟩ := hF s
    let v := fun i => (z i : ℂ)
    refine ⟨z,?_⟩
    rintro (_|⟨m,n⟩|⟨p,k⟩|⟨p,k⟩|p) hi
    · change ∃ b : ℤ, eval v (c 1-1) = (3 : ℂ)^s*(b : ℂ)
      rw [map_sub,map_one,hcval]
      exact h1
    · change max m n ≤ s at hi
      change ∃ b : ℤ, eval v (M (m,n)) = (3 : ℂ)^s*(b : ℂ)
      by_cases h : m.Coprime n
      · simp only [M,if_pos h,map_sub,map_mul,hcval]
        exact hM m n (max_le_iff.mp hi).1 (max_le_iff.mp hi).2 h
      · exact ⟨0,by simp [M,h]⟩
    · change max p k ≤ s at hi
      change ∃ b : ℤ, eval v (G (p,k)) = (3 : ℂ)^s*(b : ℂ)
      by_cases h : p.Prime ∧ ¬ p ∣ N
      · simp only [G,if_pos h,map_sub,map_mul,eval_C,hcval]
        exact hG p k (max_le_iff.mp hi).1 (max_le_iff.mp hi).2 h.1 h.2
      · exact ⟨0,by simp only [G,if_neg h,map_zero,Int.cast_zero,mul_zero]⟩
    · change max p k ≤ s at hi
      change ∃ b : ℤ, eval v (B (p,k)) = (3 : ℂ)^s*(b : ℂ)
      by_cases h : p.Prime ∧ p ∣ N
      · simp only [B,if_pos h,map_sub,map_mul,hcval]
        exact hB p k (max_le_iff.mp hi).1 (max_le_iff.mp hi).2 h.1 h.2
      · exact ⟨0,by simp only [B,if_neg h,map_zero,Int.cast_zero,mul_zero]⟩
    · change ∃ b : ℤ, eval v (A p) = (3 : ℂ)^s*(b : ℂ)
      by_cases h : p.Prime ∧ ¬ p ∣ 3*N
      · simp only [A,if_pos h,map_sub,eval_C,hcval]
        exact hA p hi h.1 h.2
      · exact ⟨0,by simp only [A,if_neg h,map_zero,Int.cast_zero,mul_zero]⟩)
  let f := ∑ i, x i • F i
  have hN : 0 < N := Finset.prod_pos (fun q hq => (Nat.prime_of_mem_primeFactors hq).pos)
  letI : NeZero N := ⟨hN.ne'⟩
  let Γ := (Gamma0 N).map (mapGL ℝ)
  have hΓ : (1 : ℝ) ∈ Γ.strictPeriods := by
    have h := ((Gamma0 N).map (mapGL ℝ)).strictWidthInfty_mem_strictPeriods
    rwa [strictWidthInfty_Gamma0 N] at h
  let V := CuspForm Γ 2
  let l (j : ℕ) : V →ₗ[ℂ] ℂ := {
    toFun := fun f => (qExpansion 1 f).coeff j
    map_add' := by
      intro u v
      change (qExpansion 1 (⇑u + ⇑v)).coeff j = _
      rw [ModularForm.qExpansion_add one_pos hΓ u v]
      simp
    map_smul' := by
      intro a u
      change (qExpansion 1 (a • ⇑u)).coeff j = _
      rw [ModularForm.qExpansion_smul one_pos hΓ a u]
      simp }
  have hcf (n : ℕ) : eval x (c n) = (qExpansion 1 f).coeff n := by
    rw [hcval]
    change _ = l n (∑ i, x i • F i)
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by simp only [map_smul, smul_eq_mul] <;> rfl
  refine ⟨f,⟨?_,?_,?_,?_⟩,?_⟩
  · have h := hx (.inl ())
    change eval x (c 1-1) = 0 at h
    rwa [map_sub,map_one,sub_eq_zero,hcf] at h
  · intro m n hmn
    have h := hx (.inr (.inl (m,n)))
    change eval x (M (m,n)) = 0 at h
    simpa only [M,if_pos hmn,map_sub,map_mul,sub_eq_zero,hcf] using h
  · intro p hp hn k
    have h := hx (.inr (.inr (.inl (p,k))))
    change eval x (G (p,k)) = 0 at h
    simpa only [G,if_pos (And.intro hp hn),map_sub,map_mul,sub_eq_zero,eval_C,hcf] using h
  · intro p hp hn k
    have h := hx (.inr (.inr (.inr (.inl (p,k)))))
    change eval x (B (p,k)) = 0 at h
    simpa only [B,if_pos (And.intro hp hn),map_sub,map_mul,sub_eq_zero,hcf] using h
  · intro p hp hn
    have h := hx (.inr (.inr (.inr (.inr p))))
    change eval x (A p) = 0 at h
    simpa only [A,if_pos (And.intro hp hn),map_sub,sub_eq_zero,eval_C,hcf] using h

end

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R1_H3_R1
