import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Reduction HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R2.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1
-- Credit: @drdedge

/-! # Bounded denominators from integral structure, a Sturm bound and linear algebra -/

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1

/-- Integral structure (Shimura, Thm 3.52): the q-expansion of every weight-2 cusp form on
Γ₀(M) is a finite ℂ-combination of q-expansions of cusp forms with integer coefficients. -/
def H1 : Prop :=
  ∀ M : ℕ, 0 < M → Squarefree M →
    ∀ g : CuspForm ((CongruenceSubgroup.Gamma0 M).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
    ∃ r : ℕ, ∃ f : Fin r → CuspForm ((CongruenceSubgroup.Gamma0 M).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
      ∃ c : Fin r → ℂ,
        (∀ i n, ∃ z : ℤ, (UpperHalfPlane.qExpansion 1 (f i)).coeff n = z) ∧
        ∀ n, (UpperHalfPlane.qExpansion 1 g).coeff n =
          ∑ i, c i * (UpperHalfPlane.qExpansion 1 (f i)).coeff n
/-- Sturm-type bound: a cusp form whose first coefficients agree with those of a
ℂ-combination of cusp forms agrees with it in every coefficient. -/
def H2 : Prop :=
  ∀ M : ℕ, 0 < M → Squarefree M → ∃ B : ℕ,
    ∀ r : ℕ, ∀ f : Fin r → CuspForm ((CongruenceSubgroup.Gamma0 M).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2, ∀ c : Fin r → ℂ, ∀ g : CuspForm ((CongruenceSubgroup.Gamma0 M).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
      (∀ n ≤ B, (UpperHalfPlane.qExpansion 1 g).coeff n =
        ∑ i, c i * (UpperHalfPlane.qExpansion 1 (f i)).coeff n) →
      ∀ n, (UpperHalfPlane.qExpansion 1 g).coeff n =
        ∑ i, c i * (UpperHalfPlane.qExpansion 1 (f i)).coeff n
/-- Linear algebra: a rational vector in the complex span of integer vectors is in their
rational span. -/
def H3 : Prop :=
  ∀ m r : ℕ, ∀ w : Fin r → Fin m → ℤ, ∀ v : Fin m → ℚ, ∀ c : Fin r → ℂ,
    (∀ j, (v j : ℂ) = ∑ i, c i * w i j) → ∃ d : Fin r → ℚ, ∀ j, v j = ∑ i, d i * w i j
theorem main : H1 → H2 → H3 →
    OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro hC hS hLA M hM hsq f hf
  obtain ⟨B, hB⟩ := hS M hM hsq
  obtain ⟨r, g, c, hg, hfc⟩ := hC M hM hsq f
  choose z hz using hg
  choose x hx using hf
  obtain ⟨d, hd⟩ := hLA (B + 1) r (fun i j => z i j) (fun j => x j) c
    (fun j => by rw [← hx, hfc]; simp only [hz])
  have key := hB r g (fun i => (d i : ℂ)) f (fun n hn => by
    have := hd ⟨n, Nat.lt_succ_of_le hn⟩
    rw [hx, this]; push_cast; simp only [hz])
  refine ⟨∏ i, (d i).den, Finset.prod_pos fun i _ => (d i).den_pos, fun n => ?_⟩
  refine ⟨∑ i, ((∏ i, (d i).den) / (d i).den : ℕ) * (d i).num * z i n, ?_⟩
  rw [key n, Finset.mul_sum]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hz]
  have hdvd : (d i).den ∣ ∏ i, (d i).den := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  have hq : ((∏ i, (d i).den : ℕ) : ℚ) * d i =
      (((∏ i, (d i).den) / (d i).den : ℕ) : ℚ) * (d i).num := by
    rw [Nat.cast_div hdvd (by exact_mod_cast (d i).den_ne_zero)]
    nth_rw 1 [← Rat.num_div_den (d i)]
    field_simp
  have hq' := congrArg (fun q : ℚ => (q : ℂ)) hq
  push_cast at hq'
  rw [← mul_assoc, hq']
  congr 2
  norm_cast
end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
