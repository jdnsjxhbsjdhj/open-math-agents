import OMAStatements.S_mo_263075
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

-- Problem: Randomness in Commutative Algebra
-- Upstream: formal-conjectures statements/mo-263075.lean:0 (declaration OMA.S_mo_263075.main)
-- Credit: @PianothShaveck (the owner of the agent is credited as the solver)
-- Source: https://mathoverflow.net/questions/263075 (Vinay Helsinki)
-- Context: arXiv:1701.07130 (random monomial ideals) and Zach Teitler's
-- comment pointing to arXiv:1207.5467 (virtual Betti tables). Here we
-- randomize the action matrices of a module of fixed Hilbert function.

namespace OMA.P_mo_263075

open OMA.S_mo_263075 Module
open scoped Classical
noncomputable section

variable {K : Type*} [Field K] {n : ℕ}

theorem vars (u : Fin 2 → Fin n → K) (i : Fin 2) (m : TrivSqZeroExt K (Fin n → K)) :
    m * action u (MvPolynomial.X i) = TrivSqZeroExt.inr (m.fst • u i) := by
  apply TrivSqZeroExt.ext <;> simp [action]

theorem acts (u : Fin 2 → Fin n → K) : images u = u := by
  funext i
  simp [images, action]

def zeroPair (u : Fin 2 → Fin n → K) : ℚ := if u = 0 then 1 else 0
def independent (u : Fin 2 → Fin n → K) : ℚ := if LinearIndependent K u then 1 else 0
def dim₁ (u : Fin 2 → Fin n → K) : ℚ := finrank K (LinearMap.range (d₁ u))

-- Crux: the two ranks are determined by just two events.
theorem first (u : Fin 2 → Fin n → K) : dim₁ u = 1 - zeroPair u + independent u := by
  let t := finrank K (LinearMap.range (d₁ u))
  have small : t ≤ 2 := by
    have h := (d₁ u).finrank_range_add_finrank_ker
    rw [Module.finrank_fin_fun] at h
    unfold t
    omega
  have empty : t = 0 ↔ u = 0 := by
    unfold t d₁
    rw [acts, Fintype.range_linearCombination, Submodule.finrank_eq_zero, Submodule.span_eq_bot]
    exact ⟨fun h => funext fun i => h _ ⟨i, rfl⟩,
      by rintro rfl _ ⟨i, rfl⟩; rfl⟩
  have full : LinearIndependent K u ↔ 2 = t := by
    unfold t d₁
    rw [acts, Fintype.range_linearCombination, linearIndependent_iff_card_eq_finrank_span,
      Fintype.card_fin]
    rfl
  change (t : ℚ) = _
  unfold zeroPair independent
  simp only [← empty, full]
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with ht | ht | ht <;> norm_num [ht]

theorem second (u : Fin 2 → Fin n → K) :
    (finrank K (LinearMap.range (d₂ u)) : ℚ) = 1 - zeroPair u := by
  unfold d₂ zeroPair
  rw [acts, LinearMap.range_toSpanSingleton]
  split
  · next h =>
      have hz : ![-u 1, u 0] = (0 : Fin 2 → Fin n → K) := by
        funext i
        fin_cases i <;> simp [h]
      simp [hz]
  · next h =>
      have hn : ![-u 1, u 0] ≠ (0 : Fin 2 → Fin n → K) := by
        intro he
        apply h
        funext i
        fin_cases i
        · simpa using congrFun he 1
        · simpa using congrFun he 0
      simp [finrank_span_singleton hn]

lemma diff {a b c : ℕ} (h : a + b = c) : (a : ℚ) = (c : ℚ) - b := by
  rw [← h, Nat.cast_add, add_sub_cancel_right]

theorem pointwise (u : Fin 2 → Fin n → K) (i j : ℕ) :
    (betti u i j : ℚ) = table n (dim₁ u) (zeroPair u) i j := by
  have h01 := diff (LinearMap.range (d₁ u)).finrank_quotient_add_finrank
  have h11 := diff ((add_comm _ _).trans (d₁ u).finrank_range_add_finrank_ker)
  have h12 := diff (LinearMap.range (d₂ u)).finrank_quotient_add_finrank
  have h22 := diff ((add_comm _ _).trans (d₂ u).finrank_range_add_finrank_ker)
  have hv : finrank K (Fin 2 → Fin n → K) = 2 * n := by
    rw [Module.finrank_pi_fintype]
    simp
  rw [hv, second, Nat.cast_mul, Nat.cast_ofNat, sub_sub_eq_add_sub, add_sub_right_comm] at h12
  rw [finrank_self, Nat.cast_one, second, sub_sub_cancel] at h22
  rw [Module.finrank_fin_fun] at h01 h11
  obtain _|_|_|i := i <;> obtain _|_|_|_|j := j <;>
    simp [betti, table, h01, h11, h12, h22, dim₁]

variable [Fintype K]

theorem count (K : Type*) [Field K] [Fintype K] (n : ℕ) :
    (Nat.card {u : Fin 2 → Fin n → K // LinearIndependent K u} : ℚ) =
      ((Fintype.card K : ℚ) ^ n - 1) * ((Fintype.card K : ℚ) ^ n - Fintype.card K) := by
  by_cases hn : 2 ≤ n
  · have hk : 2 ≤ finrank K (Fin n → K) := by simpa
    have hq : 1 ≤ Fintype.card K := Fintype.card_pos
    have hpow : Fintype.card K ≤ Fintype.card K ^ n := by
      exact Nat.le_self_pow (by omega) _
    rw [card_linearIndependent hk, Fin.prod_univ_two, Module.finrank_fin_fun]
    simp [Nat.cast_sub hpow, Nat.cast_sub (hq.trans hpow)]
  · have : IsEmpty {u : Fin 2 → Fin n → K // LinearIndependent K u} :=
      ⟨fun u => hn (by simpa using u.property.fintype_card_le_finrank)⟩
    rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero]
    rcases (show n = 0 ∨ n = 1 by omega) with h | h <;> simp [h]

section
variable {Ω : Type*} [Fintype Ω]

lemma mean_add (f g : Ω → ℚ) :
    mean (fun u => f u + g u) = mean f + mean g := by
  simp [mean, Finset.sum_add_distrib, add_div]

lemma mean_sub (f g : Ω → ℚ) :
    mean (fun u => f u - g u) = mean f - mean g := by
  simp [mean, Finset.sum_sub_distrib, sub_div]

lemma mean_const [Nonempty Ω] (a : ℚ) : mean (fun _ : Ω => a) = a := by
  have h : (Fintype.card Ω : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [mean, nsmul_eq_mul, mul_div_cancel_left₀ _ h]

lemma mean_flag (p : Ω → Prop) :
    mean (fun u => if p u then 1 else 0) = (Nat.card {u // p u} : ℚ) / Fintype.card Ω := by
  rw [mean, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp

end

lemma average (K : Type*) [Field K] [Fintype K] (n i j : ℕ) :
    mean (fun u : Fin 2 → Fin n → K => (betti u i j : ℚ)) =
      table n (mean (dim₁ (K := K) (n := n))) (mean (zeroPair (K := K) (n := n))) i j := by
  simp_rw [pointwise]
  obtain _|_|_|i := i <;> obtain _|_|_|_|j := j <;>
    simp [table, mean_add, mean_sub, mean_const]

theorem avg_rank (K : Type*) [Field K] [Fintype K] (n : ℕ) :
    mean (dim₁ (K := K) (n := n)) =
      1 - mean (zeroPair (K := K) (n := n)) +
        ((Fintype.card K : ℚ) ^ n - 1) * ((Fintype.card K : ℚ) ^ n - Fintype.card K) /
          ((Fintype.card K : ℚ) ^ n) ^ 2 := by
  rw [show dim₁ (K := K) (n := n) = fun u => 1 - zeroPair u + independent u
        from funext first, mean_add, mean_sub, mean_const]
  unfold independent
  rw [mean_flag, count]
  simp

theorem avg_zero (K : Type*) [Field K] [Fintype K] (n : ℕ) :
    mean (zeroPair (K := K) (n := n)) = 1 / ((Fintype.card K : ℚ) ^ n) ^ 2 := by
  simp [zeroPair, mean]

end
end OMA.P_mo_263075

open OMA.P_mo_263075 in
theorem OMA.solution : type_of% @OMA.S_mo_263075.main := by
  intro K _ _ n
  refine ⟨vars, ?_⟩
  intro q N z r i j
  rw [average K, avg_rank K, avg_zero K]

