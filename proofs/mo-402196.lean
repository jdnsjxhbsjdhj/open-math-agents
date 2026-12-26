import OMAStatements.S_mo_402196
import Mathlib

namespace OMA_Helpers
open Polynomial OMA.S_mo_402196

lemma hasDeriv_prod {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ) (L : ι → ℂ) (x : ℂ)
    (h : ∀ i ∈ s, HasDerivAt (f i) (f i x * L i) x) :
    HasDerivAt (fun t => ∏ i ∈ s, f i t) ((∏ i ∈ s, f i x) * ∑ i ∈ s, L i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const x (1 : ℂ)
  | insert a s ha ih =>
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    simp only [Finset.prod_insert ha, Finset.sum_insert ha]
    refine (h1.fun_mul h2).congr_deriv ?_
    ring

lemma eval_deriv_prod {ι : Type*} (s : Finset ι) (f : ι → ℂ[X]) (x : ℂ)
    (h : ∀ i ∈ s, eval x (f i) ≠ 0) :
    eval x (derivative (∏ i ∈ s, f i)) =
      eval x (∏ i ∈ s, f i) * ∑ i ∈ s, eval x (derivative (f i)) / eval x (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    simp only [Finset.prod_insert ha, Finset.sum_insert ha, derivative_mul, eval_add, eval_mul, h2]
    field_simp

lemma part1 {m d : ℕ} (z : Fin m → ℂ) (y : Fin d → ℂ) (c : ℂ) (hy : Function.Injective y)
    (hyz : ∀ i a, y i ≠ z a) (k : Fin m → ℤ) (i : Fin d) :
    HasDerivAt (fun t => expW z k c (Function.update y i t))
      (expW z k c y * dW z (fun a => (k a : ℂ)) c y i) (y i) := by
  classical
  have hu : ∀ p, HasDerivAt (fun t => Function.update y i t p) (if p = i then (1:ℂ) else 0) (y i) := by
    intro p
    by_cases hp : p = i
    · subst hp; simpa using hasDerivAt_id' (y p)
    · simpa [Function.update_of_ne hp, hp] using hasDerivAt_const (y i) (y p)
  have hs : ∀ p, Function.update y i (y i) p = y p := by intro p; simp
  have hA : ∀ p, HasDerivAt (fun t => Complex.exp (c * Function.update y i t p) *
      ∏ a, (Function.update y i t p - z a) ^ k a)
      ((Complex.exp (c * Function.update y i (y i) p) *
        ∏ a, (Function.update y i (y i) p - z a) ^ k a) *
        ((if p = i then (1:ℂ) else 0) * (c + ∑ a, (k a : ℂ) / (y p - z a)))) (y i) := by
    intro p
    have h1 := ((hu p).const_mul c).cexp
    have h2 := hasDeriv_prod Finset.univ (fun a t => (Function.update y i t p - z a) ^ k a)
      (fun a => (if p = i then (1:ℂ) else 0) * ((k a : ℂ) / (y p - z a))) (y i) (by
        intro a _
        have hne : y p - z a ≠ 0 := sub_ne_zero.2 (hyz p a)
        have h3 := (hasDerivAt_zpow (k a) (Function.update y i (y i) p - z a)
          (Or.inl (by rw [hs]; exact hne))).comp (y i) ((hu p).sub_const (z a))
        refine h3.congr_deriv ?_
        simp only [hs]
        rw [zpow_sub_one₀ hne]
        ring)
    refine (h1.fun_mul h2).congr_deriv ?_
    rw [← Finset.mul_sum]
    ring
  have hB : ∀ p, HasDerivAt (fun t => ∏ j ∈ Finset.univ.erase p,
      (Function.update y i t p - Function.update y i t j)⁻¹)
      ((∏ j ∈ Finset.univ.erase p, (Function.update y i (y i) p - Function.update y i (y i) j)⁻¹) *
        ∑ j ∈ Finset.univ.erase p, ((if j = i then (1:ℂ) else 0) / (y p - y j)
          - (if p = i then (1:ℂ) else 0) / (y p - y j))) (y i) := by
    intro p
    refine hasDeriv_prod (Finset.univ.erase p)
      (fun j t => (Function.update y i t p - Function.update y i t j)⁻¹) _ (y i) ?_
    intro j hj
    have hne : y p - y j ≠ 0 := sub_ne_zero.2 (fun h => (Finset.ne_of_mem_erase hj) (hy h).symm)
    have h3 := ((hu p).fun_sub (hu j)).fun_inv (by rw [hs, hs]; exact hne)
    refine h3.congr_deriv ?_
    simp only [hs]
    field_simp
    ring
  have h1 := hasDeriv_prod Finset.univ _ _ (y i) (fun p _ => hA p)
  have h2 := hasDeriv_prod Finset.univ _ _ (y i) (fun p _ => hB p)
  have h := h1.fun_mul h2
  simp only [hs] at h
  unfold expW
  refine h.congr_deriv ?_
  have e1 : ∑ p, ((if p = i then (1:ℂ) else 0) * (c + ∑ a, (k a : ℂ) / (y p - z a)))
      = c + ∑ a, (k a : ℂ) / (y i - z a) := by simp
  have e2 : ∑ p, ∑ j ∈ Finset.univ.erase p, ((if j = i then (1:ℂ) else 0) / (y p - y j)
          - (if p = i then (1:ℂ) else 0) / (y p - y j)) = - ∑ j ∈ Finset.univ.erase i, 2 / (y i - y j) := by
    have e3 : ∀ p, ∑ j ∈ Finset.univ.erase p, ((if j = i then (1:ℂ) else 0) / (y p - y j)
          - (if p = i then (1:ℂ) else 0) / (y p - y j)) = ∑ j, ((if j = i then (1:ℂ) else 0) / (y p - y j)
          - (if p = i then (1:ℂ) else 0) / (y p - y j)) := fun p => Finset.sum_erase _ (by simp)
    rw [Finset.sum_congr rfl (fun p _ => e3 p), Finset.sum_erase _ (by simp)]
    simp only [Finset.sum_sub_distrib]
    rw [Finset.sum_comm (f := fun p j => (if p = i then (1:ℂ) else 0) / (y p - y j))]
    simp only [ite_div, zero_div, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [← neg_sub (y i) (y j), div_neg]
    ring
  rw [e1, e2]
  unfold dW
  ring

lemma evalQ {d : ℕ} (y : Fin d → ℂ) (i : Fin d) : eval (y i) (Q y) = 0 := by
  unfold Q
  rw [eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

lemma derivQ {d : ℕ} (y : Fin d → ℂ) (hy : Function.Injective y) (i : Fin d) :
    eval (y i) (derivative (Q y)) ≠ 0 ∧ eval (y i) (derivative (derivative (Q y))) =
      eval (y i) (derivative (Q y)) * ∑ j ∈ Finset.univ.erase i, 2 / (y i - y j) := by
  have hne : ∀ j ∈ Finset.univ.erase i, eval (y i) (X - C (y j)) ≠ 0 := by
    intro j hj
    simpa using sub_ne_zero.2 (fun h => (Finset.ne_of_mem_erase hj) (hy h).symm)
  have hQ : Q y = (X - C (y i)) * ∏ j ∈ Finset.univ.erase i, (X - C (y j)) :=
    (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
  have h := eval_deriv_prod _ _ _ hne
  have hp : eval (y i) (∏ j ∈ Finset.univ.erase i, (X - C (y j))) ≠ 0 := by
    rw [eval_prod]; exact Finset.prod_ne_zero_iff.2 hne
  rw [hQ]
  generalize ∏ j ∈ Finset.univ.erase i, (X - C (y j)) = R at *
  have h2 : ∑ j ∈ Finset.univ.erase i, 2 / (y i - y j)
      = 2 * ∑ j ∈ Finset.univ.erase i, 1 / (y i - y j) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun j _ => by ring)
  simp only [derivative_sub, derivative_X, derivative_C, sub_zero, eval_one, eval_sub, eval_X,
    eval_C] at h
  constructor
  · simpa using hp
  · rw [h2]
    simp [h]
    ring

lemma Q_dvd {d : ℕ} (y : Fin d → ℂ) (hy : Function.Injective y) (F : ℂ[X])
    (h : ∀ i, eval (y i) F = 0) : Q y ∣ F := by
  unfold Q
  refine Finset.prod_dvd_of_coprime ?_ (fun i _ => dvd_iff_isRoot.2 (h i))
  intro i _ j _ hij
  exact pairwise_coprime_X_sub_C hy hij

lemma Q2_dvd {d : ℕ} (y : Fin d → ℂ) (hy : Function.Injective y) (F : ℂ[X])
    (h : ∀ i, eval (y i) F = 0) (h' : ∀ i, eval (y i) (derivative F) = 0) : Q y ^ 2 ∣ F := by
  unfold Q
  rw [← Finset.prod_pow]
  refine Finset.prod_dvd_of_coprime ?_ ?_
  · intro i _ j _ hij
    exact (pairwise_coprime_X_sub_C hy hij).pow
  · intro i _
    obtain ⟨G, hG⟩ := dvd_iff_isRoot.2 (h i)
    have h1 := h' i
    rw [hG] at h1
    simp at h1
    obtain ⟨H, hH⟩ := dvd_iff_isRoot.2 h1
    exact ⟨H, by rw [hG, hH]; ring⟩

lemma solve (c : ℂ) (S : ℂ[X]) : ∃ R : ℂ[X], derivative R + C c * R = S := by
  have mono : ∀ n : ℕ, ∃ R : ℂ[X], derivative R + C c * R = X ^ n := by
    intro n
    by_cases hc : c = 0
    · refine ⟨C ((n + 1 : ℂ)⁻¹) * X ^ (n + 1), ?_⟩
      have : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      rw [hc, derivative_C_mul, derivative_X_pow]
      simp only [Nat.add_sub_cancel, C_0, zero_mul, add_zero, ← mul_assoc, ← C_mul]
      push_cast
      rw [inv_mul_cancel₀ this]; simp
    · have hcc : C c * C c⁻¹ = (1 : ℂ[X]) := by rw [← C_mul, mul_inv_cancel₀ hc, C_1]
      induction n with
      | zero => exact ⟨C c⁻¹, by simp [hcc]⟩
      | succ n ih =>
        obtain ⟨R, hR⟩ := ih
        refine ⟨C c⁻¹ * (X ^ (n + 1) - C ((n + 1 : ℕ) : ℂ) * R), ?_⟩
        rw [derivative_C_mul, derivative_sub, derivative_C_mul, derivative_X_pow, Nat.add_sub_cancel,
          ← hR]
        linear_combination (X ^ (n+1)) * hcc
  induction S using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨R, hR⟩ := hp
    obtain ⟨T, hT⟩ := hq
    exact ⟨R + T, by rw [derivative_add, ← hR, ← hT]; ring⟩
  | monomial n a =>
    obtain ⟨R, hR⟩ := mono n
    exact ⟨C a * R, by rw [derivative_C_mul, ← C_mul_X_pow_eq_monomial, ← hR]; ring⟩

lemma part2 {m d : ℕ} (z : Fin m → ℂ) (y : Fin d → ℂ) (c : ℂ) (hy : Function.Injective y)
    (hyz : ∀ i a, y i ≠ z a) (κ : Fin m → ℂ) : (∀ i, dW z κ c y i = 0) ↔
      ∃ V : ℂ[X], (∏ a, (X - C (z a))) * derivative (derivative (Q y))
        - (C c * ∏ a, (X - C (z a)) + ∑ a, C (κ a) * ∏ b ∈ Finset.univ.erase a, (X - C (z b)))
          * derivative (Q y) + V * Q y = 0 := by
  have key : ∀ i, eval (y i) ((∏ a, (X - C (z a))) * derivative (derivative (Q y))
        - (C c * ∏ a, (X - C (z a)) + ∑ a, C (κ a) * ∏ b ∈ Finset.univ.erase a, (X - C (z b)))
          * derivative (Q y)) =
      -(eval (y i) (∏ a, (X - C (z a))) * eval (y i) (derivative (Q y))) * dW z κ c y i := by
    intro i
    have h1 : ∑ a, κ a * eval (y i) (∏ b ∈ Finset.univ.erase a, (X - C (z b)))
        = eval (y i) (∏ a, (X - C (z a))) * ∑ a, κ a / (y i - z a) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      have hne : y i - z a ≠ 0 := sub_ne_zero.2 (hyz i a)
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a), eval_mul]
      simp only [eval_sub, eval_X, eval_C]
      field_simp
    simp only [eval_sub, eval_mul, eval_add, eval_finset_sum, eval_C]
    rw [h1, (derivQ y hy i).2]
    unfold dW
    ring
  have hM : ∀ i, eval (y i) (∏ a, (X - C (z a))) ≠ 0 := by
    intro i
    rw [eval_prod]
    exact Finset.prod_ne_zero_iff.2 (fun a _ => by simpa using sub_ne_zero.2 (hyz i a))
  constructor
  · intro h
    obtain ⟨V, hV⟩ := Q_dvd y hy _ (fun i => by rw [key i, h i, mul_zero])
    exact ⟨-V, by rw [hV]; ring⟩
  · rintro ⟨V, hV⟩ i
    have h := congrArg (eval (y i)) hV
    rw [eval_add, key i, eval_mul, evalQ, mul_zero, add_zero, eval_zero] at h
    exact (mul_eq_zero.1 h).resolve_left (neg_ne_zero.2 (mul_ne_zero (hM i) (derivQ y hy i).1))

lemma part3 {m d : ℕ} (z : Fin m → ℂ) (y : Fin d → ℂ) (c : ℂ) (hy : Function.Injective y)
    (hyz : ∀ i a, y i ≠ z a) (k : Fin m → ℕ) : (∀ i, dW z (fun a => (k a : ℂ)) c y i = 0) ↔
      ∃ P : ℂ[X], derivative P * Q y + C c * P * Q y - P * derivative (Q y)
        = ∏ a, (X - C (z a)) ^ k a := by
  have hne : ∀ i, ∀ a ∈ Finset.univ, eval (y i) ((X - C (z a)) ^ k a) ≠ 0 := by
    intro i a _
    simpa using fun h => absurd h (sub_ne_zero.2 (hyz i a))
  have hK : ∀ i, eval (y i) (∏ a, (X - C (z a)) ^ k a) ≠ 0 := by
    intro i
    rw [eval_prod]
    exact Finset.prod_ne_zero_iff.2 (hne i)
  have hK' : ∀ i, eval (y i) (derivative (∏ a, (X - C (z a)) ^ k a)) =
      eval (y i) (∏ a, (X - C (z a)) ^ k a) * ∑ a, (k a : ℂ) / (y i - z a) := by
    intro i
    rw [eval_deriv_prod _ _ _ (hne i)]
    congr 1
    refine Finset.sum_congr rfl (fun a _ => ?_)
    have h0 : y i - z a ≠ 0 := sub_ne_zero.2 (hyz i a)
    rcases hk : k a with _ | n
    · simp
    · simp [derivative_X_sub_C_pow]
      field_simp
      ring
  generalize ∏ a, (X - C (z a)) ^ k a = K at *
  constructor
  · intro h
    set P := Lagrange.interpolate Finset.univ y
      (fun i => - eval (y i) K / eval (y i) (derivative (Q y))) with hP
    have hPe : ∀ i, eval (y i) P * eval (y i) (derivative (Q y)) = - eval (y i) K := by
      intro i
      rw [hP, Lagrange.eval_interpolate_at_node _ hy.injOn (Finset.mem_univ i)]
      exact div_mul_cancel₀ _ (derivQ y hy i).1
    obtain ⟨S, hS⟩ := Q2_dvd y hy (K - (derivative P * Q y + C c * P * Q y - P * derivative (Q y)))
      (fun i => by simp [evalQ, hPe]) (fun i => by
        have h1 := h i
        unfold dW at h1
        simp only [derivative_sub, derivative_add, derivative_mul, derivative_C, eval_sub, eval_add,
          eval_mul, eval_C, evalQ, hK', (derivQ y hy i).2, eval_zero]
        linear_combination (eval (y i) K) * h1 +
          (∑ j ∈ Finset.univ.erase i, 2 / (y i - y j) - c) * hPe i)
    obtain ⟨R, hR⟩ := solve c S
    refine ⟨P + Q y * R, ?_⟩
    simp only [derivative_add, derivative_mul]
    linear_combination (Q y) ^ 2 * hR - hS
  · rintro ⟨P, hP⟩ i
    have h0 := congrArg (eval (y i)) hP
    have h1 := congrArg (fun F => eval (y i) (derivative F)) hP
    simp only [derivative_sub, derivative_add, derivative_mul, derivative_C, eval_sub, eval_add,
          eval_mul, eval_C, evalQ, hK', (derivQ y hy i).2, eval_zero] at h0 h1
    refine (mul_eq_zero.1 ?_).resolve_left (hK i)
    unfold dW
    linear_combination (∑ j ∈ Finset.univ.erase i, 2 / (y i - y j) - c) * h0 - h1

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_402196.main := by
  intro m d z y c _ hy hyz
  refine ⟨fun k i => ⟨?_, OMA_Helpers.part1 z y c hy hyz k i⟩,
    OMA_Helpers.part2 z y c hy hyz, OMA_Helpers.part3 z y c hy hyz⟩
  unfold OMA.S_mo_402196.expW
  refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun p _ => mul_ne_zero (Complex.exp_ne_zero _)
    (Finset.prod_ne_zero_iff.2 fun a _ => zpow_ne_zero _ (sub_ne_zero.2 (hyz p a))))
    (Finset.prod_ne_zero_iff.2 fun p _ => Finset.prod_ne_zero_iff.2 fun j hj =>
      inv_ne_zero (sub_ne_zero.2 fun h => (Finset.ne_of_mem_erase hj) (hy h).symm))
