import OMAStatements.S_mo_444864
import Mathlib
open MvPolynomial OMA.S_mo_444864
namespace OMA_Helpers
def cj {n : ℕ} (v : V n) : V n := (v.1, !v.2)
noncomputable def sg {n : ℕ} (v : V n) : ℂ := if v.2 then (-1 : ℂ) else 1

theorem bi_zero {n : ℕ} (f g : A n) : bi 0 f g = f * g := by
  simp [bi, D]

theorem bi_succ {n : ℕ} (k : ℕ) (f g : A n) :
    bi (k+1) f g = ∑ v : V n, sg v • bi k (pderiv v f) (pderiv (cj v) g) := by
  unfold bi
  rw [← (Fin.consEquiv (fun _ : Fin (k+1) => V n)).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [smul_smul]
  simp [Fin.consEquiv, Fin.prod_univ_succ, List.ofFn_succ, D, sg, cj]

theorem bi_symm {n : ℕ} (k : ℕ) : ∀ (f g : A n), bi k g f = (-1 : ℂ) ^ k • bi k f g := by
  induction k with
  | zero => intro f g; simp [bi_zero, mul_comm]
  | succ k ih =>
    intro f g
    rw [bi_succ, bi_succ, Finset.smul_sum]
    have hinv : Function.Involutive (cj : V n → V n) := fun v => by simp [cj]
    rw [← Equiv.sum_comp (Function.Involutive.toPerm cj hinv)]
    refine Finset.sum_congr rfl fun v _ => ?_
    have h1 : Function.Involutive.toPerm cj hinv v = cj v := rfl
    rw [h1, hinv v, ih, smul_smul, smul_smul]
    congr 1
    rcases v with ⟨i, b⟩
    cases b <;> simp [sg, cj, pow_succ]

theorem deg_pderiv {n : ℕ} (v : V n) (f : A n) :
    (pderiv v f).totalDegree ≤ f.totalDegree - 1 := by
  conv_lhs => rw [f.as_sum, map_sum]
  refine totalDegree_finsetSum_le fun s hs => ?_
  rw [pderiv_monomial]
  by_cases h : s v = 0
  · simp [h]
  · refine (totalDegree_monomial_le _ _).trans ?_
    have h1 := le_totalDegree hs
    have h2 : s = (s - Finsupp.single v 1) + Finsupp.single v 1 := by
      ext w
      by_cases hw : v = w
      · subst hw; simp; omega
      · simp [Finsupp.single_apply, hw]
    have h3 : (s.sum fun _ e => e) = ((s - Finsupp.single v 1).sum fun _ e => e) + 1 := by
      conv_lhs => rw [h2]
      rw [Finsupp.sum_add_index' (by simp) (by simp)]
      simp
    first
    | omega
    | (change ((s - Finsupp.single v 1).sum fun _ e => e) ≤ _; omega)

theorem bi_left {n : ℕ} (k : ℕ) : ∀ (f g : A n), f.totalDegree < k → bi k f g = 0 := by
  induction k with
  | zero => intro f g h; omega
  | succ k ih =>
    intro f g h
    rw [bi_succ]
    refine Finset.sum_eq_zero fun v _ => ?_
    by_cases h0 : f.totalDegree = 0
    · rw [totalDegree_eq_zero_iff_eq_C.mp h0, pderiv_C]
      cases k with
      | zero => simp [bi_zero]
      | succ k => rw [ih _ _ (by simp), smul_zero]
    · have := deg_pderiv v f
      rw [ih _ _ (by omega), smul_zero]

theorem bi_right {n : ℕ} (k : ℕ) (f g : A n) (h : g.totalDegree < k) : bi k f g = 0 := by
  rw [bi_symm, bi_left k g f h, smul_zero]

theorem mstar_eq {n : ℕ} (N : ℕ) (t : ℂ) (f g : A n)
    (h : f.totalDegree < N ∨ g.totalDegree < N) :
    mstar t f g = ∑ k ∈ Finset.range N, (t ^ k / k.factorial) • bi k f g := by
  have hz : ∀ k, (N ≤ k ∨ f.totalDegree + g.totalDegree + 1 ≤ k) → bi k f g = 0 := by
    intro k hk
    by_cases h1 : f.totalDegree < k
    · exact bi_left k f g h1
    · exact bi_right k f g (by omega)
  unfold mstar
  rcases le_total N (f.totalDegree + g.totalDegree + 1) with hN | hN
  · symm
    refine Finset.sum_subset (Finset.range_mono hN) fun k _ hk => ?_
    rw [hz k (Or.inl (by simpa using hk)), smul_zero]
  · refine Finset.sum_subset (Finset.range_mono hN) fun k _ hk => ?_
    rw [hz k (Or.inr (by simpa using hk)), smul_zero]

theorem mcomm_eq {n : ℕ} (N : ℕ) (t : ℂ) (f g : A n)
    (h : f.totalDegree < N ∨ g.totalDegree < N) :
    mcomm t f g = ∑ k ∈ Finset.range N, (t ^ k / k.factorial * (1 - (-1) ^ k)) • bi k f g := by
  unfold mcomm
  rw [mstar_eq N t f g h, mstar_eq N t g f h.symm, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [bi_symm k f g, smul_smul, ← sub_smul]
  congr 1
  ring

theorem H_deg : H.totalDegree < 4 := by
  have : H.totalDegree ≤ 3 := by
    unfold H
    refine (totalDegree_add _ _).trans ?_
    simp [totalDegree_X_pow]
  omega

theorem d1 : pderiv ((0, false) : V 1) (X (0, true) : A 1) = 0 := pderiv_X_of_ne (by simp)
theorem d2 : pderiv ((0, true) : V 1) (X (0, false) : A 1) = 0 := pderiv_X_of_ne (by simp)
theorem cn (m : ℕ) [m.AtLeastTwo] : (C (OfNat.ofNat m : ℂ) : A 1) = OfNat.ofNat m :=
  map_ofNat C m
theorem dn (v : V 1) (m : ℕ) [m.AtLeastTwo] : pderiv v (OfNat.ofNat m : A 1) = 0 := by
  rw [← cn, pderiv_C]
theorem p2 (v : V 1) : pderiv v (2 : A 1) = 0 := dn v 2
theorem p3 (v : V 1) : pderiv v (3 : A 1) = 0 := dn v 3
theorem p36 (v : V 1) : pderiv v (36 : A 1) = 0 := dn v 36

theorem b1 (g : A 1) : bi 1 H g = 3 * X (0, false) ^ 2 * pderiv (0, true) g
    - 3 * X (0, true) ^ 2 * pderiv (0, false) g := by
  rw [bi_succ]
  simp [Fintype.sum_prod_type, bi_zero, sg, cj, H, pderiv_pow, d1, d2]
  ring

theorem b2 (g : A 1) : bi 2 H g = 6 * X (0, false) * pderiv (0, true) (pderiv (0, true) g)
    + 6 * X (0, true) * pderiv (0, false) (pderiv (0, false) g) := by
  simp only [bi_succ, bi_zero, Fintype.sum_prod_type, Fintype.sum_bool, Finset.univ_unique,
    Finset.sum_singleton, sg, cj, H]
  simp [pderiv_pow, pderiv_mul, d1, d2, p2, p3]
  ring

theorem b3 (g : A 1) : bi 3 H g = 6 * pderiv (0, true) (pderiv (0, true) (pderiv (0, true) g))
    - 6 * pderiv (0, false) (pderiv (0, false) (pderiv (0, false) g)) := by
  simp only [bi_succ, bi_zero, Fintype.sum_prod_type, Fintype.sum_bool, Finset.univ_unique,
    Finset.sum_singleton, sg, cj, H]
  simp [pderiv_pow, pderiv_mul, d1, d2, p2, p3]
  ring

theorem comm_H (t : ℂ) (g : A 1) :
    mcomm t H g = C (2 * t) * bi 1 H g + C (t ^ 3 / 3) * bi 3 H g := by
  rw [mcomm_eq 4 t H g (Or.inl H_deg)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, smul_eq_C_mul]
  norm_num [Nat.factorial, -C_mul, -map_mul]
  congr 3 <;> ring

theorem c3 (t : ℂ) : (C t : A 1) ^ 3 = 3 * C (t ^ 3 / 3) := by
  rw [← cn 3, ← C_mul, ← C_pow]
  congr 1
  ring

theorem b1H : bi 1 H (H ^ 2) = 0 := by
  rw [b1]
  simp [H, pderiv_pow, d1, d2]
  ring

theorem b3H : bi 3 H (H ^ 2) = 648 * (X (0, true) ^ 3 - X (0, false) ^ 3) := by
  rw [b3]
  simp [H, pderiv_pow, pderiv_mul, d1, d2, p2, p3]
  ring

theorem comm_H2 (t : ℂ) :
    mcomm t H (H ^ 2) = C (216 * t ^ 3) * (X (0, true) ^ 3 - X (0, false) ^ 3) := by
  have h : (C (216 * t ^ 3) : A 1) = 216 * C t ^ 3 := by rw [C_mul, C_pow, cn]
  rw [comm_H, b1H, b3H, h, c3]
  ring
end OMA_Helpers
open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_444864.main := by
  refine ⟨fun n t f g hg => ?_, b1H, fun t ht => ⟨?_, ?_, ?_⟩⟩
  · rw [mcomm_eq 3 t f g (Or.inr (by omega))]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
    congr 1
    ring
  · rw [comm_H2]
    intro h
    have := congrArg (eval (fun v : V 1 => if v.2 then (1 : ℂ) else 0)) h
    simp [ht] at this
  · have h2 : (C (36 * t ^ 2) : A 1) = C (t ^ 2 / 2) * 72 := by
      rw [← cn 72, ← C_mul]
      congr 1
      ring
    rw [mstar_eq 4 t H H (Or.inl H_deg), h2]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, smul_eq_C_mul, b1, b2, b3, bi_zero]
    norm_num [Nat.factorial]
    simp [H, pderiv_pow, pderiv_mul, d1, d2, p2, p3]
    ring
  · rw [comm_H, b1, b3]
    have e1 := b1H
    have e3 := b3H
    rw [b1] at e1
    rw [b3] at e3
    simp only [map_add]
    have h1 : (C (36 * t ^ 2) : A 1) = 36 * C t ^ 2 := by rw [C_mul, C_pow, cn]
    have h2 : (C (2 * t) : A 1) = 2 * C t := by rw [C_mul, cn]
    have q (v : V 1) : pderiv v (C t : A 1) = 0 := pderiv_C
    have w1 : pderiv ((0, false) : V 1) (C (36 * t ^ 2) * X (0, false) * X (0, true) : A 1)
        = 36 * C t ^ 2 * X (0, true) := by
      rw [h1]
      simp [pderiv_mul, pderiv_pow, d1, p36, q]
      ring
    have w2 : pderiv ((0, true) : V 1) (C (36 * t ^ 2) * X (0, false) * X (0, true) : A 1)
        = 36 * C t ^ 2 * X (0, false) := by
      rw [h1]; simp [pderiv_mul, pderiv_pow, d2, p36, q]
    have w3 : pderiv ((0, false) : V 1) (36 * C t ^ 2 * X (0, true) : A 1) = 0 := by
      simp [pderiv_mul, pderiv_pow, d1, p36, q]
    have w4 : pderiv ((0, true) : V 1) (36 * C t ^ 2 * X (0, false) : A 1) = 0 := by
      simp [pderiv_mul, pderiv_pow, d2, p36, q]
    rw [w1, w2, w3, w4, h2]
    simp only [map_zero]
    linear_combination (2 * C t) * e1 + C (t ^ 3 / 3) * e3
      + 216 * (X (0, false) ^ 3 - X (0, true) ^ 3) * c3 t
