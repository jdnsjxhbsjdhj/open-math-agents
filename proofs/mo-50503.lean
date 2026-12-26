import OMAStatements.S_mo_50503
import Mathlib

open OMA.S_mo_50503 TensorAlgebra Finset

namespace P50503

variable {R V : Type} [CommRing R] [AddCommGroup V] [Module R V] {ε : V →ₗ[R] V}

lemma sgn_iota (v : V) : sgn ε (ι R v) = ι R (ε v) := by
  simp [sgn]

lemma sgn_sgn (hε : ε.comp ε = LinearMap.id) (a : TensorAlgebra R V) : sgn ε (sgn ε a) = a := by
  have : (sgn ε).comp (sgn ε) = AlgHom.id R (TensorAlgebra R V) := by
    refine TensorAlgebra.hom_ext (LinearMap.ext fun v => ?_)
    show sgn ε (sgn ε (ι R v)) = ι R v
    rw [sgn_iota, sgn_iota]
    exact congrArg _ (LinearMap.congr_fun hε v)
  exact DFunLike.congr_fun this a

lemma odd_one {k : ℕ} {D : Module.End R (TensorAlgebra R V)} (h : IsOddDer ε k D) : D 1 = 0 := by
  have := h.1 1 1
  simp only [mul_one, map_one, one_mul] at this
  exact left_eq_add.1 this

lemma odd_alg {k : ℕ} {D : Module.End R (TensorAlgebra R V)} (h : IsOddDer ε k D) (r : R) :
    D (algebraMap R _ r) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, odd_one h, smul_zero]

lemma odd_add {k : ℕ} {D E : Module.End R (TensorAlgebra R V)} (h : IsOddDer ε k D)
    (h' : IsOddDer ε k E) : IsOddDer ε k (D + E) := by
  refine ⟨fun a b => ?_, fun a => ?_, fun v => ?_⟩
  · simp only [LinearMap.add_apply, h.1, h'.1]; noncomm_ring
  · simp only [LinearMap.add_apply, map_add, h.2.1, h'.2.1]; abel
  · exact Submodule.add_mem _ (h.2.2 v) (h'.2.2 v)

lemma odd_neg {k : ℕ} {D : Module.End R (TensorAlgebra R V)} (h : IsOddDer ε k D) : IsOddDer ε k (-D) := by
  refine ⟨fun a b => ?_, fun a => ?_, fun v => ?_⟩
  · simp only [LinearMap.neg_apply, h.1]; noncomm_ring
  · simp only [LinearMap.neg_apply, map_neg, h.2.1]
  · exact Submodule.neg_mem _ (h.2.2 v)

lemma odd_sub {k : ℕ} {D E : Module.End R (TensorAlgebra R V)} (h : IsOddDer ε k D)
    (h' : IsOddDer ε k E) : IsOddDer ε k (D - E) := by
  rw [sub_eq_add_neg]; exact odd_add h (odd_neg h')

/-- The upper triangular matrix that encodes an odd derivation. -/
noncomputable def matL (ε : V →ₗ[R] V) (f : V →ₗ[R] TensorAlgebra R V) :
    V →ₗ[R] Matrix (Fin 2) (Fin 2) (TensorAlgebra R V) where
  toFun v := !![ι R (ε v), f v; 0, ι R v]
  map_add' u v := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  map_smul' r v := by
    ext i j; fin_cases i <;> fin_cases j <;> simp

noncomputable def matH (ε : V →ₗ[R] V) (f : V →ₗ[R] TensorAlgebra R V) :
    TensorAlgebra R V →ₐ[R] Matrix (Fin 2) (Fin 2) (TensorAlgebra R V) := TensorAlgebra.lift R (matL ε f)

lemma matH_iota (f : V →ₗ[R] TensorAlgebra R V) (v : V) :
    matH ε f (ι R v) = !![ι R (ε v), f v; 0, ι R v] := by
  simp [matH, matL]

lemma matH_shape (f : V →ₗ[R] TensorAlgebra R V) (a : TensorAlgebra R V) :
    matH ε f a 0 0 = sgn ε a ∧ matH ε f a 1 0 = 0 ∧ matH ε f a 1 1 = a := by
  induction a using TensorAlgebra.induction with
  | algebraMap r => simp [Matrix.algebraMap_matrix_apply]
  | ι v => rw [matH_iota, sgn_iota]; simp
  | mul a b ha hb =>
    obtain ⟨a1, a2, a3⟩ := ha
    obtain ⟨b1, b2, b3⟩ := hb
    simp [Matrix.mul_apply, Fin.sum_univ_two, a1, a2, a3, b1, b2, b3]
  | add a b ha hb =>
    obtain ⟨a1, a2, a3⟩ := ha
    obtain ⟨b1, b2, b3⟩ := hb
    simp [a1, a2, a3, b1, b2, b3]

noncomputable def oddD (ε : V →ₗ[R] V) (f : V →ₗ[R] TensorAlgebra R V) : Module.End R (TensorAlgebra R V) :=
  (Matrix.entryLinearMap R (TensorAlgebra R V) (0 : Fin 2) (1 : Fin 2)).comp (matH ε f).toLinearMap

lemma oddD_apply (f : V →ₗ[R] TensorAlgebra R V) (a) : oddD ε f a = matH ε f a 0 1 := rfl

lemma oddD_iota (f : V →ₗ[R] TensorAlgebra R V) (v : V) : oddD ε f (ι R v) = f v := by
  rw [oddD_apply, matH_iota]; simp

lemma oddD_mul (f : V →ₗ[R] TensorAlgebra R V) (a b) :
    oddD ε f (a * b) = oddD ε f a * b + sgn ε a * oddD ε f b := by
  simp only [oddD_apply, map_mul, Matrix.mul_apply, Fin.sum_univ_two, (matH_shape f a).1,
    (matH_shape f b).2.2]
  rw [add_comm]

lemma oddD_isOdd (k : ℕ) (f : V →ₗ[R] TensorAlgebra R V) (h1 : ∀ v, f v ∈ len R V k)
    (h2 : ∀ v, sgn ε (f v) = - f (ε v)) : IsOddDer ε k (oddD ε f) := by
  have h1' : oddD ε f 1 = 0 := by
    have := oddD_mul (ε := ε) f 1 1
    simp only [mul_one, map_one, one_mul] at this
    exact left_eq_add.1 this
  refine ⟨oddD_mul f, fun a => ?_, fun v => by rw [oddD_iota]; exact h1 v⟩
  induction a using TensorAlgebra.induction with
  | algebraMap r => simp [Algebra.algebraMap_eq_smul_one, h1']
  | ι v => rw [sgn_iota, oddD_iota, oddD_iota, h2]
  | mul a b ha hb =>
    rw [oddD_mul, map_add, map_mul, map_mul, ha, hb, map_mul, oddD_mul]; noncomm_ring
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]; abel

lemma odd_ext {k l : ℕ} {D E : Module.End R (TensorAlgebra R V)} (h : IsOddDer ε k D)
    (h' : IsOddDer ε l E) (hv : ∀ v, D (ι R v) = E (ι R v)) : D = E := by
  refine LinearMap.ext fun a => ?_
  induction a using TensorAlgebra.induction with
  | algebraMap r => rw [odd_alg h, odd_alg h']
  | ι v => exact hv v
  | mul a b ha hb => rw [h.1, h'.1, ha, hb]
  | add a b ha hb => rw [map_add, map_add, ha, hb]

lemma odd_len {i : ℕ} {D : Module.End R (TensorAlgebra R V)} (h : IsOddDer ε i D) (m : ℕ) :
    ∀ x ∈ len R V (m + 1), D x ∈ len R V (m + i) := by
  induction m with
  | zero =>
    intro x hx
    rw [len, zero_add, pow_one] at hx
    obtain ⟨v, rfl⟩ := hx
    rw [zero_add]
    exact h.2.2 v
  | succ m ih =>
    intro x hx
    rw [len, pow_succ'] at hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · rintro _ ⟨v, rfl⟩ b hb
      rw [h.1, sgn_iota]
      refine Submodule.add_mem _ ?_ ?_
      · have : len R V (m + 1 + i) = len R V i * len R V (m + 1) := by
          rw [len, len, len, ← pow_add]; congr 1; omega
        rw [this]
        exact Submodule.mul_mem_mul (h.2.2 v) hb
      · have : len R V (m + 1 + i) = LinearMap.range (ι R : V →ₗ[R] TensorAlgebra R V) * len R V (m + i) := by
          rw [len, len, ← pow_succ']; congr 1; omega
        rw [this]
        exact Submodule.mul_mem_mul ⟨_, rfl⟩ (ih b hb)
    · intro a b ha hb
      rw [map_add]
      exact Submodule.add_mem _ ha hb

/-- Splitting off the outer terms of the sum over i + j = n + 1. -/
lemma sum_split (D : ℕ → Module.End R (TensorAlgebra R V)) (h0 : D 0 = 0) (n : ℕ) (hn : 2 ≤ n) :
    ∑ p ∈ antidiagonal (n + 1), D p.1 * D p.2 = D 1 * D n + D n * D 1 + obstruction D n := by
  rw [← Finset.sum_filter_add_sum_filter_not (antidiagonal (n + 1)) (fun p => 2 ≤ p.1 ∧ 2 ≤ p.2)]
  have : (antidiagonal (n + 1)).filter (fun p => ¬ (2 ≤ p.1 ∧ 2 ≤ p.2)) =
      {(0, n + 1), (1, n), (n, 1), (n + 1, 0)} := by
    ext ⟨i, j⟩
    simp only [mem_filter, HasAntidiagonal.mem_antidiagonal, mem_insert, mem_singleton, Prod.mk.injEq]
    omega
  rw [this, sum_insert (by simp <;> omega), sum_insert (by simp <;> omega), sum_insert (by simp), sum_singleton]
  simp only [h0, zero_mul, mul_zero, zero_add, add_zero, obstruction]
  abel

lemma obs_congr {D E : ℕ → Module.End R (TensorAlgebra R V)} (n : ℕ)
    (h : ∀ k, 2 ≤ k → k ≤ n - 1 → D k = E k) : obstruction D n = obstruction E n := by
  refine sum_congr rfl fun p hp => ?_
  simp only [mem_filter, HasAntidiagonal.mem_antidiagonal] at hp
  rw [h p.1 hp.2.1 (by omega), h p.2 hp.2.2 (by omega)]

lemma obs_split (D : ℕ → Module.End R (TensorAlgebra R V)) (n : ℕ) (hn : 4 ≤ n) :
    obstruction D n = D 2 * D (n - 1) + D (n - 1) * D 2 +
      ∑ p ∈ (antidiagonal (n + 1)).filter (fun p => 3 ≤ p.1 ∧ 3 ≤ p.2), D p.1 * D p.2 := by
  unfold obstruction
  rw [← Finset.sum_filter_add_sum_filter_not ((antidiagonal (n + 1)).filter (fun p => 2 ≤ p.1 ∧ 2 ≤ p.2))
    (fun p => 3 ≤ p.1 ∧ 3 ≤ p.2)]
  have h1 : ((antidiagonal (n + 1)).filter (fun p => 2 ≤ p.1 ∧ 2 ≤ p.2)).filter
      (fun p => ¬ (3 ≤ p.1 ∧ 3 ≤ p.2)) = {(2, n - 1), (n - 1, 2)} := by
    ext ⟨i, j⟩
    simp only [mem_filter, HasAntidiagonal.mem_antidiagonal, mem_insert, mem_singleton, Prod.mk.injEq]
    omega
  have h2 : ((antidiagonal (n + 1)).filter (fun p => 2 ≤ p.1 ∧ 2 ≤ p.2)).filter
      (fun p => 3 ≤ p.1 ∧ 3 ≤ p.2) = (antidiagonal (n + 1)).filter (fun p => 3 ≤ p.1 ∧ 3 ≤ p.2) := by
    ext ⟨i, j⟩
    simp only [mem_filter, HasAntidiagonal.mem_antidiagonal]
    omega
  rw [h1, h2, sum_insert (by simp <;> omega), sum_singleton]
  abel

lemma obs_even (hε : ε.comp ε = LinearMap.id) (n : ℕ) (hn : 3 ≤ n)
    (D : ℕ → Module.End R (TensorAlgebra R V)) (h : IsCoA ε (n - 1) D) :
    IsEvenDer ε n (obstruction D n) := by
  have hD : ∀ p ∈ (antidiagonal (n + 1)).filter (fun p => 2 ≤ p.1 ∧ 2 ≤ p.2),
      IsOddDer ε p.1 (D p.1) ∧ IsOddDer ε p.2 (D p.2) := by
    intro p hp
    simp only [mem_filter, HasAntidiagonal.mem_antidiagonal] at hp
    exact ⟨h.2.1 _ (by omega) (by omega), h.2.1 _ (by omega) (by omega)⟩
  refine ⟨fun a b => ?_, fun a => ?_, fun v => ?_⟩
  · have hswap : ∑ p ∈ (antidiagonal (n + 1)).filter (fun p => 2 ≤ p.1 ∧ 2 ≤ p.2),
        sgn ε (D p.2 a) * D p.1 b =
        ∑ p ∈ (antidiagonal (n + 1)).filter (fun p => 2 ≤ p.1 ∧ 2 ≤ p.2), sgn ε (D p.1 a) * D p.2 b := by
      refine sum_nbij' Prod.swap Prod.swap ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) <;>
      · intro p hp
        simp only [mem_filter, HasAntidiagonal.mem_antidiagonal, Prod.fst_swap, Prod.snd_swap] at hp ⊢
        omega
    simp only [obstruction, LinearMap.sum_apply, Module.End.mul_apply]
    rw [sum_mul, mul_sum]
    have : ∀ p ∈ (antidiagonal (n + 1)).filter (fun p => 2 ≤ p.1 ∧ 2 ≤ p.2), D p.1 (D p.2 (a * b)) =
        D p.1 (D p.2 a) * b + a * D p.1 (D p.2 b) + (sgn ε (D p.2 a) * D p.1 b - sgn ε (D p.1 a) * D p.2 b) := by
      intro p hp
      obtain ⟨h1, h2⟩ := hD p hp
      have h3 : D p.1 (sgn ε a) = - sgn ε (D p.1 a) := by rw [h1.2.1, neg_neg]
      rw [h2.1, map_add, h1.1, h1.1, sgn_sgn hε, h3]
      noncomm_ring
    rw [sum_congr rfl this, sum_add_distrib, sum_add_distrib, sum_sub_distrib, hswap, sub_self, add_zero]
  · simp only [obstruction, LinearMap.sum_apply, Module.End.mul_apply, map_sum]
    refine sum_congr rfl fun p hp => ?_
    obtain ⟨h1, h2⟩ := hD p hp
    rw [h1.2.1, h2.2.1, map_neg, neg_neg]
  · simp only [obstruction, LinearMap.sum_apply, Module.End.mul_apply]
    refine Submodule.sum_mem _ fun p hp => ?_
    obtain ⟨h1, h2⟩ := hD p hp
    simp only [mem_filter, HasAntidiagonal.mem_antidiagonal] at hp
    have e1 : p.2 = (p.2 - 1) + 1 := by omega
    have e2 : n = (p.2 - 1) + p.1 := by omega
    have := odd_len h1 (p.2 - 1) (D p.2 (ι R v)) (by rw [← e1]; exact h2.2.2 v)
    rw [← e2] at this
    exact this

lemma obs_cocycle (n : ℕ) (hn : 3 ≤ n) (D : ℕ → Module.End R (TensorAlgebra R V))
    (h : IsCoA ε (n - 1) D) : D 1 * obstruction D n = obstruction D n * D 1 := by
  let d : ℕ → Module.End R (TensorAlgebra R V) := fun i => if i ≤ n - 1 then D i else 0
  have hd : ∀ i, i ≤ n - 1 → d i = D i := fun i hi => if_pos hi
  have d0 : d 0 = 0 := by rw [hd 0 (by omega), h.1]
  have dn : d n = 0 := if_neg (by omega)
  let S : ℕ → Module.End R (TensorAlgebra R V) := fun m => ∑ p ∈ antidiagonal m, d p.1 * d p.2
  have hS0 : S 0 = 0 := by simp [S, d0]
  have hS : ∀ m, m ≤ n → S m = 0 := by
    intro m hm
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · exact hS0
    obtain ⟨N, rfl⟩ : ∃ N, m = N + 1 := ⟨m - 1, by omega⟩
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp [S, d0, Finset.Nat.antidiagonal_succ]
    rw [← h.2.2 N hN (by omega)]
    refine sum_congr rfl fun p hp => ?_
    rw [HasAntidiagonal.mem_antidiagonal] at hp
    by_cases h1 : p.1 = N + 1
    · have h2 : p.2 = 0 := by omega
      rw [h2, d0, h.1, mul_zero, mul_zero]
    by_cases h2 : p.2 = N + 1
    · have h1 : p.1 = 0 := by omega
      rw [h1, d0, h.1, zero_mul, zero_mul]
    rw [hd _ (by omega), hd _ (by omega)]
  have hSn : S (n + 1) = obstruction D n := by
    show ∑ p ∈ antidiagonal (n + 1), d p.1 * d p.2 = _
    rw [sum_split d d0 n (by omega), dn, mul_zero, zero_mul, zero_add, zero_add]
    exact obs_congr n fun k _ hk => hd k hk
  let P : PowerSeries (Module.End R (TensorAlgebra R V)) := PowerSeries.mk d
  have hP : ∀ m, PowerSeries.coeff m (P * P) = S m := by
    intro m
    rw [PowerSeries.coeff_mul]
    simp only [P, PowerSeries.coeff_mk, S]
  have e := congrArg (PowerSeries.coeff (n + 2)) (mul_assoc P P P)
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul] at e
  simp only [hP] at e
  simp only [P, PowerSeries.coeff_mk] at e
  have hl : ∑ p ∈ antidiagonal (n + 2), S p.1 * d p.2 = S (n + 1) * d 1 := by
    rw [sum_eq_single (n + 1, 1)]
    · intro p hp hne
      rw [HasAntidiagonal.mem_antidiagonal] at hp
      by_cases h1 : p.1 ≤ n
      · rw [hS _ h1, zero_mul]
      · by_cases h2 : p.2 = 0
        · rw [h2, d0, mul_zero]
        · exact absurd (Prod.ext (by simp <;> omega) (by simp <;> omega)) hne
    · intro hh; exact absurd (by simp <;> omega) hh
  have hr : ∑ p ∈ antidiagonal (n + 2), d p.1 * S p.2 = d 1 * S (n + 1) := by
    rw [sum_eq_single (1, n + 1)]
    · intro p hp hne
      rw [HasAntidiagonal.mem_antidiagonal] at hp
      by_cases h1 : p.2 ≤ n
      · rw [hS _ h1, mul_zero]
      · by_cases h2 : p.1 = 0
        · rw [h2, d0, zero_mul]
        · exact absurd (Prod.ext (by simp <;> omega) (by simp <;> omega)) hne
    · intro hh; exact absurd (by simp <;> omega) hh
  rw [hl, hr, hSn, hd 1 (by omega)] at e
  exact e.symm

lemma d2_sq (D : ℕ → Module.End R (TensorAlgebra R V)) (n : ℕ) (hn : 4 ≤ n) (h : IsCoA ε (n - 1) D)
    (h1 : D 1 = 0) : D 2 * D 2 = 0 := by
  have h3 := h.2.2 3 (by omega) (by omega)
  rw [sum_split _ h.1 3 (by omega), h1, zero_mul, mul_zero, zero_add, zero_add] at h3
  have : (antidiagonal (3 + 1)).filter (fun p : ℕ × ℕ => 2 ≤ p.1 ∧ 2 ≤ p.2) = {(2, 2)} := by decide
  rw [obstruction, this, sum_singleton] at h3
  exact h3

lemma ext_iff' (n : ℕ) (hn : 3 ≤ n) (D : ℕ → Module.End R (TensorAlgebra R V))
    (h : IsCoA ε (n - 1) D) (E : Module.End R (TensorAlgebra R V)) :
    IsCoA ε n (Function.update D n E) ↔
      IsOddDer ε n E ∧ obstruction D n = - (D 1 * E + E * D 1) := by
  have u : ∀ k, k ≠ n → Function.update D n E k = D k := fun k hk => Function.update_of_ne hk _ _
  have u0 : Function.update D n E 0 = 0 := by rw [u 0 (by omega), h.1]
  have hs : ∑ p ∈ antidiagonal (n + 1), Function.update D n E p.1 * Function.update D n E p.2 =
      D 1 * E + E * D 1 + obstruction D n := by
    rw [sum_split _ u0 n (by omega), u 1 (by omega), Function.update_self]
    rw [obs_congr (E := D) n fun k _ hk => u k (by omega)]
  constructor
  · rintro ⟨-, h1, h2⟩
    refine ⟨by simpa using h1 n (by omega) le_rfl, ?_⟩
    have := h2 n (by omega) le_rfl
    rw [hs] at this
    exact eq_neg_of_add_eq_zero_right this
  · rintro ⟨h1, h2⟩
    refine ⟨u0, fun k hk hk' => ?_, fun N hN hN' => ?_⟩
    · by_cases e : k = n
      · subst e; simpa using h1
      · rw [u k e]; exact h.2.1 k hk (by omega)
    · by_cases e : N = n
      · subst e
        rw [hs, h2, add_neg_cancel]
      · rw [← h.2.2 N hN (by omega)]
        refine sum_congr rfl fun p hp => ?_
        rw [HasAntidiagonal.mem_antidiagonal] at hp
        by_cases a1 : p.1 = n
        · have : p.2 = 0 := by omega
          rw [this, u0, h.1, mul_zero, mul_zero]
        by_cases a2 : p.2 = n
        · have : p.1 = 0 := by omega
          rw [this, u0, h.1, zero_mul, zero_mul]
        rw [u _ a1, u _ a2]

lemma change (n : ℕ) (hn : 4 ≤ n) (D : ℕ → Module.End R (TensorAlgebra R V))
    (h : IsCoA ε (n - 1) D) (C : Module.End R (TensorAlgebra R V)) (hC : IsOddDer ε (n - 1) C)
    (hz : D 1 * C + C * D 1 = 0) :
    IsCoA ε (n - 1) (Function.update D (n - 1) (D (n - 1) + C)) ∧
      obstruction (Function.update D (n - 1) (D (n - 1) + C)) n =
        obstruction D n + (D 2 * C + C * D 2) := by
  have u : ∀ k, k ≠ n - 1 → Function.update D (n - 1) (D (n - 1) + C) k = D k :=
    fun k hk => Function.update_of_ne hk _ _
  have u0 : Function.update D (n - 1) (D (n - 1) + C) 0 = 0 := by rw [u 0 (by omega), h.1]
  refine ⟨⟨u0, fun k hk hk' => ?_, fun N hN hN' => ?_⟩, ?_⟩
  · by_cases e : k = n - 1
    · subst e
      rw [Function.update_self]
      exact odd_add (h.2.1 _ hk le_rfl) hC
    · rw [u k e]; exact h.2.1 k hk hk'
  · by_cases e : N = n - 1
    · subst e
      have hh := h.2.2 (n - 1) hN le_rfl
      rw [sum_split _ h.1 (n - 1) (by omega)] at hh
      rw [sum_split _ u0 (n - 1) (by omega), u 1 (by omega), Function.update_self,
        obs_congr (E := D) (n - 1) fun k _ hk => u k (by omega)]
      calc _ = (D 1 * D (n - 1) + D (n - 1) * D 1 + obstruction D (n - 1)) + (D 1 * C + C * D 1) := by
            noncomm_ring
        _ = 0 := by rw [hh, hz, add_zero]
    · rw [← h.2.2 N hN (by omega)]
      refine sum_congr rfl fun p hp => ?_
      rw [HasAntidiagonal.mem_antidiagonal] at hp
      by_cases a1 : p.1 = n - 1
      · have : p.2 = 0 := by omega
        rw [this, u0, h.1, mul_zero, mul_zero]
      by_cases a2 : p.2 = n - 1
      · have : p.1 = 0 := by omega
        rw [this, u0, h.1, zero_mul, zero_mul]
      rw [u _ a1, u _ a2]
  · rw [obs_split _ n hn, obs_split D n hn, u 2 (by omega), Function.update_self]
    have : ∑ p ∈ (antidiagonal (n + 1)).filter (fun p => 3 ≤ p.1 ∧ 3 ≤ p.2),
        Function.update D (n - 1) (D (n - 1) + C) p.1 * Function.update D (n - 1) (D (n - 1) + C) p.2 =
        ∑ p ∈ (antidiagonal (n + 1)).filter (fun p => 3 ≤ p.1 ∧ 3 ≤ p.2), D p.1 * D p.2 := by
      refine sum_congr rfl fun p hp => ?_
      simp only [mem_filter, HasAntidiagonal.mem_antidiagonal] at hp
      rw [u _ (by omega), u _ (by omega)]
    rw [this]
    noncomm_ring

end P50503

open P50503 Finset in
theorem OMA.solution : type_of% @OMA.S_mo_50503.main := by
  intro R V _ _ _ ε hε
  refine ⟨fun k f h1 h2 => ⟨oddD ε f, ⟨oddD_isOdd k f h1 h2, oddD_iota f⟩, fun E hE => ?_⟩, ?_⟩
  · exact odd_ext hE.1 (oddD_isOdd k f h1 h2) fun v => by rw [hE.2, oddD_iota]
  intro n D hn h
  refine ⟨obs_even hε n hn D h, obs_cocycle n hn D h, ?_, ?_, fun hn' C hC hz => change n hn' D h C hC hz, ?_⟩
  · exact exists_congr fun E => ext_iff' n hn D h E
  · intro E E' hE
    rw [ext_iff' n hn D h] at hE ⊢
    constructor
    · rintro ⟨a, b⟩
      refine ⟨odd_sub a hE.1, ?_⟩
      have e : D 1 * E + E * D 1 = D 1 * E' + E' * D 1 := neg_injective (hE.2.symm.trans b)
      calc D 1 * (E' - E) + (E' - E) * D 1 = (D 1 * E' + E' * D 1) - (D 1 * E + E * D 1) := by rw [mul_sub, sub_mul]; abel
        _ = 0 := by rw [e, sub_self]
    · rintro ⟨a, b⟩
      refine ⟨by simpa using odd_add a hE.1, ?_⟩
      rw [hE.2]
      congr 1
      have : (D 1 * E' + E' * D 1) = (D 1 * E + E * D 1) + (D 1 * (E' - E) + (E' - E) * D 1) := by
        rw [mul_sub, sub_mul]; abel
      rw [this, b, add_zero]
  · intro hn' h1 C
    have h2 := d2_sq D n hn' h h1
    have : D 2 * (D 2 * C + C * D 2) - (D 2 * C + C * D 2) * D 2 = (D 2 * D 2) * C - C * (D 2 * D 2) := by
      rw [mul_add, add_mul]; simp only [mul_assoc]; abel
    rw [this, h2, zero_mul, mul_zero, sub_zero]
