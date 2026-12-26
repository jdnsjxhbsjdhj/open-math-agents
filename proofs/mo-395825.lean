import OMAStatements.S_mo_395825

open OMA.S_mo_395825

namespace OMA.P395825

variable {K : Type} [Field K] {r s : ℕ}

theorem key_x (p : Fin r → ℕ) (lam : K) (x : Fin r → K) (i : Fin r) (hp : 0 < p i) :
    x i * dFx p lam x i = p i * (lam * ∏ k, x k ^ p k) := by
  have h1 : x i * x i ^ (p i - 1) = x i ^ p i := by
    rw [← pow_succ']
    congr 1
    omega
  have h2 := Finset.mul_prod_erase Finset.univ (fun k => x k ^ p k) (Finset.mem_univ i)
  unfold dFx
  calc x i * (lam * (p i : K) * x i ^ (p i - 1) * ∏ k ∈ Finset.univ.erase i, x k ^ p k)
      = p i * lam * ((x i * x i ^ (p i - 1)) * ∏ k ∈ Finset.univ.erase i, x k ^ p k) := by ring
    _ = p i * lam * (x i ^ p i * ∏ k ∈ Finset.univ.erase i, x k ^ p k) := by rw [h1]
    _ = p i * (lam * ∏ k, x k ^ p k) := by rw [h2]; ring

theorem key_y (q : Fin s → ℕ) (y : Fin s → K) (j : Fin s) (hq : 0 < q j) :
    y j * dFy q y j = -(q j * ∏ k, y k ^ q k) := by
  have h1 : y j * y j ^ (q j - 1) = y j ^ q j := by
    rw [← pow_succ']
    congr 1
    omega
  have h2 := Finset.mul_prod_erase Finset.univ (fun k => y k ^ q k) (Finset.mem_univ j)
  unfold dFy
  calc y j * -((q j : K) * y j ^ (q j - 1) * ∏ k ∈ Finset.univ.erase j, y k ^ q k)
      = -(q j * ((y j * y j ^ (q j - 1)) * ∏ k ∈ Finset.univ.erase j, y k ^ q k)) := by ring
    _ = -(q j * (y j ^ q j * ∏ k ∈ Finset.univ.erase j, y k ^ q k)) := by rw [h1]
    _ = -(q j * ∏ k, y k ^ q k) := by rw [h2]

theorem partA [CharZero K] (p : Fin r → ℕ) (q : Fin s → ℕ) (lam : K)
    (hp : ∀ i, 0 < p i) (hq : ∀ j, 0 < q j) (hlam : lam ≠ 0)
    (x : Fin r → K) (y : Fin s → K) (hx : ∀ i, x i ≠ 0) (hy : ∀ j, y j ≠ 0)
    (hV : OnV p q lam x y) :
    Sing p q lam x y ↔ ∃ t : K, t ≠ 0 ∧ (∀ i, x i = t * p i) ∧ ∀ j, y j = t * q j := by
  unfold OnV at hV
  unfold Sing
  obtain ⟨_, hF⟩ := hV
  set M : K := lam * ∏ k, x k ^ p k with hM
  have hM0 : M ≠ 0 :=
    mul_ne_zero hlam (Finset.prod_ne_zero_iff.2 fun k _ => pow_ne_zero _ (hx k))
  have hYM : ∏ k, y k ^ q k = M := hF.symm
  have hpK : ∀ i, (p i : K) ≠ 0 := fun i => Nat.cast_ne_zero.2 (hp i).ne'
  have hqK : ∀ j, (q j : K) ≠ 0 := fun j => Nat.cast_ne_zero.2 (hq j).ne'
  constructor
  · rintro ⟨c, hcx, hcy⟩
    by_cases hc : c = 0
    · refine ⟨1, one_ne_zero, fun i => ?_, fun j => ?_⟩
      · exfalso
        have := key_x p lam x i (hp i)
        try rw [← hM] at this
        rw [hcx i, hc, mul_zero] at this
        exact mul_ne_zero (hpK i) hM0 this.symm
      · exfalso
        have := key_y q y j (hq j)
        rw [hcy j, hc, neg_zero, mul_zero, hYM] at this
        exact mul_ne_zero (hqK j) hM0 (neg_eq_zero.1 this.symm)
    · refine ⟨M / c, div_ne_zero hM0 hc, fun i => ?_, fun j => ?_⟩
      · have := key_x p lam x i (hp i)
        try rw [← hM] at this
        rw [hcx i] at this
        rw [div_mul_eq_mul_div, eq_div_iff hc]
        linear_combination this
      · have := key_y q y j (hq j)
        rw [hcy j, hYM] at this
        rw [div_mul_eq_mul_div, eq_div_iff hc]
        linear_combination -this
  · rintro ⟨t, ht, htx, hty⟩
    refine ⟨M / t, fun i => ?_, fun j => ?_⟩
    · have := key_x p lam x i (hp i)
      try rw [← hM] at this
      rw [htx i] at this
      rw [eq_div_iff ht]
      have h' : (p i : K) * (t * dFx p lam x i - M) = 0 := by linear_combination this
      rcases mul_eq_zero.1 h' with h0 | h0
      · exact absurd h0 (hpK i)
      · linear_combination h0
    · have := key_y q y j (hq j)
      rw [hty j, hYM] at this
      rw [← neg_div, eq_div_iff ht]
      have h' : (q j : K) * (t * dFy q y j + M) = 0 := by linear_combination this
      rcases mul_eq_zero.1 h' with h0 | h0
      · exact absurd h0 (hqK j)
      · linear_combination h0

theorem prod_scale (n : ℕ) (a : Fin n → ℕ) (t : K) :
    ∏ i, ((t * a i) : K) ^ a i = t ^ (∑ i, a i) * ∏ i, (a i : K) ^ a i := by
  simp_rw [mul_pow]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

theorem partB [CharZero K] (p : Fin r → ℕ) (q : Fin s → ℕ) (lam : K)
    (hp : ∀ i, 0 < p i) (hq : ∀ j, 0 < q j) (hsum : ∑ i, p i = ∑ j, q j) (hlam : lam ≠ 0) :
    (∃ (x : Fin r → K) (y : Fin s → K), (∀ i, x i ≠ 0) ∧ (∀ j, y j ≠ 0) ∧ OnV p q lam x y ∧
        Sing p q lam x y) ↔
      lam * ∏ i, (p i : K) ^ p i = ∏ j, (q j : K) ^ q j := by
  constructor
  · rintro ⟨x, y, hx, hy, hV, hS⟩
    obtain ⟨t, ht, htx, hty⟩ := (partA p q lam hp hq hlam x y hx hy hV).1 hS
    unfold OnV at hV
    have hF := hV.2
    have ex : x = fun i => t * p i := funext htx
    have ey : y = fun j => t * q j := funext hty
    simp only [ex, ey] at hF
    rw [prod_scale, prod_scale, ← hsum] at hF
    have htS : t ^ (∑ i, p i) ≠ 0 := pow_ne_zero _ ht
    apply mul_left_cancel₀ htS
    linear_combination hF
  · intro h
    have hpK : ∀ i, (p i : K) ≠ 0 := fun i => Nat.cast_ne_zero.2 (hp i).ne'
    have hqK : ∀ j, (q j : K) ≠ 0 := fun j => Nat.cast_ne_zero.2 (hq j).ne'
    have hV : OnV p q lam (fun i => (p i : K)) (fun j => (q j : K)) := by
      unfold OnV
      refine ⟨?_, h⟩
      rw [← Nat.cast_sum, ← Nat.cast_sum, hsum]
    refine ⟨_, _, hpK, hqK, hV, ?_⟩
    exact (partA p q lam hp hq hlam _ _ hpK hqK hV).2 ⟨1, one_ne_zero, fun i => by simp,
      fun j => by simp⟩

theorem prod_zero_of (n : ℕ) (a : Fin n → ℕ) (z : Fin n → K) (S : Finset (Fin n)) (k : Fin n)
    (hk : k ∈ S) (hz : z k = 0) (ha : 0 < a k) : ∏ m ∈ S, z m ^ a m = 0 :=
  Finset.prod_eq_zero hk (by rw [hz]; exact zero_pow ha.ne')

theorem partC (p : Fin r → ℕ) (q : Fin s → ℕ) (lam : K) (hr : 3 ≤ r) (hs : 3 ≤ s)
    (hp : ∀ i, 0 < p i) (hq : ∀ j, 0 < q j) :
    OnV p q lam (e2 r : Fin r → K) (e2 s : Fin s → K) ∧ (∀ i, dFx p lam (e2 r : Fin r → K) i = 0) ∧ (∀ j, dFy q (e2 s : Fin s → K) j = 0) ∧
      Sing p q lam (e2 r : Fin r → K) (e2 s : Fin s → K) := by
  have sum_e2 : ∀ n, 3 ≤ n → ∑ i : Fin n, (e2 n : Fin n → K) i = 1 := by
    intro n hn
    rw [Finset.sum_eq_single (⟨2, by omega⟩ : Fin n)]
    · simp [e2]
    · intro b _ hb
      have : (b : ℕ) ≠ 2 := fun h => hb (Fin.ext h)
      simp [e2, this]
    · simp
  have e2_zero : ∀ n (i : Fin n), (i : ℕ) ≠ 2 → (e2 n : Fin n → K) i = 0 := by
    intro n i hi
    simp [e2, hi]
  have hx0 : ∏ i, (e2 r : Fin r → K) i ^ p i = 0 :=
    prod_zero_of r p _ _ ⟨0, by omega⟩ (Finset.mem_univ _) (e2_zero r _ (by simp)) (hp _)
  have hy0 : ∏ j, (e2 s : Fin s → K) j ^ q j = 0 :=
    prod_zero_of s q _ _ ⟨0, by omega⟩ (Finset.mem_univ _) (e2_zero s _ (by simp)) (hq _)
  have hdx : ∀ i, dFx p lam (e2 r : Fin r → K) i = 0 := by
    intro i
    unfold dFx
    by_cases hi : (i : ℕ) = 0
    · rw [prod_zero_of r p _ _ ⟨1, by omega⟩
        (Finset.mem_erase.2 ⟨fun h => by rw [← h] at hi; simp at hi, Finset.mem_univ _⟩)
        (e2_zero r _ (by simp)) (hp _), mul_zero]
    · rw [prod_zero_of r p _ _ ⟨0, by omega⟩
        (Finset.mem_erase.2 ⟨fun h => hi (by rw [← h]), Finset.mem_univ _⟩)
        (e2_zero r _ (by simp)) (hp _), mul_zero]
  have hdy : ∀ j, dFy q (e2 s : Fin s → K) j = 0 := by
    intro j
    unfold dFy
    by_cases hj : (j : ℕ) = 0
    · rw [prod_zero_of s q _ _ ⟨1, by omega⟩
        (Finset.mem_erase.2 ⟨fun h => by rw [← h] at hj; simp at hj, Finset.mem_univ _⟩)
        (e2_zero s _ (by simp)) (hq _), mul_zero, neg_zero]
    · rw [prod_zero_of s q _ _ ⟨0, by omega⟩
        (Finset.mem_erase.2 ⟨fun h => hj (by rw [← h]), Finset.mem_univ _⟩)
        (e2_zero s _ (by simp)) (hq _), mul_zero, neg_zero]
  refine ⟨?_, hdx, hdy, ?_⟩
  · unfold OnV
    exact ⟨by rw [sum_e2 r hr, sum_e2 s hs], by rw [hx0, hy0, mul_zero]⟩
  · unfold Sing
    exact ⟨0, hdx, fun j => by rw [hdy j, neg_zero]⟩

end OMA.P395825

open OMA.P395825 in
theorem OMA.solution : type_of% @OMA.S_mo_395825.main :=
  ⟨fun _ _ _ _ _ p q lam hp hq hsum hlam =>
    ⟨fun x y hx hy hV => partA p q lam hp hq hlam x y hx hy hV, partB p q lam hp hq hsum hlam⟩,
   fun _ _ _ _ p q lam hr hs hp hq => partC p q lam hr hs hp hq⟩
