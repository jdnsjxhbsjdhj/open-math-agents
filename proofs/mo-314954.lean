import OMAStatements.S_mo_314954

namespace OMA.P_mo_314954

open OMA.S_mo_314954

section SmoothAlgebra

lemma iteratedDeriv_const_succ (c : ℝ) :
    ∀ k : ℕ, iteratedDeriv (k + 1) (fun _ : ℝ => c) = fun _ : ℝ => 0 := by
  intro k
  induction k with
  | zero =>
    ext x
    rw [iteratedDeriv_succ, iteratedDeriv_zero, deriv_const]
  | succ m ih =>
    ext x
    rw [iteratedDeriv_succ, ih, deriv_const]

lemma smooth_const (c : ℝ) : Smooth (fun _ : ℝ => c) := by
  intro n
  cases n with
  | zero =>
    rw [iteratedDeriv_zero]
    exact differentiable_const c
  | succ k =>
    rw [iteratedDeriv_const_succ]
    exact differentiable_const 0

lemma iteratedDeriv_const_mul {f : ℝ → ℝ} (hf : Smooth f) (c : ℝ) :
    ∀ n : ℕ, iteratedDeriv n (fun t => c * f t) = fun t => c * iteratedDeriv n f t := by
  intro n
  induction n with
  | zero =>
    ext t
    simp [iteratedDeriv_zero]
  | succ k ih =>
    ext t
    rw [iteratedDeriv_succ, ih, iteratedDeriv_succ]
    exact deriv_const_mul c (hf k t)

lemma iteratedDeriv_reflect {f : ℝ → ℝ} (hf : Smooth f) :
    ∀ n : ℕ, iteratedDeriv n (fun t => f (2 - t)) =
      fun t => (-1 : ℝ) ^ n * iteratedDeriv n f (2 - t) := by
  intro n
  induction n with
  | zero =>
    ext t
    simp [iteratedDeriv_zero]
  | succ k ih =>
    ext t
    rw [iteratedDeriv_succ, ih, iteratedDeriv_succ]
    have hsub : HasDerivAt (fun x : ℝ => 2 - x) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub (2 : ℝ)
    have hcomp : HasDerivAt (fun x : ℝ => iteratedDeriv k f (2 - x))
        (deriv (iteratedDeriv k f) (2 - t) * (-1)) t :=
      HasDerivAt.comp t (hf k (2 - t)).hasDerivAt hsub
    have hmul : HasDerivAt (fun x : ℝ => (-1 : ℝ) ^ k * iteratedDeriv k f (2 - x))
        ((-1 : ℝ) ^ k * (deriv (iteratedDeriv k f) (2 - t) * (-1))) t :=
      hcomp.const_mul ((-1 : ℝ) ^ k)
    rw [hmul.deriv]
    ring

lemma iteratedDeriv_mul_leibniz {f g : ℝ → ℝ} (hf : Smooth f) (hg : Smooth g) :
    ∀ n : ℕ, iteratedDeriv n (fun t => f t * g t) =
      fun t => ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * iteratedDeriv k f t * iteratedDeriv (n - k) g t := by
  intro n
  induction n with
  | zero =>
    ext t
    simp [iteratedDeriv_zero]
  | succ m ih =>
    ext t
    rw [iteratedDeriv_succ, ih]
    have hterm : ∀ k ∈ Finset.range (m + 1),
        HasDerivAt
          (fun x : ℝ => (m.choose k : ℝ) * iteratedDeriv k f x * iteratedDeriv (m - k) g x)
          ((m.choose k : ℝ) * iteratedDeriv (k + 1) f t * iteratedDeriv (m - k) g t +
           (m.choose k : ℝ) * iteratedDeriv k f t * iteratedDeriv (m - k + 1) g t) t := by
      intro k _
      have h1 : HasDerivAt (fun x : ℝ => (m.choose k : ℝ) * iteratedDeriv k f x)
          ((m.choose k : ℝ) * iteratedDeriv (k + 1) f t) t := by
        simpa [iteratedDeriv_succ] using (hf k t).hasDerivAt.const_mul (m.choose k : ℝ)
      have h2 : HasDerivAt (iteratedDeriv (m - k) g)
          (iteratedDeriv (m - k + 1) g t) t := by
        simpa [iteratedDeriv_succ] using (hg (m - k) t).hasDerivAt
      simpa [mul_assoc] using h1.fun_mul h2
    have hsum : HasDerivAt
        (fun x : ℝ => ∑ k ∈ Finset.range (m + 1),
          (m.choose k : ℝ) * iteratedDeriv k f x * iteratedDeriv (m - k) g x)
        (∑ k ∈ Finset.range (m + 1),
          ((m.choose k : ℝ) * iteratedDeriv (k + 1) f t * iteratedDeriv (m - k) g t +
           (m.choose k : ℝ) * iteratedDeriv k f t * iteratedDeriv (m - k + 1) g t)) t :=
      HasDerivAt.fun_sum hterm
    rw [hsum.deriv, Finset.sum_add_distrib]
    rw [Finset.sum_range_succ' (fun k =>
      ((m + 1).choose k : ℝ) * iteratedDeriv k f t * iteratedDeriv (m + 1 - k) g t) (m + 1)]
    have hsplit :
        ∑ k ∈ Finset.range (m + 1),
          ((m + 1).choose (k + 1) : ℝ) * iteratedDeriv (k + 1) f t *
            iteratedDeriv (m + 1 - (k + 1)) g t =
        (∑ k ∈ Finset.range (m + 1),
          (m.choose k : ℝ) * iteratedDeriv (k + 1) f t * iteratedDeriv (m - k) g t) +
        (∑ k ∈ Finset.range (m + 1),
          (m.choose (k + 1) : ℝ) * iteratedDeriv (k + 1) f t * iteratedDeriv (m - k) g t) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_
      intro k _
      have hch : ((m + 1).choose (k + 1) : ℝ) = (m.choose k : ℝ) + (m.choose (k + 1) : ℝ) := by
        exact_mod_cast Nat.choose_succ_succ m k
      have hsub : m + 1 - (k + 1) = m - k := by omega
      rw [hch, hsub]
      ring
    rw [hsplit]
    have hdrop :
        ∑ k ∈ Finset.range (m + 1),
          (m.choose (k + 1) : ℝ) * iteratedDeriv (k + 1) f t * iteratedDeriv (m - k) g t =
        ∑ k ∈ Finset.range m,
          (m.choose (k + 1) : ℝ) * iteratedDeriv (k + 1) f t * iteratedDeriv (m - k) g t := by
      rw [Finset.sum_range_succ]
      simp
    rw [hdrop]
    have hsum2 :
        ∑ k ∈ Finset.range (m + 1),
          (m.choose k : ℝ) * iteratedDeriv k f t * iteratedDeriv (m - k + 1) g t =
        (∑ k ∈ Finset.range m,
          (m.choose (k + 1) : ℝ) * iteratedDeriv (k + 1) f t * iteratedDeriv (m - k) g t) +
        ((m + 1).choose 0 : ℝ) * iteratedDeriv 0 f t * iteratedDeriv (m + 1 - 0) g t := by
      rw [Finset.sum_range_succ' (fun k =>
        (m.choose k : ℝ) * iteratedDeriv k f t * iteratedDeriv (m - k + 1) g t) m]
      congr 1
      · refine Finset.sum_congr rfl ?_
        intro k hk
        have hkm : k < m := Finset.mem_range.mp hk
        have hsub : m - (k + 1) + 1 = m - k := by omega
        rw [hsub]
      · simp
    rw [hsum2]
    ring

lemma smooth_mul {f g : ℝ → ℝ} (hf : Smooth f) (hg : Smooth g) :
    Smooth (fun t => f t * g t) := by
  intro n
  rw [iteratedDeriv_mul_leibniz hf hg n]
  intro x
  refine DifferentiableAt.fun_sum ?_
  intro k _
  exact ((hf k x).const_mul (n.choose k : ℝ)).mul (hg (n - k) x)

lemma smooth_finset_prod {ι : Type} (S : Finset ι) (L : ι → ℝ → ℝ)
    (hL : ∀ i ∈ S, Smooth (L i)) :
    Smooth (fun t => ∏ i ∈ S, L i t) := by
  classical
  induction S using Finset.induction with
  | empty =>
    simpa using smooth_const (1 : ℝ)
  | insert a s ha ih =>
    have haL : Smooth (L a) := hL a (Finset.mem_insert_self a s)
    have hsL : Smooth (fun t => ∏ i ∈ s, L i t) :=
      ih (fun i hi => hL i (Finset.mem_insert_of_mem hi))
    have heq : (fun t => ∏ i ∈ insert a s, L i t) = (fun t => L a t * ∏ i ∈ s, L i t) := by
      ext t
      exact Finset.prod_insert ha
    rw [heq]
    exact smooth_mul haL hsL

end SmoothAlgebra

section Part1_Parity

lemma fe_deriv_symmetry {Λ : ℝ → ℝ} {w : ℝ} (hΛ : Smooth Λ)
    (hfe : ∀ s : ℝ, Λ (2 - s) = w * Λ s) (k : ℕ) :
    (-1 : ℝ) ^ k * iteratedDeriv k Λ 1 = w * iteratedDeriv k Λ 1 := by
  have heq : (fun t : ℝ => Λ (2 - t)) = (fun t : ℝ => w * Λ t) := funext hfe
  have h1 := congrArg (fun f : ℝ → ℝ => iteratedDeriv k f 1) heq
  rw [iteratedDeriv_reflect hΛ k, iteratedDeriv_const_mul hΛ w k] at h1
  dsimp only at h1
  have h21 : (2 : ℝ) - 1 = 1 := by norm_num
  rw [h21] at h1
  exact h1

lemma part1 (Λ : ℝ → ℝ) (w : ℝ) (hΛ : Smooth Λ) (_hw : w = 1 ∨ w = -1)
    (hfe : ∀ s : ℝ, Λ (2 - s) = w * Λ s) :
    (∀ k : ℕ, (-1 : ℝ) ^ k * iteratedDeriv k Λ 1 = w * iteratedDeriv k Λ 1) ∧
    (w = 1 →
      (∀ m : ℕ, iteratedDeriv (2 * m + 1) Λ 1 = 0) ∧
      (∀ r : ℕ, HasExactAnalyticRank Λ r → Even r) ∧
      (Λ 1 = 0 → HasVanishingOrderAtOne Λ 2)) ∧
    (w = -1 →
      (∀ m : ℕ, iteratedDeriv (2 * m) Λ 1 = 0) ∧
      (∀ r : ℕ, HasExactAnalyticRank Λ r → Odd r) ∧
      HasVanishingOrderAtOne Λ 1 ∧
      (deriv Λ 1 = 0 → HasVanishingOrderAtOne Λ 3)) := by
  have hsym := fe_deriv_symmetry hΛ hfe
  refine ⟨hsym, ?_, ?_⟩
  · intro hw1
    have hodd : ∀ m : ℕ, iteratedDeriv (2 * m + 1) Λ 1 = 0 := by
      intro m
      have h := hsym (2 * m + 1)
      rw [hw1] at h
      have hpow : (-1 : ℝ) ^ (2 * m + 1) = -1 := by
        rw [pow_succ, pow_mul]
        norm_num
      rw [hpow] at h
      linarith
    refine ⟨hodd, ?_, ?_⟩
    · intro r hr
      by_contra hne
      rcases Nat.not_even_iff_odd.mp hne with ⟨m, rfl⟩
      exact hr.2 (hodd m)
    · intro h0 j hj
      interval_cases j
      · simpa [iteratedDeriv_zero] using h0
      · simpa using hodd 0
  · intro hwm1
    have heven : ∀ m : ℕ, iteratedDeriv (2 * m) Λ 1 = 0 := by
      intro m
      have h := hsym (2 * m)
      rw [hwm1] at h
      have hpow : (-1 : ℝ) ^ (2 * m) = 1 := by
        rw [pow_mul]
        norm_num
      rw [hpow] at h
      linarith
    refine ⟨heven, ?_, ?_, ?_⟩
    · intro r hr
      by_contra hno
      rcases Nat.not_odd_iff_even.mp hno with ⟨m, rfl⟩
      have hm : m + m = 2 * m := by omega
      rw [hm] at hr
      exact hr.2 (heven m)
    · intro j hj
      interval_cases j
      simpa using heven 0
    · intro hd1 j hj
      interval_cases j
      · simpa using heven 0
      · simpa [iteratedDeriv_one] using hd1
      · simpa using heven 1

end Part1_Parity

section Part2_GammaInvariance

lemma leading_deriv_mul_left {γ L : ℝ → ℝ} (hγ : Smooth γ) (hL : Smooth L)
    {r : ℕ} (hord : HasVanishingOrderAtOne L r) :
    iteratedDeriv r (fun s => γ s * L s) 1 = γ 1 * iteratedDeriv r L 1 := by
  rw [iteratedDeriv_mul_leibniz hγ hL r]
  dsimp only
  rw [Finset.sum_eq_single 0]
  · simp [iteratedDeriv_zero]
  · intro k hk hk0
    have hlt : r - k < r := by
      have hkr : k < r + 1 := Finset.mem_range.mp hk
      omega
    rw [hord (r - k) hlt]
    ring
  · intro h0
    exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ r)) h0

lemma vanishing_order_gamma_iff {γ L : ℝ → ℝ} (hγ : Smooth γ) (hL : Smooth L)
    (hγ1 : γ 1 ≠ 0) (r : ℕ) :
    HasVanishingOrderAtOne (fun s => γ s * L s) r ↔ HasVanishingOrderAtOne L r := by
  constructor
  · intro hΛ
    induction r with
    | zero =>
      intro j hj
      exact absurd hj (Nat.not_lt_zero j)
    | succ m ih =>
      have hm : HasVanishingOrderAtOne L m :=
        ih (fun j hj => hΛ j (Nat.lt_succ_of_lt hj))
      have hlead := leading_deriv_mul_left hγ hL hm
      have hzero : iteratedDeriv m (fun s => γ s * L s) 1 = 0 :=
        hΛ m (Nat.lt_succ_self m)
      rw [hlead] at hzero
      have hLm : iteratedDeriv m L 1 = 0 := (mul_eq_zero.mp hzero).resolve_left hγ1
      intro j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
      · exact hm j hlt
      · exact hLm
  · intro hL_ord j hj
    have hj_ord : HasVanishingOrderAtOne L j :=
      fun i hi => hL_ord i (lt_trans hi hj)
    rw [leading_deriv_mul_left hγ hL hj_ord, hL_ord j hj, mul_zero]

lemma exact_rank_gamma_iff {γ L : ℝ → ℝ} (hγ : Smooth γ) (hL : Smooth L)
    (hγ1 : γ 1 ≠ 0) (r : ℕ) :
    HasExactAnalyticRank (fun s => γ s * L s) r ↔ HasExactAnalyticRank L r := by
  constructor
  · rintro ⟨hord, hne⟩
    have hL_ord : HasVanishingOrderAtOne L r :=
      (vanishing_order_gamma_iff hγ hL hγ1 r).mp hord
    rw [leading_deriv_mul_left hγ hL hL_ord] at hne
    exact ⟨hL_ord, right_ne_zero_of_mul hne⟩
  · rintro ⟨hL_ord, hne⟩
    have hΛ_ord : HasVanishingOrderAtOne (fun s => γ s * L s) r :=
      (vanishing_order_gamma_iff hγ hL hγ1 r).mpr hL_ord
    refine ⟨hΛ_ord, ?_⟩
    rw [leading_deriv_mul_left hγ hL hL_ord]
    exact mul_ne_zero hγ1 hne

lemma part2 (γ L : ℝ → ℝ) (hγ : Smooth γ) (hL : Smooth L) (hγ1 : γ 1 ≠ 0) :
    (∀ r : ℕ, HasVanishingOrderAtOne (fun s => γ s * L s) r ↔ HasVanishingOrderAtOne L r) ∧
    (∀ r : ℕ, HasVanishingOrderAtOne L r →
      iteratedDeriv r (fun s => γ s * L s) 1 = γ 1 * iteratedDeriv r L 1) ∧
    (∀ r : ℕ, HasExactAnalyticRank (fun s => γ s * L s) r ↔ HasExactAnalyticRank L r) ∧
    (∀ w : ℝ, (w = 1 ∨ w = -1) → (∀ s : ℝ, γ (2 - s) * L (2 - s) = w * (γ s * L s)) →
      (w = 1 → (∀ r : ℕ, HasExactAnalyticRank L r → Even r) ∧
        (L 1 = 0 → HasVanishingOrderAtOne L 2)) ∧
      (w = -1 → (∀ r : ℕ, HasExactAnalyticRank L r → Odd r) ∧
        HasVanishingOrderAtOne L 1 ∧
        (deriv L 1 = 0 → HasVanishingOrderAtOne L 3))) := by
  refine ⟨vanishing_order_gamma_iff hγ hL hγ1,
          fun r hord => leading_deriv_mul_left hγ hL hord,
          exact_rank_gamma_iff hγ hL hγ1, ?_⟩
  intro w hw hfe
  have hΛ : Smooth (fun s => γ s * L s) := smooth_mul hγ hL
  have hp1 := part1 (fun s => γ s * L s) w hΛ hw hfe
  refine ⟨?_, ?_⟩
  · intro hw1
    have h1 := hp1.2.1 hw1
    refine ⟨fun r hr => h1.2.1 r ((exact_rank_gamma_iff hγ hL hγ1 r).mpr hr), ?_⟩
    intro hL1
    have hΛ1 : γ 1 * L 1 = 0 := by rw [hL1, mul_zero]
    exact (vanishing_order_gamma_iff hγ hL hγ1 2).mp (h1.2.2 hΛ1)
  · intro hwm1
    have h1 := hp1.2.2 hwm1
    have hL_ord1 : HasVanishingOrderAtOne L 1 :=
      (vanishing_order_gamma_iff hγ hL hγ1 1).mp h1.2.2.1
    refine ⟨fun r hr => h1.2.1 r ((exact_rank_gamma_iff hγ hL hγ1 r).mpr hr), hL_ord1, ?_⟩
    intro hdL1
    have hL1 : L 1 = 0 := by
      simpa [iteratedDeriv_zero] using hL_ord1 0 Nat.zero_lt_one
    have hdΛ1 : deriv (fun s => γ s * L s) 1 = 0 := by
      have hmul : HasDerivAt (fun s => γ s * L s) (deriv γ 1 * L 1 + γ 1 * deriv L 1) 1 := by
        simpa [iteratedDeriv_zero] using (hγ 0 1).hasDerivAt.fun_mul (hL 0 1).hasDerivAt
      rw [hmul.deriv, hL1, hdL1]
      ring
    exact (vanishing_order_gamma_iff hγ hL hγ1 3).mp (h1.2.2.2 hdΛ1)

end Part2_GammaInvariance

section Part3_ProductAdditivity

lemma mul_vanishing_order_and_leading {f g : ℝ → ℝ} (hf : Smooth f) (hg : Smooth g)
    {a b : ℕ} (hfa : HasVanishingOrderAtOne f a) (hgb : HasVanishingOrderAtOne g b) :
    HasVanishingOrderAtOne (fun s => f s * g s) (a + b) ∧
    iteratedDeriv (a + b) (fun s => f s * g s) 1 =
      ((a + b).choose a : ℝ) * iteratedDeriv a f 1 * iteratedDeriv b g 1 := by
  constructor
  · intro j hj
    rw [iteratedDeriv_mul_leibniz hf hg j]
    dsimp only
    refine Finset.sum_eq_zero ?_
    intro k hk
    have hkj : k ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    by_cases hka : k < a
    · rw [hfa k hka]
      ring
    · have hjb : j - k < b := by omega
      rw [hgb (j - k) hjb]
      ring
  · rw [iteratedDeriv_mul_leibniz hf hg (a + b)]
    dsimp only
    rw [Finset.sum_eq_single a]
    · simp
    · intro k hk hka
      have hkab : k ≤ a + b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      by_cases hlt : k < a
      · rw [hfa k hlt]
        ring
      · have hgt : a + b - k < b := by omega
        rw [hgb (a + b - k) hgt]
        ring
    · intro ha_not
      exact absurd (Finset.mem_range.mpr (by omega)) ha_not

lemma part3 (ι : Type) (S : Finset ι) (L : ι → ℝ → ℝ) (r : ι → ℕ)
    (hL : ∀ i ∈ S, Smooth (L i))
    (hord : ∀ i ∈ S, HasVanishingOrderAtOne (L i) (r i)) :
    HasVanishingOrderAtOne (fun s => ∏ i ∈ S, L i s) (∑ i ∈ S, r i) ∧
    iteratedDeriv (∑ i ∈ S, r i) (fun s => ∏ i ∈ S, L i s) 1 =
      (((∑ i ∈ S, r i).factorial : ℝ) / (∏ i ∈ S, ((r i).factorial : ℝ))) *
        ∏ i ∈ S, iteratedDeriv (r i) (L i) 1 ∧
    ((∀ i ∈ S, HasExactAnalyticRank (L i) (r i)) →
      HasExactAnalyticRank (fun s => ∏ i ∈ S, L i s) (∑ i ∈ S, r i)) := by
  classical
  have hmain :
      HasVanishingOrderAtOne (fun s => ∏ i ∈ S, L i s) (∑ i ∈ S, r i) ∧
      iteratedDeriv (∑ i ∈ S, r i) (fun s => ∏ i ∈ S, L i s) 1 =
        (((∑ i ∈ S, r i).factorial : ℝ) / (∏ i ∈ S, ((r i).factorial : ℝ))) *
          ∏ i ∈ S, iteratedDeriv (r i) (L i) 1 := by
    induction S using Finset.induction with
    | empty =>
      constructor
      · intro j hj
        exact absurd hj (Nat.not_lt_zero j)
      · simp [iteratedDeriv_zero]
    | insert a s ha ih =>
      have ha_sm : Smooth (L a) := hL a (Finset.mem_insert_self a s)
      have hs_sm_all : ∀ i ∈ s, Smooth (L i) := fun i hi => hL i (Finset.mem_insert_of_mem hi)
      have hs_sm : Smooth (fun t => ∏ i ∈ s, L i t) := smooth_finset_prod s L hs_sm_all
      have ha_ord : HasVanishingOrderAtOne (L a) (r a) := hord a (Finset.mem_insert_self a s)
      have hs_ord_all : ∀ i ∈ s, HasVanishingOrderAtOne (L i) (r i) :=
        fun i hi => hord i (Finset.mem_insert_of_mem hi)
      rcases ih hs_sm_all hs_ord_all with ⟨hs_ord, hs_lead⟩
      have hprod_eq : (fun t => ∏ i ∈ insert a s, L i t) =
          (fun t => L a t * ∏ i ∈ s, L i t) := by
        ext t
        exact Finset.prod_insert ha
      rw [hprod_eq, Finset.sum_insert ha]
      rcases mul_vanishing_order_and_leading ha_sm hs_sm ha_ord hs_ord with ⟨hord', hlead'⟩
      refine ⟨hord', ?_⟩
      rw [hlead', hs_lead, Finset.prod_insert ha, Finset.prod_insert ha]
      set A := r a
      set B := ∑ i ∈ s, r i
      have hA_ne : (A.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero A
      have hB_ne : (B.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero B
      have hP_ne : (∏ i ∈ s, ((r i).factorial : ℝ)) ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]
        intro i _
        exact_mod_cast Nat.factorial_ne_zero (r i)
      have hch_nat : (A + B).choose A * A.factorial * B.factorial = (A + B).factorial := by
        have h := Nat.add_choose_mul_factorial_mul_factorial B A
        rw [Nat.add_comm B A] at h
        linarith
      have hch : ((A + B).choose A : ℝ) * (A.factorial : ℝ) * (B.factorial : ℝ) =
          ((A + B).factorial : ℝ) := by
        exact_mod_cast hch_nat
      have hch_div : ((A + B).choose A : ℝ) =
          ((A + B).factorial : ℝ) / ((A.factorial : ℝ) * (B.factorial : ℝ)) := by
        field_simp [hA_ne, hB_ne]
        linarith
      rw [hch_div]
      field_simp [hA_ne, hB_ne, hP_ne]
  refine ⟨hmain.1, hmain.2, ?_⟩
  intro hexact
  refine ⟨hmain.1, ?_⟩
  rw [hmain.2]
  have hnum : (((∑ i ∈ S, r i).factorial : ℝ)) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero (∑ i ∈ S, r i)
  have hden : (∏ i ∈ S, ((r i).factorial : ℝ)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro i _
    exact_mod_cast Nat.factorial_ne_zero (r i)
  have hprod : (∏ i ∈ S, iteratedDeriv (r i) (L i) 1) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro i hi
    exact (hexact i hi).2
  exact mul_ne_zero (div_ne_zero hnum hden) hprod

end Part3_ProductAdditivity

section Part4_Multiquadratic

lemma prod_pm_one {ι : Type} (S : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ S, f i = 1 ∨ f i = -1) :
    (∏ i ∈ S, f i) = 1 ∨ (∏ i ∈ S, f i) = -1 := by
  classical
  induction S using Finset.induction with
  | empty =>
    left
    simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    rcases hf a (Finset.mem_insert_self a s) with h1 | h1 <;>
    rcases ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) with h2 | h2
    · left; rw [h1, h2]; norm_num
    · right; rw [h1, h2]; norm_num
    · right; rw [h1, h2]; norm_num
    · left; rw [h1, h2]; norm_num

lemma twistRootNumber_pm_one {n : ℕ} (w0 : ℝ) (ε : Fin n → ℝ)
    (hw0 : w0 = 1 ∨ w0 = -1) (hε : ∀ i : Fin n, ε i = 1 ∨ ε i = -1)
    (v : Fin n → Bool) :
    twistRootNumber w0 ε v = 1 ∨ twistRootNumber w0 ε v = -1 := by
  unfold twistRootNumber
  have hprod : (∏ i : Fin n, if v i then ε i else 1) = 1 ∨
      (∏ i : Fin n, if v i then ε i else 1) = -1 := by
    refine prod_pm_one Finset.univ _ ?_
    intro i _
    cases v i
    · left; simp
    · simpa using hε i
  rcases hw0 with h1 | h1 <;> rcases hprod with h2 | h2
  · left; rw [h1, h2]; norm_num
  · right; rw [h1, h2]; norm_num
  · right; rw [h1, h2]; norm_num
  · left; rw [h1, h2]; norm_num

lemma twistRootNumber_flip {n : ℕ} (w0 : ℝ) (ε : Fin n → ℝ)
    (i0 : Fin n) (hε0 : ε i0 = -1) (v : Fin n → Bool) :
    twistRootNumber w0 ε (Function.update v i0 (!v i0)) = -twistRootNumber w0 ε v := by
  unfold twistRootNumber
  have h1 := Finset.mul_prod_erase Finset.univ
    (fun i : Fin n => if Function.update v i0 (!v i0) i then ε i else 1) (Finset.mem_univ i0)
  have h2 := Finset.mul_prod_erase Finset.univ
    (fun i : Fin n => if v i then ε i else 1) (Finset.mem_univ i0)
  have hrest :
      ∏ i ∈ Finset.univ.erase i0,
        (if Function.update v i0 (!v i0) i then ε i else 1) =
      ∏ i ∈ Finset.univ.erase i0, (if v i then ε i else 1) := by
    refine Finset.prod_congr rfl ?_
    intro i hi
    have hne : i ≠ i0 := (Finset.mem_erase.mp hi).1
    rw [Function.update_of_ne hne]
  rw [← h1, ← h2, hrest, Function.update_self]
  cases v i0 <;> simp [hε0]

lemma card_odd_twists_flip {n : ℕ} (w0 : ℝ) (ε : Fin n → ℝ)
    (hw0 : w0 = 1 ∨ w0 = -1) (hε : ∀ i : Fin n, ε i = 1 ∨ ε i = -1)
    (hflip : ∃ i : Fin n, ε i = -1) :
    (Finset.univ.filter (fun v : Fin n → Bool => twistRootNumber w0 ε v = -1)).card =
      2 ^ (n - 1) := by
  classical
  rcases hflip with ⟨i0, hε0⟩
  set Sneg := Finset.univ.filter (fun v : Fin n → Bool => twistRootNumber w0 ε v = -1)
  set Spos := Finset.univ.filter (fun v : Fin n → Bool => twistRootNumber w0 ε v = 1)
  have hcard_eq : Sneg.card = Spos.card := by
    refine Finset.card_bij (fun v _ => Function.update v i0 (!v i0)) ?_ ?_ ?_
    · intro v hv
      have hvw : twistRootNumber w0 ε v = -1 := (Finset.mem_filter.mp hv).2
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [twistRootNumber_flip w0 ε i0 hε0 v, hvw]
      norm_num
    · intro u _ v _ huv
      have hstep := congrArg (fun f => Function.update f i0 (!f i0)) huv
      have hinv : ∀ f : Fin n → Bool,
          Function.update (Function.update f i0 (!f i0)) i0
            (!(Function.update f i0 (!f i0) i0)) = f := by
        intro f
        ext j
        by_cases hj : j = i0
        · subst hj; simp
        · simp [hj]
      simpa [hinv] using hstep
    · intro u hu
      have huw : twistRootNumber w0 ε u = 1 := (Finset.mem_filter.mp hu).2
      refine ⟨Function.update u i0 (!u i0), ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [twistRootNumber_flip w0 ε i0 hε0 u, huw]
      · ext j
        by_cases hj : j = i0
        · subst hj; simp
        · simp [hj]
  have hdisj : Disjoint Sneg Spos := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    have h1 := (Finset.mem_filter.mp hv1).2
    have h2 := (Finset.mem_filter.mp hv2).2
    linarith
  have hunion : Sneg ∪ Spos = Finset.univ := by
    ext v
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Sneg, Spos]
    rcases twistRootNumber_pm_one w0 ε hw0 hε v with h | h
    · exact Or.inr h
    · exact Or.inl h
  have htot : Sneg.card + Spos.card = 2 ^ n := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
    simp [Fintype.card_pi, Fintype.card_bool]
  have hn : 1 ≤ n := Nat.succ_le_of_lt (Nat.pos_of_ne_zero (by
    intro h0; subst h0; exact Fin.elim0 i0))
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn]
    rw [pow_succ, mul_comm]
  omega

lemma card_odd_twists_all {n : ℕ} (w0 : ℝ) (ε : Fin n → ℝ)
    (hε1 : ∀ i : Fin n, ε i = 1) (hw0 : w0 = -1) :
    (Finset.univ.filter (fun v : Fin n → Bool => twistRootNumber w0 ε v = -1)).card =
      2 ^ n := by
  have hall : Finset.univ.filter (fun v : Fin n → Bool => twistRootNumber w0 ε v = -1) =
      Finset.univ := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    unfold twistRootNumber
    have hprod : (∏ i : Fin n, if v i then ε i else 1) = 1 := by
      refine Finset.prod_eq_one ?_
      intro i _
      cases v i <;> simp [hε1 i]
    rw [hprod, hw0, mul_one]
  rw [hall]
  simp [Fintype.card_pi, Fintype.card_bool]

lemma multiquadratic_vanishing_order {n : ℕ} (w0 : ℝ) (ε : Fin n → ℝ)
    (hw0 : w0 = 1 ∨ w0 = -1) (hε : ∀ i : Fin n, ε i = 1 ∨ ε i = -1)
    (γ L : (Fin n → Bool) → ℝ → ℝ)
    (hγ : ∀ v, Smooth (γ v)) (hL : ∀ v, Smooth (L v)) (hγ1 : ∀ v, γ v 1 ≠ 0)
    (hfe : ∀ v s, γ v (2 - s) * L v (2 - s) = twistRootNumber w0 ε v * (γ v s * L v s)) :
    HasVanishingOrderAtOne (fun s => ∏ v : Fin n → Bool, L v s)
      (Finset.univ.filter (fun v : Fin n → Bool => twistRootNumber w0 ε v = -1)).card := by
  classical
  let r : (Fin n → Bool) → ℕ := fun v => if twistRootNumber w0 ε v = -1 then 1 else 0
  have hord : ∀ v ∈ (Finset.univ : Finset (Fin n → Bool)), HasVanishingOrderAtOne (L v) (r v) := by
    intro v _
    dsimp only [r]
    split_ifs with hneg
    · have hp2 := part2 (γ v) (L v) (hγ v) (hL v) (hγ1 v)
      have hpm := twistRootNumber_pm_one w0 ε hw0 hε v
      exact ((hp2.2.2.2 (twistRootNumber w0 ε v) hpm (hfe v)).2 hneg).2.1
    · intro j hj
      exact absurd hj (Nat.not_lt_zero j)
  have hp3 := part3 (Fin n → Bool) Finset.univ L r (fun v _ => hL v) hord
  have hsum : (∑ v : Fin n → Bool, r v) =
      (Finset.univ.filter (fun v : Fin n → Bool => twistRootNumber w0 ε v = -1)).card := by
    simp [r, Finset.sum_boole]
  rw [← hsum]
  exact hp3.1

lemma part4 (n : ℕ) (w0 : ℝ) (ε : Fin n → ℝ)
    (hw0 : w0 = 1 ∨ w0 = -1) (hε : ∀ i : Fin n, ε i = 1 ∨ ε i = -1) :
    ((∃ i : Fin n, ε i = -1) →
      (Finset.univ.filter (fun v : Fin n → Bool => twistRootNumber w0 ε v = -1)).card =
        2 ^ (n - 1)) ∧
    ((∀ i : Fin n, ε i = 1) → w0 = -1 →
      (Finset.univ.filter (fun v : Fin n → Bool => twistRootNumber w0 ε v = -1)).card =
        2 ^ n) ∧
    (∀ (γ L : (Fin n → Bool) → ℝ → ℝ),
      (∀ v, Smooth (γ v)) → (∀ v, Smooth (L v)) → (∀ v, γ v 1 ≠ 0) →
      (∀ v s, γ v (2 - s) * L v (2 - s) = twistRootNumber w0 ε v * (γ v s * L v s)) →
      ((∃ i : Fin n, ε i = -1) →
        HasVanishingOrderAtOne (fun s => ∏ v : Fin n → Bool, L v s) (2 ^ (n - 1))) ∧
      ((∀ i : Fin n, ε i = 1) → w0 = -1 →
        HasVanishingOrderAtOne (fun s => ∏ v : Fin n → Bool, L v s) (2 ^ n))) := by
  refine ⟨card_odd_twists_flip w0 ε hw0 hε, card_odd_twists_all w0 ε, ?_⟩
  intro γ L hγ hL hγ1 hfe
  have hbase := multiquadratic_vanishing_order w0 ε hw0 hε γ L hγ hL hγ1 hfe
  refine ⟨?_, ?_⟩
  · intro hflip
    rwa [card_odd_twists_flip w0 ε hw0 hε hflip] at hbase
  · intro hε1 hwm1
    rwa [card_odd_twists_all w0 ε hε1 hwm1] at hbase

end Part4_Multiquadratic

end OMA.P_mo_314954

open OMA.S_mo_314954 OMA.P_mo_314954

theorem OMA.solution : type_of% @OMA.S_mo_314954.main :=
  ⟨part1, part2, part3, part4⟩
