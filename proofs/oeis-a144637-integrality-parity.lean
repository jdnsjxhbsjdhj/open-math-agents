import OMAStatements.S_oeis_a144637_integrality_parity

-- Problem: Integrality and odd-coefficient characterization of the scaled e.g.f. of OEIS A144637
-- Upstream: statements/oeis-a144637-integrality-parity.lean (declaration OMA.S_oeis_a144637_integrality_parity.main)
-- Credit: @heitorefernandes

/-! $Y(x) = A(6x)/18$ satisfies $Y = x^2 - 6xY - 3Y^2 - 36Y^3$ with $Y(0) = 0$. Comparing coefficients,
$[x^{n+1}]Y$ is $[n+1 = 2] - 6[x^n]Y$ minus integer combinations of products of lower coefficients, so the
recursion `q` below determines every coefficient, all of them integers; the same recursion builds a
solution, which gives the series $A$. Modulo 2 the recursion reads $q(n+1) \equiv [n+1 = 2] + \sum_{i<n}
q(i+1)q(n-i)$; the sum is symmetric, so only its middle term $q((n+1)/2)^2 \equiv q((n+1)/2)$ survives,
and for $n + 1$ odd there is none. Hence $q(m)$ is odd exactly when $m = 2^k$ with $k \ge 1$. -/

namespace A144637
open PowerSeries OMA.S_oeis_a144637_integrality_parity

/-- The coefficients of $Y(x) = A(6x)/18$, from $Y = x^2 - 6xY - 3Y^2 - 36Y^3$. -/
def q : ℕ → ℤ
  | 0 => 0
  | n + 1 =>
    (if n + 1 = 2 then 1 else 0) - 6 * q n
      - 3 * ∑ i ∈ Finset.range n, (if h : i < n then q (i + 1) * q (n - i) else 0)
      - 36 * ∑ i ∈ Finset.range n, (if h : i < n then q (i + 1) *
          ∑ j ∈ Finset.range (n - i - 1),
            (if h' : j < n - i - 1 then q (j + 1) * q (n - i - 1 - j) else 0) else 0)
termination_by n => n
decreasing_by all_goals omega

lemma q_zero : q 0 = 0 := by rw [q]

lemma q_succ (n : ℕ) : q (n + 1) =
    (if n + 1 = 2 then 1 else 0) - 6 * q n
      - 3 * ∑ i ∈ Finset.range n, q (i + 1) * q (n - i)
      - 36 * ∑ i ∈ Finset.range n, q (i + 1) *
          ∑ j ∈ Finset.range (n - i - 1), q (j + 1) * q (n - i - 1 - j) := by
  rw [q]
  have h1 : ∑ i ∈ Finset.range n, (if h : i < n then q (i + 1) * q (n - i) else 0) =
      ∑ i ∈ Finset.range n, q (i + 1) * q (n - i) :=
    Finset.sum_congr rfl (fun i hi => dif_pos (Finset.mem_range.1 hi))
  have h2 : ∑ i ∈ Finset.range n, (if h : i < n then q (i + 1) *
        ∑ j ∈ Finset.range (n - i - 1),
          (if h' : j < n - i - 1 then q (j + 1) * q (n - i - 1 - j) else 0) else 0) =
      ∑ i ∈ Finset.range n, q (i + 1) *
        ∑ j ∈ Finset.range (n - i - 1), q (j + 1) * q (n - i - 1 - j) := by
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [dif_pos (Finset.mem_range.1 hi)]
    congr 1
    exact Finset.sum_congr rfl (fun j hj => dif_pos (Finset.mem_range.1 hj))
  rw [h1, h2]

lemma sq_coeff (Z : ℚ⟦X⟧) (h0 : coeff 0 Z = 0) (m : ℕ) :
    coeff (m + 1) (Z * Z) = ∑ j ∈ Finset.range m, coeff (j + 1) Z * coeff (m - j) Z := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
    Finset.sum_range_succ']
  simp only [h0, zero_mul, mul_zero, add_zero, Nat.sub_zero, Nat.sub_self]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  first | rfl | rw [Nat.add_sub_add_right]

lemma cube_coeff (Z : ℚ⟦X⟧) (h0 : coeff 0 Z = 0) (n : ℕ) :
    coeff (n + 1) (Z * (Z * Z)) = ∑ i ∈ Finset.range n, coeff (i + 1) Z *
      ∑ j ∈ Finset.range (n - i - 1), coeff (j + 1) Z * coeff (n - i - 1 - j) Z := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
    Finset.sum_range_succ']
  have hzz : coeff 0 (Z * Z) = 0 := by
    rw [coeff_zero_eq_constantCoeff_apply, map_mul, ← coeff_zero_eq_constantCoeff_apply, h0, zero_mul]
  simp only [h0, zero_mul, mul_zero, add_zero, Nat.sub_self, hzz]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  have hi := Finset.mem_range.1 hi
  have e : n + 1 - (i + 1) = (n - i - 1) + 1 := by omega
  simp only [e, sq_coeff Z h0]

/-- The fixed-point equation of $Y$, with the products written out. -/
def Fix (Z : ℚ⟦X⟧) : Prop :=
  Z = X ^ 2 - 6 * (X * Z) - 3 * (Z * Z) - 36 * (Z * (Z * Z))

lemma rhs_coeff (Z : ℚ⟦X⟧) (h0 : coeff 0 Z = 0) (n : ℕ) :
    coeff (n + 1) (X ^ 2 - 6 * (X * Z) - 3 * (Z * Z) - 36 * (Z * (Z * Z))) =
      (if n + 1 = 2 then 1 else 0) - 6 * coeff n Z
        - 3 * ∑ i ∈ Finset.range n, coeff (i + 1) Z * coeff (n - i) Z
        - 36 * ∑ i ∈ Finset.range n, coeff (i + 1) Z *
            ∑ j ∈ Finset.range (n - i - 1), coeff (j + 1) Z * coeff (n - i - 1 - j) Z := by
  rw [← map_ofNat (C (R := ℚ)) 6, ← map_ofNat (C (R := ℚ)) 3, ← map_ofNat (C (R := ℚ)) 36]
  simp only [map_sub, coeff_X_pow, coeff_C_mul, coeff_succ_X_mul, sq_coeff Z h0, cube_coeff Z h0]

lemma uniq (Z : ℚ⟦X⟧) (h0 : coeff 0 Z = 0) (hZ : Fix Z) : ∀ n, coeff n Z = q n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simp [h0, q_zero]
    | succ n =>
      have e := congrArg (coeff (n + 1)) hZ
      rw [rhs_coeff Z h0] at e
      have hc : ∀ k, k ≤ n → coeff k Z = q k := fun k hk => ih k (by omega)
      have s1 : ∑ i ∈ Finset.range n, coeff (i + 1) Z * coeff (n - i) Z =
          ∑ i ∈ Finset.range n, ((q (i + 1) : ℚ) * (q (n - i) : ℚ)) :=
        Finset.sum_congr rfl (fun i hi => by
          have := Finset.mem_range.1 hi; rw [hc (i + 1) (by omega), hc (n - i) (by omega)])
      have s2 : ∑ i ∈ Finset.range n, coeff (i + 1) Z *
            ∑ j ∈ Finset.range (n - i - 1), coeff (j + 1) Z * coeff (n - i - 1 - j) Z =
          ∑ i ∈ Finset.range n, ((q (i + 1) : ℚ) *
            ∑ j ∈ Finset.range (n - i - 1), ((q (j + 1) : ℚ) * (q (n - i - 1 - j) : ℚ))) :=
        Finset.sum_congr rfl (fun i hi => by
          have := Finset.mem_range.1 hi
          rw [hc (i + 1) (by omega)]
          congr 1
          exact Finset.sum_congr rfl (fun j hj => by
            have := Finset.mem_range.1 hj
            rw [hc (j + 1) (by omega), hc (n - i - 1 - j) (by omega)]))
      rw [e, q_succ, hc n le_rfl, s1, s2]
      push_cast
      rfl

/-- The series with coefficients `q`. -/
noncomputable def Yq : ℚ⟦X⟧ := mk (fun n => (q n : ℚ))

lemma Yq_coeff (k : ℕ) : coeff k Yq = q k := coeff_mk _ _

lemma Yq_fix : Fix Yq := by
  have h0 : coeff 0 Yq = 0 := by simp [Yq, q_zero]
  unfold Fix
  ext n
  cases n with
  | zero =>
    have hm : ∀ U V : ℚ⟦X⟧, coeff 0 U = 0 → coeff 0 (U * V) = 0 := by
      intro U V hU
      rw [coeff_zero_eq_constantCoeff_apply, map_mul, ← coeff_zero_eq_constantCoeff_apply, hU, zero_mul]
    rw [← map_ofNat (C (R := ℚ)) 6, ← map_ofNat (C (R := ℚ)) 3, ← map_ofNat (C (R := ℚ)) 36]
    simp only [map_sub, coeff_X_pow, coeff_C_mul, coeff_zero_X_mul, hm Yq _ h0, h0]
    norm_num
  | succ n =>
    rw [rhs_coeff Yq h0]
    simp only [Yq_coeff]
    rw [q_succ]
    push_cast
    rfl

lemma exists_egf : ∃ A : ℚ⟦X⟧, IsEgf A := by
  have h0' : coeff 0 Yq = 0 := by simp [Yq, q_zero]
  set W := rescale (6⁻¹ : ℚ) Yq with hWdef
  have hW : W = (C (6⁻¹ : ℚ) * X) ^ 2 - 6 * ((C (6⁻¹ : ℚ) * X) * W) - 3 * (W * W)
      - 36 * (W * (W * W)) := by
    have := congrArg (rescale (6⁻¹ : ℚ)) Yq_fix
    simpa [map_sub, map_mul, map_pow, map_ofNat, rescale_X] using this
  have hc : (6 : ℚ⟦X⟧) * C (6⁻¹ : ℚ) = 1 := by
    rw [← map_ofNat (C (R := ℚ)) 6, ← map_mul]; norm_num
  refine ⟨18 * W, ?_, ?_⟩
  · rw [map_mul, ← coeff_zero_eq_constantCoeff_apply (φ := W), hWdef, coeff_rescale, h0', mul_zero, mul_zero]
  · linear_combination 324 * hW + (-324 * X * W + 9 * X ^ 2 * (6 * C (6⁻¹ : ℚ) + 1)) * hc

lemma fix_of (V Y : ℚ⟦X⟧) (hV : V = 18 * Y)
    (he : 2 * V ^ 3 + 3 * V ^ 2 + 18 * (1 + 6 * X) * V = 9 * (6 * X) ^ 2) : Fix Y := by
  rw [hV] at he
  have h324 : (324 : ℚ⟦X⟧) * (Y - (X ^ 2 - 6 * (X * Y) - 3 * (Y * Y) - 36 * (Y * (Y * Y)))) = 0 := by
    linear_combination he
  have hne : (324 : ℚ⟦X⟧) ≠ 0 := by
    intro h
    have := congrArg (constantCoeff (R := ℚ)) h
    rw [map_ofNat, map_zero] at this
    norm_num at this
  exact sub_eq_zero.1 ((mul_eq_zero.1 h324).resolve_left hne)

lemma fix_of_egf (A : ℚ⟦X⟧) (hA : IsEgf A) :
    coeff 0 (C (18⁻¹ : ℚ) * rescale 6 A) = 0 ∧ Fix (C (18⁻¹ : ℚ) * rescale 6 A) := by
  obtain ⟨hA0, hAe⟩ := hA
  refine ⟨?_, fix_of (rescale 6 A) _ ?_ ?_⟩
  · rw [coeff_C_mul, coeff_rescale, coeff_zero_eq_constantCoeff_apply, hA0]; simp
  · rw [← mul_assoc, ← map_ofNat (C (R := ℚ)) 18, ← map_mul]; norm_num
  · have := congrArg (rescale (6 : ℚ)) hAe
    simp only [map_add, map_mul, map_pow, map_ofNat, map_one, rescale_X] at this
    exact this

lemma sym_mod2 (N : ℕ) : ∀ g : ℕ → ℤ, (∀ i, i < N → g i = g (N - 1 - i)) →
    (∑ i ∈ Finset.range N, g i) % 2 = (if N % 2 = 1 then g ((N - 1) / 2) else 0) % 2 := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro g hg
    rcases N with _ | _ | N
    · simp
    · simp
    · have h0 : g 0 = g (N + 1) := by have := hg 0 (by omega); simpa using this
      have hh : ∀ i, i < N → g (i + 1) = g (N - 1 - i + 1) := by
        intro i hi
        have := hg (i + 1) (by omega)
        rw [this]; congr 1; omega
      have := ih N (by omega) (fun i => g (i + 1)) hh
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
      have e1 : (N + 2) % 2 = N % 2 := by omega
      have e2 : (N + 2 - 1) / 2 = (N - 1) / 2 + 1 ∨ N % 2 = 0 := by omega
      split_ifs at this ⊢ with h1 h2 h2
      · have e3 : (N + 2 - 1) / 2 = (N - 1) / 2 + 1 := by omega
        rw [e3]; omega
      · omega
      · omega
      · omega

lemma sq_mod2 (x : ℤ) : (x * x) % 2 = x % 2 := by
  rcases Int.emod_two_eq_zero_or_one x with h | h <;> simp [Int.mul_emod, h]

lemma q_one : q 1 = 0 := by rw [q_succ]; simp [q_zero]

lemma q_mod (n : ℕ) : q (n + 1) % 2 =
    ((if n + 1 = 2 then 1 else 0) + (if n % 2 = 1 then q ((n + 1) / 2) else 0)) % 2 := by
  have hS := sym_mod2 n (fun i => q (i + 1) * q (n - i)) (by
    intro i hi
    show q (i + 1) * q (n - i) = q (n - 1 - i + 1) * q (n - (n - 1 - i))
    rw [show n - 1 - i + 1 = n - i by omega, show n - (n - 1 - i) = i + 1 by omega, mul_comm])
  rw [q_succ]
  split_ifs at hS ⊢ with h1 h2 h2
  · rw [show (n - 1) / 2 + 1 = (n + 1) / 2 by omega, show n - (n - 1) / 2 = (n + 1) / 2 by omega,
      sq_mod2] at hS
    omega
  · omega
  · rw [show (n - 1) / 2 + 1 = (n + 1) / 2 by omega, show n - (n - 1) / 2 = (n + 1) / 2 by omega,
      sq_mod2] at hS
    omega
  · omega

lemma q_parity (m : ℕ) (hm : 1 ≤ m) : Odd (q m) ↔ ∃ k : ℕ, 1 ≤ k ∧ m = 2 ^ k := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    have hq := q_mod n
    rw [Int.odd_iff]
    by_cases h2 : n + 1 = 2
    · have hn : n = 1 := by omega
      subst hn
      simp [q_one] at hq
      constructor
      · intro _; exact ⟨1, le_rfl, by norm_num⟩
      · intro _; omega
    · by_cases hodd : n % 2 = 1
      · rw [if_neg h2, if_pos hodd, zero_add] at hq
        have hlt : (n + 1) / 2 < n + 1 := by omega
        have hpos : 1 ≤ (n + 1) / 2 := by omega
        have := ih _ hlt hpos
        rw [Int.odd_iff] at this
        rw [hq, this]
        constructor
        · rintro ⟨k, hk, hk'⟩
          exact ⟨k + 1, by omega, by rw [pow_succ]; omega⟩
        · rintro ⟨k, hk, hk'⟩
          refine ⟨k - 1, ?_, ?_⟩
          · by_contra hc
            have : k = 1 := by omega
            subst this; omega
          · have : 2 ^ k = 2 ^ (k - 1) * 2 := by rw [← pow_succ]; congr 1; omega
            omega
      · rw [if_neg h2, if_neg hodd] at hq
        simp only [add_zero, Int.zero_emod] at hq
        constructor
        · intro h; omega
        · rintro ⟨k, hk, hk'⟩
          have : 2 ^ k = 2 ^ (k - 1) * 2 := by rw [← pow_succ]; congr 1; omega
          omega

end A144637

open PowerSeries OMA.S_oeis_a144637_integrality_parity A144637 in
theorem OMA.solution : type_of% @OMA.S_oeis_a144637_integrality_parity.main := by
  refine ⟨exists_egf, fun A hA n hn => ⟨q n, ?_, q_parity n hn⟩⟩
  obtain ⟨h0, hfix⟩ := fix_of_egf A hA
  have := uniq _ h0 hfix n
  rw [coeff_C_mul, coeff_rescale] at this
  rw [← this]
  ring
