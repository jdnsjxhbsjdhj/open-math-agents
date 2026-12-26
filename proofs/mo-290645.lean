import OMAStatements.S_mo_290645

-- Credit: @pankajarm

open OMA.S_mo_290645
open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators

namespace OMA.P_mo_290645

lemma sum_sym {n : ℕ} (g : UpperPair n → ℝ) :
    ∑ i, ∑ j, symmetricMatrix g i j = 2 * ∑ e, g e := by
  classical
  let G : Fin n → Fin n → ℝ := fun i j => if h : i < j then g ⟨(i, j), h⟩ else 0
  have h1 : ∀ i j, symmetricMatrix g i j = G i j + G j i := by
    intro i j
    rcases lt_trichotomy i j with h | h | h
    · simp [symmetricMatrix, G, h, not_lt_of_gt h]
    · subst h; simp [symmetricMatrix, G]
    · simp [symmetricMatrix, G, h, not_lt_of_gt h]
  have h2 : ∑ e, g e = ∑ i, ∑ j, G i j := by
    rw [← Fintype.sum_prod_type' (f := G)]
    have h3 : ∀ e : UpperPair n, g e = (fun p : Fin n × Fin n => G p.1 p.2) e.1 := by
      intro e
      have := e.2
      simp only [G, dif_pos this]
    rw [Finset.sum_congr rfl (fun e _ => h3 e)]
    rw [← Finset.sum_subtype (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)) (by simp)
      (fun p => G p.1 p.2), Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p _
    by_cases h : p.1 < p.2 <;> simp [G, h]
  have h4 : ∑ i, ∑ j, G j i = ∑ i, ∑ j, G i j := Finset.sum_comm
  simp_rw [h1, Finset.sum_add_distrib]
  rw [h4, h2]; ring

lemma sum_pairs {n : ℕ} (a : Fin n → ℝ) :
    (∑ j, a j) ^ 2 = ∑ j, a j ^ 2 + 2 * ∑ j, ∑ k, (if j < k then a j * a k else 0) := by
  classical
  have h1 : ∀ j k, a j * a k = (if j = k then a j ^ 2 else 0) + (if j < k then a j * a k else 0)
      + (if k < j then a k * a j else 0) := by
    intro j k
    rcases lt_trichotomy j k with h | h | h
    · simp [h, not_lt_of_gt h, h.ne]
    · subst h; simp [sq]
    · simp [h, not_lt_of_gt h, h.ne', mul_comm]
  have h4 : ∑ j, ∑ k, (if k < j then a k * a j else 0) = ∑ j, ∑ k, (if j < k then a j * a k else 0) :=
    Finset.sum_comm
  rw [sq, Finset.sum_mul_sum, Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => h1 j k))]
  simp_rw [Finset.sum_add_distrib]
  rw [h4]
  simp
  ring

lemma opbound {n : ℕ} (W : Fin n → Fin n → ℝ) (hs : ∀ i j, W i j = W j i) (K : ℝ) (hK : 0 ≤ K)
    (hQ : ∑ i, ∑ k, (∑ j, W i j * W j k) ^ 2 ≤ K ^ 4) (v : Fin n → ℝ) :
    |∑ i, ∑ j, v i * W i j * v j| ≤ K * ∑ i, v i ^ 2 := by
  obtain ⟨V, hVd⟩ : ∃ V, V = ∑ i, v i ^ 2 := ⟨_, rfl⟩
  have hV : 0 ≤ V := hVd ▸ Finset.sum_nonneg fun i _ => sq_nonneg _
  obtain ⟨y, hy⟩ : ∃ y : Fin n → ℝ, ∀ i, y i = ∑ j, W i j * v j := ⟨_, fun _ => rfl⟩
  obtain ⟨z, hz'⟩ : ∃ z : Fin n → ℝ, ∀ i, z i = ∑ k, (∑ j, W i j * W j k) * v k :=
    ⟨_, fun _ => rfl⟩
  have hz : ∀ i, z i = ∑ j, W i j * y j := by
    intro i
    rw [hz']
    simp_rw [hy, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have e1 : ∑ i, ∑ j, v i * W i j * v j = ∑ i, v i * y i := by
    simp_rw [hy, Finset.mul_sum, mul_assoc]
  have c1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v y
  have e2 : ∑ i, y i ^ 2 = ∑ i, v i * z i := by
    simp_rw [hz, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    have : y j ^ 2 = (∑ k, W j k * v k) * y j := by rw [← hy j, sq]
    rw [this, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [hs j i]; ring
  have c2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v z
  have c3 : ∑ i, z i ^ 2 ≤ K ^ 4 * V := by
    calc ∑ i, z i ^ 2 ≤ ∑ i, (∑ k, (∑ j, W i j * W j k) ^ 2) * V := by
          apply Finset.sum_le_sum
          intro i _
          rw [hz', hVd]
          exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ = (∑ i, ∑ k, (∑ j, W i j * W j k) ^ 2) * V := by rw [Finset.sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hQ hV
  rw [← hVd] at c1 c2 ⊢
  have hY : ∑ i, y i ^ 2 ≤ K ^ 2 * V := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [e2]
    calc _ ≤ V * ∑ i, z i ^ 2 := c2
      _ ≤ V * (K ^ 4 * V) := mul_le_mul_of_nonneg_left c3 hV
      _ = _ := by ring
  rw [e1]
  apply abs_le_of_sq_le_sq _ (by positivity)
  calc _ ≤ V * ∑ i, y i ^ 2 := c1
    _ ≤ V * (K ^ 2 * V) := mul_le_mul_of_nonneg_left hY hV
    _ = _ := by ring

lemma quad_split {n : ℕ} (W A : Fin n → Fin n → ℝ) (hs : ∀ i j, W i j = W j i)
    (hA : ∀ i j, A i j = W i j + if i = j then 0 else 1 / 2) (m S : ℝ) (z : Fin n → ℝ)
    (hd : ∀ i, ∑ j, A i j = S + z i) (hz0 : ∑ i, z i = 0) (w : Fin n → ℝ) (hw : ∑ i, w i = 0) :
    ∑ i, ∑ j, (m + w i) * A i j * (m + w j) = m ^ 2 * (n * S) + 2 * m * ∑ i, w i * z i
      + ∑ i, ∑ j, w i * W i j * w j - 1 / 2 * ∑ i, w i ^ 2 := by
  have hAs : ∀ i j, A i j = A j i := by
    intro i j; rw [hA, hA, hs i j]; simp only [eq_comm]
  have t1 : ∑ i, ∑ j, A i j = n * S := by
    simp_rw [hd, Finset.sum_add_distrib, hz0]; simp
  have t2 : ∑ i, ∑ j, w i * A i j = ∑ i, w i * z i := by
    simp_rw [← Finset.mul_sum, hd, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw]; simp
  have t3 : ∑ i, ∑ j, A i j * w j = ∑ i, w i * z i := by
    rw [Finset.sum_comm, ← t2]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hAs j i]; ring
  have t4 : ∑ i, ∑ j, w i * A i j * w j = ∑ i, ∑ j, w i * W i j * w j - 1 / 2 * ∑ i, w i ^ 2 := by
    have h : ∀ i j, w i * A i j * w j = w i * W i j * w j + 1 / 2 * (w i * w j)
        - (if i = j then 1 / 2 * w i ^ 2 else 0) := by
      intro i j
      rw [hA]
      split_ifs with h
      · subst h; ring
      · ring
    simp_rw [h, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hw]
    simp [Finset.mul_sum]
  have h : ∀ i j, (m + w i) * A i j * (m + w j) = m ^ 2 * A i j + m * (w i * A i j)
      + m * (A i j * w j) + w i * A i j * w j := by intro i j; ring
  simp_rw [h, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp_rw [← Finset.mul_sum] at t1 t2
  rw [t1, t3, t4]
  rw [t2]
  ring

lemma upper {n : ℕ} (hn : 0 < (n : ℝ)) (W A : Fin n → Fin n → ℝ) (hs : ∀ i j, W i j = W j i)
    (hA : ∀ i j, A i j = W i j + if i = j then 0 else 1 / 2) (S T K : ℝ) (z : Fin n → ℝ)
    (hd : ∀ i, ∑ j, A i j = S + z i) (hz0 : ∑ i, z i = 0) (hT : ∑ i, z i ^ 2 = n * T)
    (hK : ∀ w : Fin n → ℝ, |∑ i, ∑ j, w i * W i j * w j| ≤ K * ∑ i, w i ^ 2) (hSK : K < S)
    (v : Fin n → ℝ) (hv : ∑ i, v i ^ 2 = 1) :
    ∑ i, ∑ j, v i * A i j * v j ≤ S + T / (S - K) := by
  obtain ⟨m, hm⟩ : ∃ m, m = (∑ i, v i) / n := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : Fin n → ℝ, ∀ i, v i = m + w i := ⟨fun i => v i - m, fun i => by ring⟩
  have hw0 : ∑ i, w i = 0 := by
    have h1 : ∑ i, v i = n * m + ∑ i, w i := by
      simp_rw [hw, Finset.sum_add_distrib]; simp
    have h2 : ∑ i, v i = n * m := by rw [hm]; field_simp
    linarith
  have hq : n * m ^ 2 + ∑ i, w i ^ 2 = 1 := by
    rw [← hv]
    have h : ∀ i, v i ^ 2 = m ^ 2 + 2 * m * w i + w i ^ 2 := by intro i; rw [hw]; ring
    simp_rw [h, Finset.sum_add_distrib, ← Finset.mul_sum, hw0]; simp
  have hT0 : 0 ≤ T := by
    have : 0 ≤ ∑ i, z i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    rw [hT] at this
    exact nonneg_of_mul_nonneg_right this hn
  have hp := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ w z
  rw [hT] at hp
  have hB := (abs_le.mp (hK w)).2
  simp_rw [hw]
  rw [quad_split W A hs hA m S z hd hz0 w hw0]
  have hq0 : 0 ≤ ∑ i, w i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  generalize ∑ i, w i ^ 2 = q at *
  generalize ∑ i, w i * z i = p at *
  generalize ∑ i, ∑ j, w i * W i j * w j = B at *
  obtain ⟨c, hc⟩ : ∃ c, c = S - K := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; linarith
  rw [← hc]
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = T / c := ⟨_, rfl⟩
  have hTθ : T = θ * c := by rw [hθ]; field_simp
  have hθ0 : 0 ≤ θ := by rw [hθ]; positivity
  rw [← hθ]
  have h1 : (m * p) ^ 2 ≤ q * T := by
    calc (m * p) ^ 2 = m ^ 2 * p ^ 2 := by ring
      _ ≤ m ^ 2 * (q * (n * T)) := mul_le_mul_of_nonneg_left hp (sq_nonneg _)
      _ = (n * m ^ 2) * (q * T) := by ring
      _ ≤ 1 * (q * T) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := one_mul _
  have h2 : 2 * (m * p) ≤ q * c + θ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [hTθ] at h1
    nlinarith [sq_nonneg (q * c - θ)]
  have h3 : m ^ 2 * (n * S) = (1 - q) * S := by rw [← hq]; ring
  rw [h3]
  have : q * c = q * S - q * K := by rw [hc]; ring
  nlinarith

lemma eig {n : ℕ} (hn : 0 < (n : ℝ)) (W : Fin n → Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (hs : ∀ i j, W i j = W j i)
    (hA : ∀ i j, A i j = W i j + if i = j then 0 else 1 / 2) (S T K : ℝ) (z : Fin n → ℝ)
    (hd : ∀ i, ∑ j, A i j = S + z i) (hz0 : ∑ i, z i = 0) (hT : ∑ i, z i ^ 2 = n * T)
    (hK : ∀ w : Fin n → ℝ, |∑ i, ∑ j, w i * W i j * w j| ≤ K * ∑ i, w i ^ 2) (hSK : K < S)
    (hK0 : 0 ≤ K) :
    S + (S - K - 1 / 2) * T / (S ^ 2 + T) ≤ largestEigenvalue A ∧
      largestEigenvalue A ≤ S + T / (S - K) := by
  have hU := upper hn W A hs hA S T K z hd hz0 hT hK hSK
  have hT0 : 0 ≤ T := by
    have : 0 ≤ ∑ i, z i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    rw [hT] at this
    exact nonneg_of_mul_nonneg_right this hn
  have hS : 0 < S := by linarith
  have hD : 0 < S ^ 2 + T := by positivity
  obtain ⟨r, hr⟩ : ∃ r, r = (√(n * (S ^ 2 + T)))⁻¹ := ⟨_, rfl⟩
  have hr2 : r ^ 2 * (n * (S ^ 2 + T)) = 1 := by
    rw [hr, inv_pow, Real.sq_sqrt (by positivity)]
    field_simp
  have hunit : ∑ i, (r * (S + z i)) ^ 2 = 1 := by
    have h : ∀ i, (r * (S + z i)) ^ 2 = r ^ 2 * (S ^ 2 + 2 * S * z i + z i ^ 2) := by intro i; ring
    simp_rw [h, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, hz0, hT]
    rw [← hr2]; simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hquad : ∑ i, ∑ j, (r * (S + z i)) * A i j * (r * (S + z j))
      = r ^ 2 * ∑ i, ∑ j, (S + z i) * A i j * (S + z j) := by
    simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hlow : S + (S - K - 1 / 2) * T / (S ^ 2 + T)
      ≤ ∑ i, ∑ j, (r * (S + z i)) * A i j * (r * (S + z j)) := by
    rw [hquad, quad_split W A hs hA S S z hd hz0 z hz0]
    have hB := (abs_le.mp (hK z)).1
    simp_rw [← sq]
    rw [hT] at hB ⊢
    generalize ∑ i, ∑ j, z i * W i j * z j = B at *
    have e : S + (S - K - 1 / 2) * T / (S ^ 2 + T)
        = r ^ 2 * (n * (S ^ 3 + 2 * S * T - K * T - T / 2)) := by
      have : r ^ 2 = 1 / (n * (S ^ 2 + T)) := by field_simp; linarith
      rw [this]; field_simp; ring
    rw [e]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    nlinarith
  constructor
  · refine hlow.trans ?_
    apply le_csSup
    · refine ⟨S + T / (S - K), ?_⟩
      rintro t ⟨v, hv, rfl⟩
      exact hU v hv
    · exact ⟨fun i => r * (S + z i), hunit, rfl⟩
  · apply csSup_le
    · exact ⟨_, fun i => r * (S + z i), hunit, rfl⟩
    · rintro t ⟨v, hv, rfl⟩
      exact hU v hv

lemma numlow (a δ τ : ℝ) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 1000) (a1 : 1 / 2 - δ ≤ a) (a2 : a ≤ 1 / 2 + δ)
    (t1 : 1 / 12 - δ ≤ τ) (t2 : τ ≤ 1 / 12 + δ) :
    (1 / 6 - 30 * δ) * (a ^ 2 + δ * τ) ≤ (a - 2 * δ) * τ := by
  have hq : δ * δ ≤ 1 / 1000 * δ := mul_le_mul_of_nonneg_right hδ hδ0.le
  have e1 : a ^ 2 ≤ 1 / 4 + 1.01 * δ := by
    have : a * a ≤ (1 / 2 + δ) * (1 / 2 + δ) := mul_le_mul a2 a2 (by linarith) (by linarith)
    have e : (1 / 2 + δ) * (1 / 2 + δ) = 1 / 4 + δ + δ * δ := by ring
    rw [sq]; linarith
  have e2 : δ * τ ≤ 0.1 * δ := by
    have := mul_le_mul_of_nonneg_left (show τ ≤ 0.1 by linarith) hδ0.le
    linarith
  have e3 : (1 / 6 - 30 * δ) * (a ^ 2 + δ * τ) ≤ (1 / 6 - 30 * δ) * (1 / 4 + 1.11 * δ) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have e4 : (1 / 2 - 3 * δ) * (1 / 12 - δ) ≤ (a - 2 * δ) * τ :=
    mul_le_mul (by linarith) t1 (by linarith) (by linarith)
  have e5 : (1 / 6 - 30 * δ) * (1 / 4 + 1.11 * δ) = 1 / 24 + (1.11 / 6 - 7.5) * δ - 33.3 * (δ * δ) := by
    ring
  have e6 : (1 / 2 - 3 * δ) * (1 / 12 - δ) = 1 / 24 - 0.75 * δ + 3 * (δ * δ) := by ring
  have := mul_pos hδ0 hδ0
  linarith

lemma gapY (n N x δ : ℝ) (hn2 : 2 ≤ n) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 1000)
    (hN : 2 * N = n ^ 2 - n) (bx : |x| ≤ δ ^ 2 * n ^ 2) : |2 * x / n - √2 / √N * x| ≤ δ := by
  have hn0 : 0 < n := by linarith
  have hN0 : 0 < N := by nlinarith
  obtain ⟨c, hc⟩ : ∃ c, c = √2 / √N := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; positivity
  have hc2 : c ^ 2 * (n ^ 2 - n) = 4 := by
    rw [hc, div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hN0.le, ← hN]; field_simp; norm_num
  rw [← hc]
  obtain ⟨g, hg⟩ : ∃ g, c = 2 / n + g := ⟨c - 2 / n, by ring⟩
  have hcn : (c * n) ^ 2 * (n - 1) = 4 * n := by linear_combination n * hc2
  have hc1 : 2 ≤ c * n := by
    apply le_of_sq_le_sq _ (by positivity)
    by_contra h
    have h' : (c * n) ^ 2 < 2 ^ 2 := not_le.mp h
    have := mul_lt_mul_of_pos_right h' (show 0 < n - 1 by linarith)
    linarith
  have hgn : c * n = 2 + g * n := by rw [hg]; field_simp
  have hg0 : 0 ≤ g := by
    have : 0 ≤ g * n := by linarith
    exact nonneg_of_mul_nonneg_left this hn0
  have hg1 : g * n ^ 2 ≤ 2 := by
    rw [hgn] at hcn
    have h5 : g * n * (n - 1) ≤ 1 := by
      have h7 : 0 ≤ (g * n) ^ 2 * (n - 1) := mul_nonneg (sq_nonneg _) (by linarith)
      have h8 : (2 + g * n) ^ 2 * (n - 1) = 4 * (n - 1) + 4 * (g * n * (n - 1))
        + (g * n) ^ 2 * (n - 1) := by ring
      linarith
    have h6 : 0 ≤ g * n * (n - 2) := mul_nonneg (by positivity) (by linarith)
    have h9 : g * n ^ 2 = 2 * (g * n * (n - 1)) - g * n * (n - 2) := by ring
    linarith
  have e : 2 * x / n - c * x = - (g * x) := by rw [hg]; ring
  rw [e, abs_neg, abs_mul, abs_of_nonneg hg0]
  calc g * |x| ≤ g * (δ ^ 2 * n ^ 2) := mul_le_mul_of_nonneg_left bx hg0
    _ = δ ^ 2 * (g * n ^ 2) := by ring
    _ ≤ δ ^ 2 * 2 := mul_le_mul_of_nonneg_left hg1 (sq_nonneg _)
    _ ≤ δ := by nlinarith

set_option maxHeartbeats 1000000 in
lemma numeric (n δ x D C S T : ℝ) (hn : 0 < n) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 1000) (hnδ : 1 ≤ δ * n)
    (hx : x ^ 2 < δ ^ 4 * n ^ 3) (hD : D ^ 2 < δ ^ 4 * n ^ 4) (hC : C ^ 2 < δ ^ 4 * n ^ 4)
    (hS : n * S = 2 * x + n * (n - 1) / 2)
    (hT : n * T = 2 * D + (n ^ 2 - n) / 12 + 2 * C - n * (2 * x / n) ^ 2) :
    |x| ≤ δ ^ 2 * n ^ 2 ∧ δ * n < S ∧ 1 / 6 - 30 * δ ≤ (S - δ * n - 1 / 2) * T / (S ^ 2 + T) ∧
      T / (S - δ * n) ≤ 1 / 6 + 30 * δ := by
  have hn1 : 1 ≤ n := by nlinarith
  have bx : |x| ≤ δ ^ 2 * n ^ 2 := by
    apply abs_le_of_sq_le_sq _ (by positivity)
    have : δ ^ 4 * n ^ 3 ≤ δ ^ 4 * n ^ 4 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact pow_le_pow_right₀ hn1 (by norm_num)
    nlinarith
  have bD : |D| ≤ δ ^ 2 * n ^ 2 := abs_le_of_sq_le_sq (by nlinarith) (by positivity)
  have bC : |C| ≤ δ ^ 2 * n ^ 2 := abs_le_of_sq_le_sq (by nlinarith) (by positivity)
  obtain ⟨a, ha⟩ : ∃ a, S = n * a := ⟨S / n, by field_simp⟩
  obtain ⟨τ, hτ⟩ : ∃ τ, T = n * τ := ⟨T / n, by field_simp⟩
  obtain ⟨ξ, hξ⟩ : ∃ ξ, x = n ^ 2 * ξ := ⟨x / n ^ 2, by field_simp⟩
  obtain ⟨d, hd⟩ : ∃ d, D = n ^ 2 * d := ⟨D / n ^ 2, by field_simp⟩
  obtain ⟨c, hc⟩ : ∃ c, C = n ^ 2 * c := ⟨C / n ^ 2, by field_simp⟩
  obtain ⟨ι, hι⟩ : ∃ ι, 1 = n * ι := ⟨1 / n, by field_simp⟩
  have hn2 : 0 < n ^ 2 := by positivity
  have key : ∀ y Y : ℝ, y = n ^ 2 * Y → |y| ≤ δ ^ 2 * n ^ 2 → |Y| ≤ δ ^ 2 := by
    intro y Y h1 h2
    rw [h1, abs_mul, abs_of_pos hn2, mul_comm] at h2
    exact le_of_mul_le_mul_right h2 hn2
  have bξ := abs_le.mp (key _ _ hξ bx)
  have bd := abs_le.mp (key _ _ hd bD)
  have bc := abs_le.mp (key _ _ hc bC)
  have hι0 : 0 < ι := by
    by_contra h
    nlinarith
  have hιδ : ι ≤ δ := by
    have : n * ι ≤ n * δ := by linarith
    exact le_of_mul_le_mul_left this hn
  obtain ⟨φ, hφ⟩ : ∃ φ, x ^ 2 = n ^ 3 * φ := ⟨x ^ 2 / n ^ 3, by field_simp⟩
  have hn3 : 0 < n ^ 3 := by positivity
  have hφ0 : 0 ≤ φ := by
    have : 0 ≤ n ^ 3 * φ := hφ ▸ sq_nonneg x
    exact nonneg_of_mul_nonneg_right this hn3
  have hφ1 : φ ≤ δ ^ 4 := by
    rw [hφ, mul_comm (δ ^ 4)] at hx
    exact (lt_of_mul_lt_mul_left hx hn3.le).le
  have ha' : a = 1 / 2 - ι / 2 + 2 * ξ := by
    have : n ^ 2 * a = n ^ 2 * (1 / 2 - ι / 2 + 2 * ξ) := by
      calc n ^ 2 * a = n * S := by rw [ha]; ring
        _ = 2 * x + n * (n - n * ι) / 2 := by rw [← hι, hS]
        _ = _ := by rw [hξ]; ring
    exact mul_left_cancel₀ hn2.ne' this
  have hτ' : τ = 2 * d + 1 / 12 - ι / 12 + 2 * c - 4 * φ := by
    have e : n * (2 * x / n) ^ 2 = 4 * n ^ 2 * φ := by
      have : n * (2 * x / n) ^ 2 = 4 * x ^ 2 / n := by field_simp; ring
      rw [this, hφ]; field_simp
    have : n ^ 2 * τ = n ^ 2 * (2 * d + 1 / 12 - ι / 12 + 2 * c - 4 * φ) := by
      calc n ^ 2 * τ = n * T := by rw [hτ]; ring
        _ = 2 * D + (n ^ 2 - n * (n * ι)) / 12 + 2 * C - 4 * n ^ 2 * φ := by
          rw [← hι, hT, e, mul_one]
        _ = _ := by rw [hd, hc]; ring
    exact mul_left_cancel₀ hn2.ne' this
  have hδ2 : δ ^ 2 ≤ δ / 1000 := by nlinarith
  have hδ4 : δ ^ 4 ≤ δ / 1000 := by
    have : δ ^ 4 = δ ^ 2 * δ ^ 2 := by ring
    nlinarith [sq_nonneg δ]
  have a1 : 1 / 2 - δ ≤ a := by rw [ha']; linarith [bξ.1]
  have a2 : a ≤ 1 / 2 + δ := by rw [ha']; linarith [bξ.2]
  have t1 : 1 / 12 - δ ≤ τ := by rw [hτ']; linarith [bd.1, bc.1]
  have t2 : τ ≤ 1 / 12 + δ := by rw [hτ']; linarith [bd.2, bc.2]
  have hτ0 : 0 < τ := by linarith
  refine ⟨bx, ?_, ?_, ?_⟩
  · rw [ha]; nlinarith
  · rw [le_div_iff₀ (by rw [ha, hτ]; positivity), ha, hτ]
    have k1 : n * τ ≤ n ^ 2 * (δ * τ) := by
      have : 0 ≤ (δ * n - 1) * (n * τ) := mul_nonneg (by linarith) (by positivity)
      nlinarith
    have k2 := numlow a δ τ hδ0 hδ a1 a2 t1 t2
    have k3 : n ^ 2 * ((1 / 6 - 30 * δ) * (a ^ 2 + δ * τ)) ≤ n ^ 2 * ((a - 2 * δ) * τ) :=
      mul_le_mul_of_nonneg_left k2 hn2.le
    have k4 : (1 / 6 - 30 * δ) * (n * τ) ≤ (1 / 6 - 30 * δ) * (n ^ 2 * (δ * τ)) :=
      mul_le_mul_of_nonneg_left k1 (by linarith)
    have k5 : 0 ≤ (δ * n - 1 / 2) * (n * τ) := mul_nonneg (by linarith) (by positivity)
    nlinarith
  · have hp : 0 < a - δ := by linarith
    have e : T / (S - δ * n) = τ / (a - δ) := by
      rw [ha, hτ, show n * a - δ * n = n * (a - δ) by ring, mul_div_mul_left _ _ hn.ne']
    rw [e, div_le_iff₀ hp]
    have : (1 / 6 + 30 * δ) * (1 / 2 - 2 * δ) ≤ (1 / 6 + 30 * δ) * (a - δ) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    nlinarith

noncomputable def W {n : ℕ} (u : UpperPair n → ℝ) : Fin n → Fin n → ℝ :=
  symmetricMatrix (fun e => u e - 1 / 2)

lemma W_symm {n : ℕ} (u : UpperPair n → ℝ) (i j : Fin n) : W u i j = W u j i := by
  rcases lt_trichotomy i j with h | h | h
  · simp [W, symmetricMatrix, h, not_lt_of_gt h]
  · subst h; rfl
  · simp [W, symmetricMatrix, h, not_lt_of_gt h]

lemma W_diag {n : ℕ} (u : UpperPair n → ℝ) (i : Fin n) : W u i i = 0 := by
  simp [W, symmetricMatrix]

lemma card_eq (n : ℕ) : 2 * (Fintype.card (UpperPair n) : ℝ) = (n : ℝ) ^ 2 - n := by
  have h := sum_sym (n := n) (fun _ => 1)
  have h1 : ∀ i j : Fin n, symmetricMatrix (fun _ : UpperPair n => (1 : ℝ)) i j
      = 1 - if i = j then 1 else 0 := by
    intro i j
    rcases lt_trichotomy i j with h | h | h
    · simp [symmetricMatrix, h, h.ne]
    · subst h; simp [symmetricMatrix]
    · simp [symmetricMatrix, h, not_lt_of_gt h, h.ne']
  simp_rw [h1] at h
  simp at h
  linarith

noncomputable def sx {n : ℕ} (u : UpperPair n → ℝ) : ℝ := ∑ e, (u e - 1 / 2)
noncomputable def sD {n : ℕ} (u : UpperPair n → ℝ) : ℝ := ∑ e, ((u e - 1 / 2) ^ 2 - 1 / 12)
noncomputable def sC {n : ℕ} (u : UpperPair n → ℝ) : ℝ :=
  ∑ p : Fin n × Fin n × Fin n, (if p.2.1 < p.2.2 then W u p.1 p.2.1 * W u p.1 p.2.2 else 0)
noncomputable def sQ {n : ℕ} (u : UpperPair n → ℝ) : ℝ :=
  ∑ i, ∑ k, (∑ j, W u j i * W u j k) ^ 2
noncomputable def sY {n : ℕ} (u : UpperPair n → ℝ) : ℝ :=
  √2 / √(Fintype.card (UpperPair n) : ℝ) * sx u

set_option maxHeartbeats 1000000 in
lemma det {n : ℕ} (u : UpperPair n → ℝ) (δ : ℝ) (hn : 2 ≤ n) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 1000)
    (hnδ : 1 ≤ δ * n) (hx : sx u ^ 2 < δ ^ 4 * n ^ 3) (hD : sD u ^ 2 < δ ^ 4 * n ^ 4)
    (hC : sC u ^ 2 < δ ^ 4 * n ^ 4) (hQ : sQ u < δ ^ 4 * n ^ 4) :
    |largestEigenvalue (symmetricMatrix u) - ((n : ℝ) / 2 - 1 / 3) - sY u| ≤ 31 * δ := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hA : ∀ i j, symmetricMatrix u i j = W u i j + if i = j then 0 else 1 / 2 := by
    intro i j
    rcases lt_trichotomy i j with h | h | h
    · simp [W, symmetricMatrix, h, h.ne]
    · subst h; simp [W, symmetricMatrix]
    · simp [W, symmetricMatrix, h, not_lt_of_gt h, h.ne']
  obtain ⟨s, hs⟩ : ∃ s, s = 2 * sx u / n := ⟨_, rfl⟩
  have hs' : n * s = 2 * sx u := by rw [hs]; field_simp
  obtain ⟨S, hS⟩ : ∃ S, S = s + ((n : ℝ) - 1) / 2 := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z : Fin n → ℝ, ∀ i, z i = ∑ j, W u i j - s := ⟨_, fun _ => rfl⟩
  have hWs : ∑ i, ∑ j, W u i j = 2 * sx u := sum_sym _
  have hd : ∀ i, ∑ j, symmetricMatrix u i j = S + z i := by
    intro i
    have : ∀ j, (if i = j then (0 : ℝ) else 1 / 2) = 1 / 2 - if i = j then 1 / 2 else 0 := by
      intro j; split_ifs <;> simp
    simp_rw [hA, Finset.sum_add_distrib, this, Finset.sum_sub_distrib]
    rw [hz, hS]; simp; ring
  have hz0 : ∑ i, z i = 0 := by
    simp_rw [hz, Finset.sum_sub_distrib]
    rw [hWs]; simp; linarith
  have hr : ∑ i, (∑ j, W u i j) ^ 2 = 2 * sD u + ((n : ℝ) ^ 2 - n) / 12 + 2 * sC u := by
    simp_rw [sum_pairs, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h1 : ∀ i j, W u i j ^ 2 = symmetricMatrix (fun e => (u e - 1 / 2) ^ 2) i j := by
      intro i j
      simp only [W, symmetricMatrix]
      split_ifs <;> simp
    simp_rw [h1, sum_sym]
    have h2 : ∑ e, (u e - 1 / 2) ^ 2 = sD u + (Fintype.card (UpperPair n) : ℝ) / 12 := by
      simp only [sD, Finset.sum_sub_distrib]; simp; ring
    have h3 : sC u = ∑ i, ∑ j, ∑ k, (if j < k then W u i j * W u i k else 0) := by
      simp only [sC, Fintype.sum_prod_type]
    rw [h2, ← h3, ← card_eq]; ring
  have hz2 : ∑ i, z i ^ 2 = 2 * sD u + ((n : ℝ) ^ 2 - n) / 12 + 2 * sC u - n * s ^ 2 := by
    have h : ∀ i, z i ^ 2 = (∑ j, W u i j) ^ 2 - 2 * s * (∑ j, W u i j) + s ^ 2 := by
      intro i; rw [hz]; ring
    simp_rw [h, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [← Finset.mul_sum, hr, hWs, ← hs']; simp; ring
  obtain ⟨T, hT⟩ : ∃ T, T = (∑ i, z i ^ 2) / n := ⟨_, rfl⟩
  have hT' : ∑ i, z i ^ 2 = n * T := by rw [hT]; field_simp
  obtain ⟨bx, b1, b2, b3⟩ := numeric n δ (sx u) (sD u) (sC u) S T hn0 hδ0 hδ hnδ hx hD hC
    (by rw [hS, mul_add, hs']; ring) (by rw [← hT', hz2, hs])
  have hK := opbound (W u) (W_symm u) (δ * n) (by positivity) (by
    have : sQ u = ∑ i, ∑ k, (∑ j, W u i j * W u j k) ^ 2 := by
      simp only [sQ]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
      congr 1
      exact Finset.sum_congr rfl fun j _ => by rw [W_symm u j i]
    rw [← this, mul_pow]; exact hQ.le)
  obtain ⟨l1, l2⟩ := eig hn0 (W u) (symmetricMatrix u) (W_symm u) hA S T (δ * n) z hd hz0 hT' hK b1
    (by positivity)
  have hY : |s - sY u| ≤ δ := by
    rw [hs]
    exact gapY n _ (sx u) δ hn2 hδ0 hδ (card_eq n) bx
  have hY' := abs_le.mp hY
  rw [abs_le]
  constructor <;> linarith [hY'.1, hY'.2]


noncomputable def nu : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)

instance : IsProbabilityMeasure nu := ⟨by simp [nu]⟩

noncomputable def Pr (n : ℕ) : Measure (UpperPair n → ℝ) := Measure.pi fun _ => nu

instance (n : ℕ) : IsProbabilityMeasure (Pr n) := by unfold Pr; infer_instance

lemma Pr_eq (n : ℕ) : Pr n = volume.restrict
    (Set.pi Set.univ (fun _ : UpperPair n => Set.Icc (0 : ℝ) 1)) := by
  rw [volume_pi, Measure.restrict_pi_pi]; rfl

lemma ae_mem (n : ℕ) : ∀ᵐ u ∂Pr n, ∀ e, |u e - 1 / 2| ≤ 1 / 2 := by
  rw [Pr_eq]
  filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ => measurableSet_Icc)] with u hu e
  have := hu e (Set.mem_univ e)
  rw [abs_le]; constructor <;> linarith [this.1, this.2]

lemma ae_W (n : ℕ) : ∀ᵐ u ∂Pr n, ∀ i j, |W u i j| ≤ 1 / 2 := by
  filter_upwards [ae_mem n] with u hu i j
  simp only [W, symmetricMatrix]
  split_ifs
  · exact hu _
  · exact hu _
  · norm_num

lemma meas_W {n : ℕ} (i j : Fin n) : Measurable (fun u : UpperPair n → ℝ => W u i j) := by
  simp only [W, symmetricMatrix]
  split_ifs <;> fun_prop

lemma nu_refl : MeasurePreserving (fun x : ℝ => 1 - x) nu nu := by
  have h := (Measure.measurePreserving_sub_left (volume : Measure ℝ) 1).restrict_preimage
    (measurableSet_Icc (a := (0 : ℝ)) (b := 1))
  have e : (fun x : ℝ => 1 - x) ⁻¹' Set.Icc 0 1 = Set.Icc 0 1 := by
    ext x; simp only [Set.mem_preimage, Set.mem_Icc]; constructor <;> rintro ⟨h1, h2⟩ <;>
      constructor <;> linarith
  rw [e] at h
  exact h

def fl {n : ℕ} (a b : Fin n) (u : UpperPair n → ℝ) : UpperPair n → ℝ :=
  fun e => if (e.1 = (a, b) ∨ e.1 = (b, a)) then 1 - u e else u e

lemma fl_mp {n : ℕ} (a b : Fin n) : MeasurePreserving (fl a b) (Pr n) (Pr n) := by
  have h : ∀ e : UpperPair n, MeasurePreserving
      (fun x : ℝ => if (e.1 = (a, b) ∨ e.1 = (b, a)) then 1 - x else x) nu nu := by
    intro e
    by_cases h : (e.1 = (a, b) ∨ e.1 = (b, a))
    · simp only [if_pos h]; exact nu_refl
    · simp only [if_neg h]; exact MeasurePreserving.id _
  exact measurePreserving_pi _ _ h

lemma W_fl {n : ℕ} (a b : Fin n) (u : UpperPair n → ℝ) (i j : Fin n) :
    W (fl a b u) i j = if (i = a ∧ j = b) ∨ (i = b ∧ j = a) then - W u i j else W u i j := by
  rcases lt_trichotomy i j with h | h | h
  · simp only [W, symmetricMatrix, dif_pos h, fl, Prod.mk.injEq]
    split_ifs <;> ring
  · subst h; simp [W_diag]
  · have h' := not_lt_of_gt h
    simp only [W, symmetricMatrix, dif_pos h, dif_neg h', fl, Prod.mk.injEq]
    by_cases hc : (i = a ∧ j = b) ∨ (i = b ∧ j = a)
    · rw [if_pos hc, if_pos (by tauto)]; ring
    · rw [if_neg hc, if_neg (by tauto)]

lemma odd_zero {n : ℕ} (a b : Fin n) (f : (UpperPair n → ℝ) → ℝ) (hf : Measurable f)
    (h : ∀ u, f (fl a b u) = - f u) : ∫ u, f u ∂Pr n = 0 := by
  have h1 := integral_map (μ := Pr n) (fl_mp a b).measurable.aemeasurable
    (f := f) hf.aestronglyMeasurable
  rw [(fl_mp a b).map_eq] at h1
  simp_rw [h, integral_neg] at h1
  linarith

lemma cherry {n : ℕ} (j i k j' i' k' : Fin n) (h1 : i ≠ k) (h2 : i' ≠ k')
    (h3 : ¬(j = j' ∧ i = i' ∧ k = k')) (h4 : ¬(j = j' ∧ i = k' ∧ k = i')) :
    ∫ u, (W u j i * W u j k) * (W u j' i' * W u j' k') ∂Pr n = 0 := by
  by_cases d1 : j = i
  · subst d1; simp [W_diag]
  by_cases d2 : j = k
  · subst d2; simp [W_diag]
  by_cases d3 : j' = i'
  · subst d3; simp [W_diag]
  by_cases d4 : j' = k'
  · subst d4; simp [W_diag]
  have hm : Measurable fun u : UpperPair n → ℝ => (W u j i * W u j k) * (W u j' i' * W u j' k') :=
    ((meas_W _ _).mul (meas_W _ _)).mul ((meas_W _ _).mul (meas_W _ _))
  by_cases hc : ((j' = j ∧ i' = i) ∨ (j' = i ∧ i' = j)) ∨ ((j' = j ∧ k' = i) ∨ (j' = i ∧ k' = j))
  · apply odd_zero j k _ hm
    intro u
    rw [W_fl, W_fl, W_fl, W_fl, if_neg (by grind), if_pos (by grind), if_neg (by grind),
      if_neg (by grind)]
    ring
  · apply odd_zero j i _ hm
    intro u
    rw [W_fl, W_fl, W_fl, W_fl, if_pos (by grind), if_neg (by grind), if_neg (by grind),
      if_neg (by grind)]
    ring

lemma int_mul {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ι → Ω → ℝ) (hm : ∀ p, Measurable (X p)) (hb : ∀ᵐ ω ∂μ, ∀ p, |X p ω| ≤ 1) (p q : ι) :
    Integrable (fun ω => X p ω * X q ω) μ := by
  refine Integrable.of_bound ((hm p).mul (hm q)).aestronglyMeasurable 1 ?_
  filter_upwards [hb] with ω h
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_one₀ (h p) (abs_nonneg _) (h q)

lemma int_sq {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ι → Ω → ℝ) (hm : ∀ p, Measurable (X p)) (hb : ∀ᵐ ω ∂μ, ∀ p, |X p ω| ≤ 1) :
    Integrable (fun ω => (∑ p, X p ω) ^ 2) μ := by
  simp_rw [sq, Finset.sum_mul_sum]
  exact integrable_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ => int_mul μ X hm hb p q

lemma orthsum {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ι → Ω → ℝ) (hm : ∀ p, Measurable (X p)) (hb : ∀ᵐ ω ∂μ, ∀ p, |X p ω| ≤ 1)
    (ho : ∀ p q, p ≠ q → ∫ ω, X p ω * X q ω ∂μ = 0) :
    ∫ ω, (∑ p, X p ω) ^ 2 ∂μ ≤ Fintype.card ι := by
  classical
  have hi := int_mul μ X hm hb
  simp_rw [sq, Finset.sum_mul_sum]
  rw [integral_finsetSum _ (fun p _ => integrable_finsetSum _ fun q _ => hi p q)]
  calc _ ≤ ∑ p : ι, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro p _
        rw [integral_finsetSum _ (fun q _ => hi p q),
          Finset.sum_eq_single p (fun q _ hq => ho p q hq.symm) (by simp)]
        calc _ ≤ ∫ _, (1 : ℝ) ∂μ := by
              apply integral_mono_ae (hi p p) (integrable_const _)
              filter_upwards [hb] with ω h
              have := abs_le.mp (h p)
              show X p ω * X p ω ≤ 1
              nlinarith [this.1, this.2]
          _ = 1 := by simp
    _ = _ := by simp

lemma markov {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → ℝ)
    (h0 : ∀ ω, 0 ≤ f ω) (hi : Integrable f μ) (B c : ℝ) (hB : ∫ ω, f ω ∂μ ≤ B) (hc : 0 < c) :
    μ.real {ω | c ≤ f ω} ≤ B / c := by
  rw [le_div_iff₀ hc, mul_comm]
  exact (mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall h0) hi c).trans hB

lemma nu_int (f : ℝ → ℝ) : ∫ x, f x ∂nu = ∫ x in (0 : ℝ)..1, f x := by
  rw [nu, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]

lemma nu1 : ∫ x, (x - 1 / 2) ∂nu = 0 := by
  rw [nu_int, intervalIntegral.integral_sub (by simp) (by simp)]
  simp

lemma nu2 : ∫ x, (x - 1 / 2) ^ 2 ∂nu = 1 / 12 := by
  rw [nu_int, intervalIntegral.integral_comp_sub_right (fun x => x ^ 2) (1 / 2)]
  rw [integral_pow]; norm_num

lemma nu3 : ∫ x, ((x - 1 / 2) ^ 2 - 1 / 12) ∂nu = 0 := by
  rw [integral_sub _ (integrable_const _), nu2]
  · simp
  · rw [nu]
    exact (Continuous.integrableOn_Icc (by fun_prop))

lemma pair_zero {n : ℕ} (g : ℝ → ℝ) (hg : Measurable g) (h0 : ∫ x, g x ∂nu = 0) (p q : UpperPair n)
    (hpq : p ≠ q) : ∫ u, g (u p) * g (u q) ∂Pr n = 0 := by
  have hI : iIndepFun (fun (i : UpperPair n) (ω : UpperPair n → ℝ) => g (ω i)) (Pr n) :=
    iIndepFun_pi (X := fun _ => g) (fun _ => hg.aemeasurable)
  have := (hI.indepFun hpq).integral_fun_mul_eq_mul_integral
    (hg.comp (measurable_pi_apply p)).aestronglyMeasurable
    (hg.comp (measurable_pi_apply q)).aestronglyMeasurable
  rw [this]
  have h1 := integral_map (μ := Pr n) (φ := fun u : UpperPair n → ℝ => u p)
    (measurable_pi_apply p).aemeasurable (f := g) hg.aestronglyMeasurable
  have h2 : (Pr n).map (fun u : UpperPair n → ℝ => u p) = nu :=
    (measurePreserving_eval (fun _ : UpperPair n => nu) p).map_eq
  rw [h2, h0] at h1
  rw [← h1, zero_mul]

lemma card_le {n : ℕ} (hn : 1 ≤ n) : (Fintype.card (UpperPair n) : ℝ) ≤ (n : ℝ) ^ 2 := by
  have h := card_eq n
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  nlinarith

lemma m_x {n : ℕ} (hn : 1 ≤ n) : Integrable (fun u : UpperPair n → ℝ => sx u ^ 2) (Pr n) ∧
    ∫ u, sx u ^ 2 ∂Pr n ≤ (n : ℝ) ^ 2 := by
  have hm : ∀ p : UpperPair n, Measurable fun u : UpperPair n → ℝ => u p - 1 / 2 :=
    fun p => by fun_prop
  have hb : ∀ᵐ u ∂Pr n, ∀ p, |u p - 1 / 2| ≤ 1 := by
    filter_upwards [ae_mem n] with u h p
    linarith [h p]
  exact ⟨int_sq (Pr n) (fun p u => u p - 1 / 2) hm hb,
    (orthsum (Pr n) (fun p u => u p - 1 / 2) hm hb
      (fun p q h => pair_zero (fun x => x - 1 / 2) (by fun_prop) nu1 p q h)).trans (card_le hn)⟩

lemma m_D {n : ℕ} (hn : 1 ≤ n) : Integrable (fun u : UpperPair n → ℝ => sD u ^ 2) (Pr n) ∧
    ∫ u, sD u ^ 2 ∂Pr n ≤ (n : ℝ) ^ 2 := by
  have hm : ∀ p : UpperPair n, Measurable fun u : UpperPair n → ℝ => (u p - 1 / 2) ^ 2 - 1 / 12 :=
    fun p => by fun_prop
  have hb : ∀ᵐ u ∂Pr n, ∀ p, |(u p - 1 / 2) ^ 2 - 1 / 12| ≤ 1 := by
    filter_upwards [ae_mem n] with u h p
    have := abs_le.mp (h p)
    rw [abs_le]
    constructor <;> nlinarith [this.1, this.2, sq_nonneg (u p - 1 / 2)]
  exact ⟨int_sq (Pr n) (fun p u => (u p - 1 / 2) ^ 2 - 1 / 12) hm hb,
    (orthsum (Pr n) (fun p u => (u p - 1 / 2) ^ 2 - 1 / 12) hm hb
      (fun p q h => pair_zero (fun x => (x - 1 / 2) ^ 2 - 1 / 12) (by fun_prop) nu3 p q h)).trans
        (card_le hn)⟩

lemma WW_le {n : ℕ} (u : UpperPair n → ℝ) (h : ∀ i j, |W u i j| ≤ 1 / 2) (a b c d : Fin n) :
    |W u a b * W u c d| ≤ 1 := by
  rw [abs_mul]
  exact mul_le_one₀ ((h _ _).trans (by norm_num)) (abs_nonneg _) ((h _ _).trans (by norm_num))

lemma m_C (n : ℕ) : Integrable (fun u : UpperPair n → ℝ => sC u ^ 2) (Pr n) ∧
    ∫ u, sC u ^ 2 ∂Pr n ≤ (n : ℝ) ^ 3 := by
  let X : Fin n × Fin n × Fin n → (UpperPair n → ℝ) → ℝ := fun p u =>
    if p.2.1 < p.2.2 then W u p.1 p.2.1 * W u p.1 p.2.2 else 0
  have hm : ∀ p, Measurable (X p) := by
    intro p
    simp only [X]
    split_ifs
    · exact (meas_W _ _).mul (meas_W _ _)
    · exact measurable_const
  have hb : ∀ᵐ u ∂Pr n, ∀ p, |X p u| ≤ 1 := by
    filter_upwards [ae_W n] with u h p
    simp only [X]
    split_ifs
    · exact WW_le u h _ _ _ _
    · simp
  refine ⟨int_sq (Pr n) X hm hb, (orthsum (Pr n) X hm hb ?_).trans ?_⟩
  · rintro ⟨j, i, k⟩ ⟨j', i', k'⟩ hne
    simp only [X]
    by_cases h1 : i < k
    · by_cases h2 : i' < k'
      · simp only [if_pos h1, if_pos h2]
        apply cherry _ _ _ _ _ _ h1.ne h2.ne
        · rintro ⟨rfl, rfl, rfl⟩; exact hne rfl
        · rintro ⟨rfl, rfl, rfl⟩; exact lt_asymm h1 h2
      · simp [h2]
    · simp [h1]
  · simp only [Fintype.card_prod, Fintype.card_fin]
    push_cast
    exact le_of_eq (by ring)

lemma m_Q (n : ℕ) : Integrable (fun u : UpperPair n → ℝ => sQ u) (Pr n) ∧
    ∫ u, sQ u ∂Pr n ≤ 2 * (n : ℝ) ^ 3 := by
  have hm : ∀ i k j : Fin n, Measurable (fun u : UpperPair n → ℝ => W u j i * W u j k) :=
    fun i k j => (meas_W _ _).mul (meas_W _ _)
  have hb : ∀ i k : Fin n, ∀ᵐ u ∂Pr n, ∀ j, |W u j i * W u j k| ≤ 1 := by
    intro i k
    filter_upwards [ae_W n] with u h j
    exact WW_le u h _ _ _ _
  have hi : ∀ i k : Fin n, Integrable (fun u : UpperPair n → ℝ => (∑ j, W u j i * W u j k) ^ 2) (Pr n) :=
    fun i k => int_sq (Pr n) (fun j u => W u j i * W u j k) (hm i k) (hb i k)
  refine ⟨integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => hi i k, ?_⟩
  simp only [sQ]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun k _ => hi i k)]
  have hle : ∀ i k : Fin n, ∫ u, (∑ j, W u j i * W u j k) ^ 2 ∂Pr n
      ≤ (if i = k then (n : ℝ) ^ 2 else 0) + n := by
    intro i k
    by_cases h : i = k
    · rw [if_pos h]
      calc _ ≤ ∫ _, (n : ℝ) ^ 2 ∂Pr n := by
            apply integral_mono_ae (hi i k) (integrable_const _)
            filter_upwards [hb i k] with u hu
            show (∑ j, W u j i * W u j k) ^ 2 ≤ (n : ℝ) ^ 2
            rw [sq_le_sq, abs_of_nonneg (by positivity : (0 : ℝ) ≤ n)]
            calc _ ≤ ∑ j, |W u j i * W u j k| := Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ _j : Fin n, (1 : ℝ) := Finset.sum_le_sum fun j _ => hu j
              _ = n := by simp
        _ = (n : ℝ) ^ 2 := by simp
        _ ≤ _ := by simp
    · rw [if_neg h, zero_add]
      refine (orthsum (Pr n) (fun j u => W u j i * W u j k) (hm i k) (hb i k) ?_).trans (by simp)
      intro p q hpq
      apply cherry _ _ _ _ _ _ h h
      · rintro ⟨h1, _⟩; exact hpq h1
      · rintro ⟨h1, _⟩; exact hpq h1
  calc _ ≤ ∑ i : Fin n, ∑ k : Fin n, ((if i = k then (n : ℝ) ^ 2 else 0) + n) := by
        apply Finset.sum_le_sum
        intro i _
        rw [integral_finsetSum _ (fun k _ => hi i k)]
        exact Finset.sum_le_sum fun k _ => hle i k
    _ = _ := by simp [Finset.sum_add_distrib]; ring

def bad (n : ℕ) (δ : ℝ) : Set (UpperPair n → ℝ) :=
  (({u | δ ^ 4 * n ^ 3 ≤ sx u ^ 2} ∪ {u | δ ^ 4 * n ^ 4 ≤ sD u ^ 2}) ∪
    {u | δ ^ 4 * n ^ 4 ≤ sC u ^ 2}) ∪ {u | δ ^ 4 * n ^ 4 ≤ sQ u}

lemma bad_le {n : ℕ} (hn : 1 ≤ n) (δ : ℝ) (hδ : 0 < δ) :
    (Pr n).real (bad n δ) ≤ 5 / δ ^ 4 * (1 / (n : ℝ)) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have b1 := markov (Pr n) _ (fun u => sq_nonneg _) (m_x hn).1 _ (δ ^ 4 * n ^ 3) (m_x hn).2 (by positivity)
  have b2 := markov (Pr n) _ (fun u => sq_nonneg _) (m_D hn).1 _ (δ ^ 4 * n ^ 4) (m_D hn).2 (by positivity)
  have b3 := markov (Pr n) _ (fun u => sq_nonneg _) (m_C n).1 _ (δ ^ 4 * n ^ 4) (m_C n).2 (by positivity)
  have b4 := markov (Pr n) (fun u => sQ u) (fun u => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _) (m_Q n).1 _ (δ ^ 4 * n ^ 4) (m_Q n).2 (by positivity)
  have u1 := measureReal_union_le (μ := Pr n) (({u | δ ^ 4 * n ^ 3 ≤ sx u ^ 2} ∪
    {u | δ ^ 4 * n ^ 4 ≤ sD u ^ 2}) ∪ {u | δ ^ 4 * n ^ 4 ≤ sC u ^ 2}) {u | δ ^ 4 * n ^ 4 ≤ sQ u}
  have u2 := measureReal_union_le (μ := Pr n) ({u | δ ^ 4 * n ^ 3 ≤ sx u ^ 2} ∪
    {u | δ ^ 4 * n ^ 4 ≤ sD u ^ 2}) {u | δ ^ 4 * n ^ 4 ≤ sC u ^ 2}
  have u3 := measureReal_union_le (μ := Pr n) {u | δ ^ 4 * n ^ 3 ≤ sx u ^ 2}
    {u | δ ^ 4 * n ^ 4 ≤ sD u ^ 2}
  have e1 : (n : ℝ) ^ 2 / (δ ^ 4 * n ^ 3) = 1 / δ ^ 4 * (1 / n) := by field_simp
  have e2 : (n : ℝ) ^ 2 / (δ ^ 4 * n ^ 4) ≤ 1 / δ ^ 4 * (1 / n) := by
    rw [← e1]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hn1 (by norm_num)) (by positivity)
  have e3 : (n : ℝ) ^ 3 / (δ ^ 4 * n ^ 4) = 1 / δ ^ 4 * (1 / n) := by field_simp
  have e4 : 2 * (n : ℝ) ^ 3 / (δ ^ 4 * n ^ 4) = 2 * (1 / δ ^ 4 * (1 / n)) := by field_simp
  have e5 : 5 / δ ^ 4 * (1 / (n : ℝ)) = 5 * (1 / δ ^ 4 * (1 / n)) := by ring
  rw [e1] at b1
  rw [e3] at b3
  rw [e4] at b4
  rw [e5]
  unfold bad
  linarith

lemma card_tendsto : Tendsto (fun n => Fintype.card (UpperPair n)) atTop atTop := by
  apply tendsto_atTop_mono _ (tendsto_sub_atTop_nat 1)
  intro n
  have h := card_eq n
  rcases Nat.lt_or_ge n 2 with h2 | h2
  · omega
  · have h3 : (2 : ℝ) ≤ n := by exact_mod_cast h2
    have : ((n - 1 : ℕ) : ℝ) ≤ (Fintype.card (UpperPair n) : ℝ) := by
      rw [Nat.cast_sub (by omega)]; push_cast; nlinarith
    exact_mod_cast this

lemma meas_Y (n : ℕ) : Measurable (fun u : UpperPair n → ℝ => sY u) := by
  unfold sY sx; fun_prop

lemma char_Y (n : ℕ) (t : ℝ) : charFun ((Pr n).map (fun u => sY u)) t =
    (charFun (nu.map (fun v => √12 * (v - 1 / 2)))
      ((√(Fintype.card (UpperPair n) : ℝ))⁻¹ * (t / √6))) ^ Fintype.card (UpperPair n) := by
  rw [charFun_apply_real, charFun_apply_real,
    integral_map (meas_Y n).aemeasurable (by fun_prop),
    integral_map (by fun_prop) (by fun_prop), Pr, ← integral_fintype_prod_eq_pow (ι := UpperPair n)]
  congr 1
  ext u
  rw [← Complex.exp_sum]
  congr 1
  rw [← Finset.sum_mul]
  congr 1
  rw [← Complex.ofReal_mul]
  have h12 : √12 = √6 * √2 := by rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have h6 : √6 ≠ 0 := by positivity
  have : t * sY u = ∑ i, ((√(Fintype.card (UpperPair n) : ℝ))⁻¹ * (t / √6))
      * (√12 * (u i - 1 / 2)) := by
    rw [← Finset.mul_sum, ← Finset.mul_sum, h12, sY, sx]
    generalize ∑ i, (u i - 1 / 2) = q
    field_simp
  rw [this]
  push_cast
  rfl

lemma clt (y : ℝ) : Tendsto (fun n => (Pr n).real {u | sY u ≤ y}) atTop
    (𝓝 ((gaussianReal 0 (1 / 6)).real (Set.Iic y))) := by
  have key := fun t : ℝ => tendsto_charFun_inv_sqrt_mul_pow (P := nu)
    (X := fun v => √12 * (v - 1 / 2)) (by fun_prop)
    (by rw [integral_const_mul, nu1, mul_zero])
    (by
      simp only [Pi.pow_apply, mul_pow]
      rw [integral_const_mul, nu2, Real.sq_sqrt (by norm_num)]; norm_num) t
  let L : ℕ → ProbabilityMeasure ℝ := fun n =>
    ⟨(Pr n).map (fun u => sY u), Measure.isProbabilityMeasure_map (meas_Y n).aemeasurable⟩
  have hL : Tendsto L atTop (𝓝 ⟨gaussianReal 0 (1 / 6), inferInstance⟩) := by
    refine ProbabilityMeasure.tendsto_iff_tendsto_charFun.2 fun t => ?_
    have h := (key (t / √6)).comp card_tendsto
    have e : charFun (gaussianReal 0 (1 / 6)) t = Complex.exp (-((t / √6 : ℝ) : ℂ) ^ 2 / 2) := by
      rw [charFun_gaussianReal]
      congr 1
      have : ((t / √6 : ℝ) : ℂ) ^ 2 = (t : ℂ) ^ 2 / 6 := by
        rw [← Complex.ofReal_pow, div_pow, Real.sq_sqrt (by norm_num)]; push_cast; rfl
      rw [this]; push_cast; ring
    show Tendsto (fun n => charFun ((Pr n).map (fun u => sY u)) t) atTop
      (𝓝 (charFun (gaussianReal 0 (1 / 6)) t))
    rw [e]
    simp_rw [char_Y]
    exact h
  have hz : gaussianReal 0 (1 / 6) (frontier (Set.Iic y)) = 0 := by
    have := nullSingletonClass_gaussianReal (μ := 0) (v := 1 / 6) (by norm_num)
    rw [frontier_Iic]; exact measure_singleton y
  have h : Tendsto (fun n => (L n : Measure ℝ) (Set.Iic y)) atTop
      (𝓝 (gaussianReal 0 (1 / 6) (Set.Iic y))) :=
    ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hL (E := Set.Iic y) hz
  have h2 := (ENNReal.tendsto_toReal (measure_ne_top (gaussianReal 0 (1 / 6)) (Set.Iic y))).comp h
  refine h2.congr fun n => ?_
  show ((Pr n).map (fun u => sY u) (Set.Iic y)).toReal = _
  rw [Measure.map_apply (meas_Y n) measurableSet_Iic]
  rfl

lemma gauss_eq (y : ℝ) : gaussianCDF y = (gaussianReal 0 (1 / 6)).real (Set.Iic y) := by
  rw [measureReal_def, gaussianReal_apply_eq_integral _ (by norm_num),
    ENNReal.toReal_ofReal (integral_nonneg fun x => gaussianPDFReal_nonneg _ _ _), gaussianCDF]
  congr 1
  ext t
  rw [gaussianPDFReal_def]
  have h1 : √(3 / Real.pi) = (√(2 * Real.pi * ((1 / 6 : NNReal) : ℝ)))⁻¹ := by
    rw [← Real.sqrt_inv]
    congr 1
    push_cast
    field_simp
    norm_num
  have h2 : -3 * t ^ 2 = -(t - 0) ^ 2 / (2 * ((1 / 6 : NNReal) : ℝ)) := by
    push_cast; ring
  rw [h1, h2]

lemma gauss_cont : Continuous gaussianCDF := by
  let f : ℝ → ℝ := fun t => √(3 / Real.pi) * Real.exp (-3 * t ^ 2)
  have hf : Integrable f := (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 3)).const_mul _
  have h : gaussianCDF = fun y => gaussianCDF 0 + ∫ t in (0 : ℝ)..y, f t := by
    ext y
    rw [← intervalIntegral.integral_Iic_sub_Iic hf.integrableOn hf.integrableOn]
    simp only [gaussianCDF, f]
    ring
  rw [h]
  exact continuous_const.add
    (intervalIntegral.continuous_primitive (fun a b => hf.intervalIntegrable) 0)

lemma cdf_eq (n : ℕ) (x : ℝ) : centeredCDF n x = (Pr n).real
    {u | largestEigenvalue (symmetricMatrix u) - ((n : ℝ) / 2 - 1 / 3) ≤ x} := by
  rw [centeredCDF, measureReal_def, Pr_eq,
    Measure.restrict_apply' (MeasurableSet.univ_pi fun _ => measurableSet_Icc), Set.inter_comm]

lemma bad_tendsto (δ : ℝ) : Tendsto (fun n : ℕ => 5 / δ ^ 4 * (1 / (n : ℝ))) atTop (𝓝 0) := by
  simpa using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (5 / δ ^ 4)

lemma close {ε : ℝ} (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ u : UpperPair n → ℝ,
    u ∉ bad n δ → |largestEigenvalue (symmetricMatrix u) - ((n : ℝ) / 2 - 1 / 3) - sY u| ≤ ε := by
  refine ⟨min (1 / 1000) (ε / 31), by positivity, ?_⟩
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = min (1 / 1000) (ε / 31) := ⟨_, rfl⟩
  rw [← hδ]
  have h0 : 0 < δ := by rw [hδ]; positivity
  have h1 : δ ≤ 1 / 1000 := hδ ▸ min_le_left _ _
  have h2 : δ ≤ ε / 31 := hδ ▸ min_le_right _ _
  have h3 : ∀ᶠ n : ℕ in atTop, 1 ≤ δ * n :=
    ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop h0).eventually_ge_atTop 1
  filter_upwards [h3, eventually_ge_atTop 2] with n hn hn2 u hu
  simp only [bad, Set.mem_union, Set.mem_setOf_eq, not_or, not_le] at hu
  obtain ⟨⟨⟨a, b⟩, c⟩, d⟩ := hu
  exact (det u δ hn2 h0 h1 hn a b c d).trans (by linarith)

end OMA.P_mo_290645

open OMA.P_mo_290645

theorem OMA.solution : type_of% @OMA.S_mo_290645.main := by
  intro x
  rw [tendsto_order]
  constructor
  · intro a ha
    obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff.mp
      ((gauss_cont.tendsto x).eventually (lt_mem_nhds ha))
    have h1 := hb (y := x - r / 2) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
    obtain ⟨δ, hδ, hc⟩ := close (half_pos hr)
    have h2 := (clt (x - r / 2)).sub (bad_tendsto δ)
    rw [← gauss_eq, sub_zero] at h2
    filter_upwards [hc, h2.eventually (lt_mem_nhds h1), eventually_ge_atTop 1] with n h3 h4 h5
    refine h4.trans_le ?_
    have h6 := bad_le h5 δ hδ
    rw [cdf_eq]
    have h7 : (Pr n).real {u | sY u ≤ x - r / 2} ≤ (Pr n).real
        ({u | largestEigenvalue (symmetricMatrix u) - ((n : ℝ) / 2 - 1 / 3) ≤ x} ∪ bad n δ) := by
      apply measureReal_mono _ (measure_ne_top _ _)
      intro u hu
      by_cases hB : u ∈ bad n δ
      · exact Or.inr hB
      · left
        have := (abs_le.mp (h3 u hB)).2
        simp only [Set.mem_setOf_eq] at hu ⊢
        linarith
    have h8 := h7.trans (measureReal_union_le _ _)
    linarith
  · intro a ha
    obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff.mp
      ((gauss_cont.tendsto x).eventually (gt_mem_nhds ha))
    have h1 := hb (y := x + r / 2) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
    obtain ⟨δ, hδ, hc⟩ := close (half_pos hr)
    have h2 := (clt (x + r / 2)).add (bad_tendsto δ)
    rw [← gauss_eq, add_zero] at h2
    filter_upwards [hc, h2.eventually (gt_mem_nhds h1), eventually_ge_atTop 1] with n h3 h4 h5
    refine lt_of_le_of_lt ?_ h4
    have h6 := bad_le h5 δ hδ
    rw [cdf_eq]
    have h7 : (Pr n).real {u | largestEigenvalue (symmetricMatrix u) - ((n : ℝ) / 2 - 1 / 3) ≤ x}
        ≤ (Pr n).real ({u | sY u ≤ x + r / 2} ∪ bad n δ) := by
      apply measureReal_mono _ (measure_ne_top _ _)
      intro u hu
      by_cases hB : u ∈ bad n δ
      · exact Or.inr hB
      · left
        have := (abs_le.mp (h3 u hB)).1
        simp only [Set.mem_setOf_eq] at hu ⊢
        linarith
    have h8 := h7.trans (measureReal_union_le _ _)
    linarith
