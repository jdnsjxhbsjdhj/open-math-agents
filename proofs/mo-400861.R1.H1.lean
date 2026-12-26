import OMAReductions.R_mo_400861_R1

-- Step mo-400861.R1.H1: hypothesis H1 of reduction mo-400861.R1
-- Credit: @MissingPackage
-- Proof. A skew game always has an optimal strategy x with x^T S >= 0 (Hahn-Banach separation).
-- Generic matrices (every column submatrix S_(L+i, L) has trivial kernel) have a unique
-- optimal strategy; the generic set has full measure by Fubini along a single entry and
-- induction on |L|. Flipping the signs of row i and column i preserves the law and, on
-- generic matrices, swaps whether some optimal strategy avoids i, so that event has
-- probability 1/2 and the expected support size is n/2 (Kaplansky 1945; Brandl 2017).

namespace OMA.Mo400861H1Flip

open MeasureTheory Finset

variable {n : ℕ}

def skw (A : Fin n → Fin n → ℝ) : Fin n → Fin n → ℝ :=
  fun i j => if i < j then A i j else if j < i then -A j i else 0

lemma skw_anti (A : Fin n → Fin n → ℝ) (i j : Fin n) : skw A j i = -skw A i j := by
  unfold skw
  rcases lt_trichotomy i j with h | rfl | h
  · simp [h, not_lt.2 h.le]
  · simp
  · simp [h, not_lt.2 h.le]

lemma cont_skw (k j : Fin n) : Continuous fun A : Fin n → Fin n → ℝ => skw A k j := by
  unfold skw
  split_ifs
  · fun_prop
  · fun_prop
  · exact continuous_const

/-- The quadratic form of a skew matrix vanishes. -/
lemma quad (B : Fin n → Fin n → ℝ) (z : Fin n → ℝ) :
    ∑ j, z j * ∑ k, z k * skw B k j = 0 := by
  have h : ∑ j, z j * ∑ k, z k * skw B k j = ∑ j, ∑ k, z j * (z k * skw B k j) := by
    simp_rw [Finset.mul_sum]
  have h2 : ∑ j, ∑ k, z j * (z k * skw B k j) = ∑ k, ∑ j, z j * (z k * skw B k j) :=
    Finset.sum_comm
  have h3 : ∑ k, ∑ j, z j * (z k * skw B k j) = -∑ k, ∑ j, z k * (z j * skw B j k) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [skw_anti B j k]; ring
  linarith

/-- Genericity: every column-submatrix with one extra row has trivial kernel. -/
def Gen (A : Fin n → Fin n → ℝ) : Prop :=
  ∀ (L : Finset (Fin n)) (i : Fin n), i ∉ L → ∀ u : Fin n → ℝ, (∀ k ∉ L, u k = 0) →
    (∀ j ∈ insert i L, ∑ k, u k * skw A k j = 0) → u = 0

lemma core {A : Fin n → Fin n → ℝ} (hG : Gen A) {z : Fin n → ℝ} {i : Fin n}
    (hz : ∀ k, 0 ≤ z k) (hzi : z i = 0) (hS : ∀ j, 0 ≤ ∑ k, z k * skw A k j)
    (hSi : ∑ k, z k * skw A k i = 0) : z = 0 := by
  have hprod := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => mul_nonneg (hz j) (hS j))).1 (quad A z)
  refine hG (univ.filter fun k => z k ≠ 0) i (by simp [hzi]) z (by simp) fun j hj => ?_
  rcases Finset.mem_insert.1 hj with rfl | hj
  · exact hSi
  · exact (mul_eq_zero.1 (hprod j (mem_univ j))).resolve_left (Finset.mem_filter.1 hj).2

lemma uniq {A : Fin n → Fin n → ℝ} (hG : Gen A) {x y : Fin n → ℝ}
    (hx0 : ∀ k, 0 ≤ x k) (hx1 : ∑ k, x k = 1) (hxS : ∀ j, 0 ≤ ∑ k, x k * skw A k j)
    (hy0 : ∀ k, 0 ≤ y k) (hy1 : ∑ k, y k = 1) (hyS : ∀ j, 0 ≤ ∑ k, y k * skw A k j) :
    x = y := by
  have cross : ∑ j, y j * ∑ k, x k * skw A k j = -∑ j, x j * ∑ k, y k * skw A k j := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [skw_anti]; ring
  have h1 : 0 ≤ ∑ j, y j * ∑ k, x k * skw A k j :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hy0 j) (hxS j)
  have h2 : 0 ≤ ∑ j, x j * ∑ k, y k * skw A k j :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hx0 j) (hyS j)
  have pxy := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => mul_nonneg (hy0 j) (hxS j))).1 (by linarith)
  have pyx := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => mul_nonneg (hx0 j) (hyS j))).1 (by linarith)
  have pxx := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => mul_nonneg (hx0 j) (hxS j))).1 (quad A x)
  have pyy := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => mul_nonneg (hy0 j) (hyS j))).1 (quad A y)
  have hxz : ∀ j, (x j ≠ 0 ∨ y j ≠ 0) → ∑ k, x k * skw A k j = 0 := fun j hj =>
    hj.elim (fun h => (mul_eq_zero.1 (pxx j (mem_univ j))).resolve_left h)
      (fun h => (mul_eq_zero.1 (pxy j (mem_univ j))).resolve_left h)
  have hyz : ∀ j, (x j ≠ 0 ∨ y j ≠ 0) → ∑ k, y k * skw A k j = 0 := fun j hj =>
    hj.elim (fun h => (mul_eq_zero.1 (pyx j (mem_univ j))).resolve_left h)
      (fun h => (mul_eq_zero.1 (pyy j (mem_univ j))).resolve_left h)
  obtain ⟨k, hk⟩ : ∃ k, x k ≠ 0 := by
    by_contra h; push Not at h; simp [h] at hx1
  set L := univ.filter fun j => x j ≠ 0 ∨ y j ≠ 0
  have hu := hG (L.erase k) k (Finset.notMem_erase k L) (fun j => y k * x j - x k * y j)
    (fun j hj => by
      by_cases hjk : j = k
      · subst hjk; ring
      · have : j ∉ L := fun h => hj (Finset.mem_erase.2 ⟨hjk, h⟩)
        simp only [L, Finset.mem_filter, mem_univ, true_and, not_or, not_not] at this
        simp [this.1, this.2])
    (fun j hj => by
      have hjL : j ∈ L := by
        rcases Finset.mem_insert.1 hj with rfl | hj
        · simp [L, hk]
        · exact Finset.mem_of_mem_erase hj
      have hjL' : x j ≠ 0 ∨ y j ≠ 0 := by simpa [L] using hjL
      simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
      rw [hxz j hjL', hyz j hjL']; ring)
  have hyx : y k = x k := by
    have := congrArg (fun f => ∑ j, f j) hu
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, hx1, hy1, Pi.zero_apply,
      Finset.sum_const_zero] at this
    linarith
  funext j
  have := congrFun hu j
  simp only [hyx, Pi.zero_apply] at this
  have : x k * (x j - y j) = 0 := by linarith
  have := (mul_eq_zero.1 this).resolve_left hk
  linarith

/-- Every skew game has an optimal strategy guaranteeing value at least `0`. -/
lemma exists_opt (hn : 0 < n) (B : Fin n → Fin n → ℝ) :
    ∃ x : Fin n → ℝ, (∀ k, 0 ≤ x k) ∧ ∑ k, x k = 1 ∧ ∀ j, 0 ≤ ∑ k, x k * skw B k j := by
  by_contra hne
  push Not at hne
  set T := Matrix.vecMulLinear (skw B)
  have hT : ∀ x j, T x j = ∑ k, x k * skw B k j := fun x j => rfl
  have hdisj : Disjoint (T '' stdSimplex ℝ (Fin n)) (Set.Ici 0) := by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨x, ⟨hx0, hx1⟩, rfl⟩ h
    obtain ⟨j, hj⟩ := hne x hx0 hx1
    have := (Set.mem_Ici.1 h) j
    rw [Pi.zero_apply, hT] at this
    linarith
  obtain ⟨f, u, v, hfu, huv, hfv⟩ := geometric_hahn_banach_compact_closed
    ((convex_stdSimplex ℝ (Fin n)).linear_image T)
    ((isCompact_stdSimplex ℝ (Fin n)).image T.continuous_of_finiteDimensional)
    (convex_Ici 0) isClosed_Ici hdisj
  set y : Fin n → ℝ := fun i => f fun j => if i = j then 1 else 0
  have hf : ∀ w, f w = ∑ i, w i * y i := fun w => by
    have := LinearMap.pi_apply_eq_sum_univ (f : (Fin n → ℝ) →ₗ[ℝ] ℝ) w
    simpa [smul_eq_mul] using this
  have hv : v < 0 := by simpa using hfv 0 (Set.mem_Ici.2 le_rfl)
  have hy0 : ∀ i, 0 ≤ y i := by
    intro i
    by_contra hi
    push Not at hi
    have hmem : (v / y i) • (fun j => if i = j then (1 : ℝ) else 0) ∈ Set.Ici (0 : Fin n → ℝ) := by
      intro j
      simp only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul]
      split_ifs
      · rw [mul_one]; exact (div_pos_of_neg_of_neg hv hi).le
      · rw [mul_zero]
    have := hfv _ hmem
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hi.ne] at this
    exact lt_irrefl _ this
  set Y := ∑ i, y i
  have hY : 0 < Y := by
    rcases (Finset.sum_nonneg fun i _ => hy0 i : 0 ≤ Y).lt_or_eq with h | h
    · exact h
    · exfalso
      have hy : ∀ i, y i = 0 := fun i =>
        (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hy0 i).1 h.symm i (mem_univ i)
      have hmem : T (fun j => if j = ⟨0, hn⟩ then 1 else 0) ∈ T '' stdSimplex ℝ (Fin n) :=
        ⟨_, ⟨fun j => by split_ifs <;> norm_num, by simp⟩, rfl⟩
      have := hfu _ hmem
      rw [hf] at this
      simp [hy] at this
      linarith
  set x : Fin n → ℝ := fun i => y i / Y
  have hx : x ∈ stdSimplex ℝ (Fin n) :=
    ⟨fun i => div_nonneg (hy0 i) hY.le, by simp only [x, ← Finset.sum_div]; exact div_self hY.ne'⟩
  have := hfu _ ⟨x, hx, rfl⟩
  rw [hf] at this
  have hyx : ∀ i, y i = Y * x i := fun i => by simp only [x]; field_simp
  have h0 : ∑ i, T x i * y i = 0 := by
    simp_rw [hyx, hT]
    have := quad B x
    calc ∑ i, (∑ k, x k * skw B k i) * (Y * x i)
        = Y * ∑ i, x i * ∑ k, x k * skw B k i := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_; ring
      _ = 0 := by rw [this, mul_zero]
  linarith

/-- The maximin selector is optimal on skew games. -/
lemma opt_opt (hn : 0 < n) (opt : (Fin n → Fin n → ℝ) → Fin n → ℝ)
    (hopt : ∀ M : Fin n → Fin n → ℝ,
      (∀ i, 0 ≤ opt M i) ∧ ∑ i, opt M i = 1 ∧
      ∀ x : Fin n → ℝ, (∀ i, 0 ≤ x i) → ∑ i, x i = 1 →
        ∃ y : Fin n → ℝ, (∀ j, 0 ≤ y j) ∧ ∑ j, y j = 1 ∧
          ∀ y' : Fin n → ℝ, (∀ j, 0 ≤ y' j) → ∑ j, y' j = 1 →
            ∑ i, ∑ j, x i * M i j * y j ≤ ∑ i, ∑ j, opt M i * M i j * y' j)
    (A : Fin n → Fin n → ℝ) :
    (∀ k, 0 ≤ opt (skw A) k) ∧ ∑ k, opt (skw A) k = 1 ∧
      ∀ j, 0 ≤ ∑ k, opt (skw A) k * skw A k j := by
  obtain ⟨h0, h1, h⟩ := hopt (skw A)
  refine ⟨h0, h1, fun j => ?_⟩
  obtain ⟨x, hx0, hx1, hxS⟩ := exists_opt hn A
  obtain ⟨y, hy0, hy1, hy⟩ := h x hx0 hx1
  have := hy (fun k => if k = j then 1 else 0) (fun k => by split_ifs <;> norm_num) (by simp)
  have hl : ∑ i, ∑ k, x i * skw A i k * y k = ∑ k, (∑ i, x i * skw A i k) * y k := by
    rw [Finset.sum_comm]; simp_rw [Finset.sum_mul]
  have hr : ∑ i, ∑ k, opt (skw A) i * skw A i k * (if k = j then 1 else 0) =
      ∑ i, opt (skw A) i * skw A i j := by
    simp
  rw [hl, hr] at this
  exact le_trans (Finset.sum_nonneg fun k _ => mul_nonneg (hxS k) (hy0 k)) this

/-! Sign flips of a row and a column. -/

def dd (i k : Fin n) : ℝ := if k = i then -1 else 1

def flp (i : Fin n) (A : Fin n → Fin n → ℝ) : Fin n → Fin n → ℝ :=
  fun a b => dd i a * dd i b * A a b

lemma skw_flp (i : Fin n) (A : Fin n → Fin n → ℝ) (k j : Fin n) :
    skw (flp i A) k j = dd i k * dd i j * skw A k j := by
  unfold skw flp; split_ifs <;> ring

/-- Neither `A` nor its flip has an optimal strategy avoiding `i`. -/
lemma neither {A : Fin n → Fin n → ℝ} (hG : Gen A) {i : Fin n} {x x' : Fin n → ℝ}
    (hx0 : ∀ k, 0 ≤ x k) (hx1 : ∑ k, x k = 1) (hxi : x i = 0)
    (hxS : ∀ j, 0 ≤ ∑ k, x k * skw A k j)
    (hx'0 : ∀ k, 0 ≤ x' k) (hx'1 : ∑ k, x' k = 1) (hx'i : x' i = 0)
    (hx'S : ∀ j, 0 ≤ ∑ k, x' k * skw (flp i A) k j) : False := by
  have conv : ∀ j, ∑ k, x' k * skw (flp i A) k j = dd i j * ∑ k, x' k * skw A k j := by
    intro j
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [skw_flp]
    by_cases hk : k = i
    · subst hk; simp [hx'i]
    · simp only [dd, hk, if_false]; ring
  have hx'S' : ∀ j, j ≠ i → 0 ≤ ∑ k, x' k * skw A k j := fun j hj => by
    have := conv j ▸ hx'S j; simpa [dd, hj] using this
  set a := ∑ k, x k * skw A k i
  set b := ∑ k, x' k * skw A k i
  have ha : 0 ≤ a := hxS i
  have hb : b ≤ 0 := by have := conv i ▸ hx'S i; simp [dd] at this; linarith
  rcases ha.lt_or_eq with ha | ha
  · have hz := core hG (z := fun k => -b * x k + a * x' k) (i := i)
      (fun k => add_nonneg (mul_nonneg (by linarith) (hx0 k)) (mul_nonneg ha.le (hx'0 k)))
      (by simp [hxi, hx'i])
      (fun j => by
        simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
        by_cases hj : j = i
        · subst hj; nlinarith
        · exact add_nonneg (mul_nonneg (by linarith) (hxS j)) (mul_nonneg ha.le (hx'S' j hj)))
      (by simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]; ring)
    have := congrArg (fun f => ∑ k, f k) hz
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hx1, hx'1, Pi.zero_apply,
      Finset.sum_const_zero] at this
    linarith
  · have := core hG hx0 hxi hxS ha.symm
    simp [this] at hx1

/-- `A` and its flip cannot both have optimal strategies using `i`. -/
lemma both (hn : 2 ≤ n) {A : Fin n → Fin n → ℝ} (hG : Gen A) {i : Fin n} {x x' : Fin n → ℝ}
    (hx0 : ∀ k, 0 ≤ x k) (hxi : 0 < x i)
    (hxS : ∀ j, 0 ≤ ∑ k, x k * skw A k j)
    (hx'0 : ∀ k, 0 ≤ x' k) (hx'i : 0 < x' i)
    (hx'S : ∀ j, 0 ≤ ∑ k, x' k * skw (flp i A) k j) : False := by
  have cs := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => mul_nonneg (hx0 j) (hxS j))).1 (quad A x) i (mem_univ i)
  have cs' := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => mul_nonneg (hx'0 j) (hx'S j))).1 (quad (flp i A) x') i (mem_univ i)
  have cs0 := (mul_eq_zero.1 cs).resolve_left hxi.ne'
  have cs0' := (mul_eq_zero.1 cs').resolve_left hx'i.ne'
  have conv : ∀ j, ∑ k, dd i k * (x' k * skw A k j) =
      dd i j * ∑ k, x' k * skw (flp i A) k j := by
    intro j
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [skw_flp]
    have : dd i j * dd i j = 1 := by unfold dd; split_ifs <;> norm_num
    linear_combination (dd i k * x' k * skw A k j) * this.symm
  have hu := core hG (z := fun k => x' i * x k + x i * (dd i k * x' k)) (i := i)
    (fun k => by
      by_cases hk : k = i
      · subst hk; simp [dd]; ring_nf; rfl
      · simp only [dd, hk, if_false, one_mul]
        exact add_nonneg (mul_nonneg hx'i.le (hx0 k)) (mul_nonneg hxi.le (hx'0 k)))
    (by simp [dd]; ring)
    (fun j => by
      simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
      rw [conv]
      by_cases hj : j = i
      · subst hj; rw [cs0, cs0']; simp
      · simp only [dd, hj, if_false, one_mul]
        exact add_nonneg (mul_nonneg hx'i.le (hxS j)) (mul_nonneg hxi.le (hx'S j)))
    (by
      simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
      rw [conv, cs0, cs0']; simp)
  have hzero : ∀ k, k ≠ i → x k = 0 ∧ x' k = 0 := fun k hk => by
    have := congrFun hu k
    simp only [dd, hk, if_false, one_mul, Pi.zero_apply] at this
    have h1 := mul_nonneg hx'i.le (hx0 k)
    have h2 := mul_nonneg hxi.le (hx'0 k)
    exact ⟨(mul_eq_zero.1 (by linarith : x' i * x k = 0)).resolve_left hx'i.ne',
      (mul_eq_zero.1 (by linarith : x i * x' k = 0)).resolve_left hxi.ne'⟩
  obtain ⟨j, hj⟩ : ∃ j : Fin n, j ≠ i := by
    by_contra h; push Not at h
    have := Fintype.card_le_one_iff.2 fun a b => (h a).trans (h b).symm
    simp at this; omega
  have e1 : ∑ k, x k * skw A k j = x i * skw A i j :=
    Finset.sum_eq_single i (fun k _ hk => by rw [(hzero k hk).1, zero_mul]) (by simp)
  have e2 : ∑ k, x' k * skw (flp i A) k j = x' i * skw (flp i A) i j :=
    Finset.sum_eq_single i (fun k _ hk => by rw [(hzero k hk).2, zero_mul]) (by simp)
  have s1 : 0 ≤ skw A i j := by
    have := hxS j; rw [e1] at this; exact nonneg_of_mul_nonneg_right (by linarith) hxi
  have s2 : skw A i j ≤ 0 := by
    have := hx'S j; rw [e2, skw_flp] at this
    simp only [dd, hj, if_true, if_false] at this
    nlinarith
  have hS : skw A i j = 0 := le_antisymm s2 s1
  have := hG {j} i (by simpa using hj.symm) (fun k => if k = j then 1 else 0)
    (fun k hk => by simp at hk; simp [hk])
    (fun l hl => by
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', mem_univ, if_true]
      rcases Finset.mem_insert.1 hl with rfl | hl
      · rw [skw_anti, hS, neg_zero]
      · rw [Finset.mem_singleton.1 hl]; unfold skw; simp)
  have := congrFun this j
  simp at this

/-! Closed sets and measurability. -/

lemma isClosed_ex {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {K : Set Y}
    (hK : IsCompact K) (P : X → Y → Prop) (hP : IsClosed {p : X × Y | P p.1 p.2}) :
    IsClosed {a | ∃ y ∈ K, P a y} := by
  haveI := isCompact_iff_compactSpace.mp hK
  have : {a | ∃ y ∈ K, P a y} = Prod.fst '' {p : X × K | P p.1 p.2} := by
    ext a
    constructor
    · rintro ⟨y, hy, h⟩; exact ⟨(a, ⟨y, hy⟩), h, rfl⟩
    · rintro ⟨⟨b, y, hy⟩, h, rfl⟩; exact ⟨y, hy, h⟩
  rw [this]
  exact isClosedMap_fst_of_compactSpace _
    (hP.preimage (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))

lemma cont_col (k j : Fin n) :
    Continuous fun p : (Fin n → Fin n → ℝ) × (Fin n → ℝ) => p.2 k * skw p.1 k j :=
  ((continuous_apply k).comp continuous_snd).mul ((cont_skw k j).comp continuous_fst)

/-- Some optimal strategy of `skw A` avoids `i`. -/
def F (i : Fin n) : Set (Fin n → Fin n → ℝ) :=
  {A | ∃ x ∈ stdSimplex ℝ (Fin n), x i = 0 ∧ ∀ j, 0 ≤ ∑ k, x k * skw A k j}

lemma isClosed_F (i : Fin n) : IsClosed (F i) := by
  refine isClosed_ex (isCompact_stdSimplex ℝ (Fin n)) _ ?_
  simp only [Set.ofPred_and, Set.ofPred_forall]
  exact (isClosed_eq ((continuous_apply i).comp continuous_snd) continuous_const).inter
    (isClosed_iInter fun j => isClosed_le continuous_const
      (continuous_finsetSum _ fun k _ => cont_col k j))

/-- A normalized vector in the kernel of a column-submatrix with one extra row. -/
def B (L : Finset (Fin n)) (i m : Fin n) : Set (Fin n → Fin n → ℝ) :=
  {A | ∃ u ∈ Set.univ.pi fun _ : Fin n => Set.Icc (-1 : ℝ) 1, u m = 1 ∧ (∀ k ∉ L, u k = 0) ∧
    ∀ j ∈ insert i L, ∑ k, u k * skw A k j = 0}

lemma isClosed_B (L : Finset (Fin n)) (i m : Fin n) : IsClosed (B L i m) := by
  refine isClosed_ex (isCompact_univ_pi fun _ => isCompact_Icc) _ ?_
  simp only [Set.ofPred_and, Set.ofPred_forall]
  exact (isClosed_eq ((continuous_apply m).comp continuous_snd) continuous_const).inter
    ((isClosed_iInter fun k => isClosed_iInter fun _ =>
      isClosed_eq ((continuous_apply k).comp continuous_snd) continuous_const).inter
    (isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_eq (continuous_finsetSum _ fun k _ => cont_col k j) continuous_const))

lemma normalize {A : Fin n → Fin n → ℝ} {L : Finset (Fin n)} {i : Fin n} {u : Fin n → ℝ}
    (hu : u ≠ 0) (hL : ∀ k ∉ L, u k = 0) (hS : ∀ j ∈ insert i L, ∑ k, u k * skw A k j = 0) :
    ∃ m ∈ L, A ∈ B L i m := by
  obtain ⟨k0, hk0⟩ : ∃ k, u k ≠ 0 := by
    by_contra h; push Not at h; exact hu (funext h)
  obtain ⟨m, -, hm⟩ := Finset.exists_max_image univ (fun k => |u k|) ⟨k0, mem_univ _⟩
  have hum : u m ≠ 0 := fun h0 => by
    have := hm k0 (mem_univ _); rw [h0, abs_zero] at this
    exact hk0 (abs_nonpos_iff.mp this)
  refine ⟨m, by by_contra h; exact hum (hL m h), fun k => u k / u m, fun k _ => ?_,
    div_self hum, fun k hk => by show u k / u m = 0; rw [hL k hk, zero_div], fun j hj => ?_⟩
  · rw [Set.mem_Icc, ← abs_le, abs_div]
    exact div_le_one_of_le₀ (hm k (mem_univ _)) (abs_nonneg _)
  · simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, hS j hj, zero_div]

lemma gen_of {A : Fin n → Fin n → ℝ} (h : ∀ L i m, i ∉ L → m ∈ L → A ∉ B L i m) : Gen A := by
  intro L i hi u hL hS
  by_contra hu
  obtain ⟨m, hm, hB⟩ := normalize hu hL hS
  exact h L i m hi hm hB

/-! Fubini along one coordinate. -/

lemma pi_null {ι α : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace α] [Inhabited α]
    (μ : ι → Measure α) [∀ i, SigmaFinite (μ i)] (E : Set (ι → α)) (hE : MeasurableSet E)
    (q : ι) (h : ∀ x : ι → α, μ q {a | Function.update x q a ∈ E} = 0) :
    Measure.pi μ E = 0 := by
  rw [← lintegral_indicator_one hE, lintegral_eq_lmarginal_univ (fun _ => default)]
  have hu : (univ : Finset ι) = univ.erase q ∪ {q} := by
    rw [Finset.union_comm, ← Finset.insert_eq, Finset.insert_erase (mem_univ q)]
  rw [hu, lmarginal_union μ _ (measurable_one.indicator hE)
    (Finset.disjoint_singleton_right.2 (Finset.notMem_erase q _))]
  have h0 : (∫⋯∫⁻_{q}, E.indicator 1 ∂μ) = 0 := by
    funext x
    rw [lmarginal_singleton]
    show ∫⁻ a, E.indicator 1 (Function.update x q a) ∂μ q = 0
    have : (fun a => E.indicator (1 : (ι → α) → ENNReal) (Function.update x q a)) =
        (Function.update x q ⁻¹' E).indicator 1 := by
      funext a
      by_cases ha : Function.update x q a ∈ E
      · simp [Set.indicator_of_mem, ha]
      · simp [Set.indicator_of_notMem, ha]
    rw [this, lintegral_indicator_one (hE.preimage (measurable_update x))]
    exact h x
  rw [h0]
  simp [lmarginal]

def upd (A : Fin n → Fin n → ℝ) (r q : Fin n) (a : ℝ) : Fin n → Fin n → ℝ :=
  Function.update A r (Function.update (A r) q a)

lemma null_of_sections (ν : Measure ℝ) [IsProbabilityMeasure ν] [NullSingletonClass ν]
    (E : Set (Fin n → Fin n → ℝ)) (hE : MeasurableSet E) (r q : Fin n)
    (h : ∀ A a1 a2, upd A r q a1 ∈ E → upd A r q a2 ∈ E → a1 = a2) :
    Measure.pi (fun _ => Measure.pi fun _ => ν) E = 0 := by
  refine pi_null _ E hE r fun A => ?_
  refine pi_null _ _ (hE.preimage (measurable_update A)) q fun row => ?_
  refine Set.Subsingleton.measure_zero (fun a1 ha1 a2 ha2 => ?_) ν
  exact h (Function.update A r row) a1 a2 (by simpa [upd] using ha1) (by simpa [upd] using ha2)

lemma upd_apply (A : Fin n → Fin n → ℝ) (r q : Fin n) (a : ℝ) (x y : Fin n) :
    upd A r q a x y = if x = r ∧ y = q then a else A x y := by
  unfold upd
  by_cases hx : x = r
  · subst hx; by_cases hy : y = q
    · subst hy; simp
    · simp [hy]
  · simp [hx]

/-- The bad sets are null, by induction on the size of `L`. -/
lemma B_null (ν : Measure ℝ) [IsProbabilityMeasure ν] [NullSingletonClass ν] :
    ∀ (L : Finset (Fin n)) (i m : Fin n), i ∉ L → m ∈ L →
      Measure.pi (fun _ => Measure.pi fun _ => ν) (B L i m) = 0 := by
  intro L
  induction L using Finset.strongInduction with
  | H L ih =>
  intro i m hi hm
  set μ := Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin n => ν
  set R := ⋃ j ∈ (L : Set (Fin n)), ⋃ m' ∈ ((L.erase j : Finset (Fin n)) : Set (Fin n)),
    B (L.erase j) j m'
  have hR : μ R = 0 :=
    (measure_biUnion_null_iff L.countable_toSet).2 fun j hj =>
      (measure_biUnion_null_iff (L.erase j).countable_toSet).2 fun m' hm' =>
        ih _ (Finset.erase_ssubset hj) j m' (Finset.notMem_erase j L) hm'
  have hRm : MeasurableSet R :=
    MeasurableSet.biUnion L.countable_toSet fun j _ =>
      MeasurableSet.biUnion (L.erase j).countable_toSet fun m' _ =>
        (isClosed_B _ _ _).measurableSet
  rw [← measure_sdiff_null hR]
  have hmi : m ≠ i := fun h => hi (h ▸ hm)
  -- the coordinate carrying the entry in row `m`, column `i`
  obtain ⟨r, q, h1, h2, h3⟩ : ∃ r q : Fin n,
      (∀ A a k j, k ≠ i → j ≠ i → skw (upd A r q a) k j = skw A k j) ∧
      (∀ A a k, k ≠ m → skw (upd A r q a) k i = skw A k i) ∧
      (∀ A a1 a2, skw (upd A r q a1) m i = skw (upd A r q a2) m i → a1 = a2) := by
    rcases lt_or_gt_of_ne hmi with hlt | hlt
    · refine ⟨m, i, fun A a k j hk hj => ?_, fun A a k hk => ?_, fun A a1 a2 h => ?_⟩
      · simp only [skw, upd_apply]; split_ifs <;> simp_all
      · simp only [skw, upd_apply]; split_ifs <;> simp_all
      · simpa [skw, upd_apply, hlt] using h
    · refine ⟨i, m, fun A a k j hk hj => ?_, fun A a k hk => ?_, fun A a1 a2 h => ?_⟩
      · simp only [skw, upd_apply]; split_ifs <;> simp_all
      · simp only [skw, upd_apply]; split_ifs <;> simp_all
      · simpa [skw, upd_apply, hlt, not_lt.2 hlt.le] using h
  refine null_of_sections ν _ ((isClosed_B L i m).measurableSet.diff hRm) r q ?_
  rintro A a1 a2 ⟨⟨u1, -, hu1m, hu1L, hu1S⟩, hR1⟩ ⟨⟨u2, -, hu2m, hu2L, hu2S⟩, -⟩
  -- the two kernel vectors agree
  have hsame : ∀ j ∈ L, ∑ k, u2 k * skw (upd A r q a1) k j =
      ∑ k, u2 k * skw (upd A r q a2) k j := fun j hj =>
    Finset.sum_congr rfl fun k _ => by
      by_cases hk : k ∈ L
      · rw [h1 A a1 k j (fun h => hi (h ▸ hk)) (fun h => hi (h ▸ hj)),
          h1 A a2 k j (fun h => hi (h ▸ hk)) (fun h => hi (h ▸ hj))]
      · rw [hu2L k hk, zero_mul, zero_mul]
  have hw : u1 - u2 = 0 := by
    by_contra hw
    have hins : insert m (L.erase m) = L := Finset.insert_erase hm
    obtain ⟨m', hm', hB⟩ := normalize (L := L.erase m) (i := m) (A := upd A r q a1) hw
      (fun k hk => by
        by_cases hkm : k = m
        · subst hkm; simp [hu1m, hu2m]
        · have : k ∉ L := fun h => hk (Finset.mem_erase.2 ⟨hkm, h⟩)
          simp [hu1L k this, hu2L k this])
      (fun j hj => by
        rw [hins] at hj
        simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
        rw [hsame j hj, hu1S j (Finset.mem_insert_of_mem hj),
          hu2S j (Finset.mem_insert_of_mem hj), sub_zero])
    exact hR1 (Set.mem_biUnion hm (Set.mem_biUnion hm' hB))
  have hu : u1 = u2 := sub_eq_zero.1 hw
  subst hu
  have e1 := hu1S i (Finset.mem_insert_self i L)
  have e2 := hu2S i (Finset.mem_insert_self i L)
  have : ∑ k, u1 k * (skw (upd A r q a1) k i - skw (upd A r q a2) k i) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, e1, e2, sub_zero]
  rw [Finset.sum_eq_single m (fun k _ hk => by rw [h2 A a1 k hk, h2 A a2 k hk, sub_self,
    mul_zero]) (by simp), hu1m, one_mul, sub_eq_zero] at this
  exact h3 A a1 a2 this

lemma gen_ae (ν : Measure ℝ) [IsProbabilityMeasure ν] [NullSingletonClass ν] :
    ∀ᵐ A ∂(Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin n => ν), Gen A := by
  have h : ∀ L i m, ∀ᵐ A ∂(Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin n => ν),
      i ∉ L → m ∈ L → A ∉ B L i m := fun L i m => by
    by_cases hc : i ∉ L ∧ m ∈ L
    · filter_upwards [measure_eq_zero_iff_ae_notMem.1 (B_null ν L i m hc.1 hc.2)] with A hA _ _
      exact hA
    · exact Filter.Eventually.of_forall fun A h1 h2 => absurd ⟨h1, h2⟩ hc
  filter_upwards [ae_all_iff.2 fun L => ae_all_iff.2 fun i => ae_all_iff.2 fun m => h L i m]
    with A hA
  exact gen_of fun L i m h1 h2 => hA L i m h1 h2

lemma flp_pres (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hneg : MeasurePreserving (fun t : ℝ => -t) ν ν) (i : Fin n) :
    MeasurePreserving (flp i) (Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin n => ν)
      (Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin n => ν) := by
  have hc : ∀ a b : Fin n, MeasurePreserving (fun t : ℝ => dd i a * dd i b * t) ν ν := by
    intro a b
    unfold dd
    split_ifs
    · convert MeasurePreserving.id ν using 1; funext t; simp
    · convert hneg using 1; funext t; simp
    · convert hneg using 1; funext t; simp
    · convert MeasurePreserving.id ν using 1; funext t; simp
  exact measurePreserving_pi _ _ fun a => measurePreserving_pi _ _ fun b => hc a b

/-- The main computation, for any symmetric atomless law of the entries. -/
lemma key (hn : 2 ≤ n) (ν : Measure ℝ) [IsProbabilityMeasure ν] [NullSingletonClass ν]
    (hneg : MeasurePreserving (fun t : ℝ => -t) ν ν) (opt : (Fin n → Fin n → ℝ) → Fin n → ℝ)
    (hopt : ∀ A, (∀ k, 0 ≤ opt (skw A) k) ∧ ∑ k, opt (skw A) k = 1 ∧
      ∀ j, 0 ≤ ∑ k, opt (skw A) k * skw A k j) :
    ∫⁻ A, ((univ.filter fun i => opt (skw A) i ≠ 0).card : ENNReal)
      ∂(Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin n => ν) = (n : ENNReal) / 2 := by
  set μ := Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin n => ν
  have hn0 : 0 < n := by omega
  have hG := gen_ae (n := n) ν
  have hF : ∀ i, MeasurableSet (F i : Set (Fin n → Fin n → ℝ)) :=
    fun i => (isClosed_F i).measurableSet
  -- on generic matrices, `i` is in the support iff no optimal strategy avoids `i`
  have hsupp : ∀ A, Gen A → ∀ i, opt (skw A) i ≠ 0 ↔ A ∉ F i := by
    intro A hA i
    obtain ⟨o0, o1, oS⟩ := hopt A
    constructor
    · rintro h ⟨x, ⟨hx0, hx1⟩, hxi, hxS⟩
      exact h (uniq hA o0 o1 oS hx0 hx1 hxS ▸ hxi)
    · intro h h0
      exact h ⟨_, ⟨o0, o1⟩, h0, oS⟩
  have hcard : (fun A => ((univ.filter fun i => opt (skw A) i ≠ 0).card : ENNReal)) =ᵐ[μ]
      fun A => ∑ i, (F i)ᶜ.indicator 1 A := by
    filter_upwards [hG] with A hA
    rw [Finset.natCast_card_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : A ∈ F i
    · rw [Set.indicator_of_notMem (by simpa using h), if_neg (fun h' => (hsupp A hA i).1 h' h)]
    · rw [Set.indicator_of_mem (by simpa using h), if_pos ((hsupp A hA i).2 h), Pi.one_apply]
  have hhalf : ∀ i, μ (F i)ᶜ = 1 / 2 := by
    intro i
    have hpre : μ (flp i ⁻¹' F i) = μ (F i) :=
      (flp_pres ν hneg i).measure_preimage (hF i).nullMeasurableSet
    have hae : (flp i ⁻¹' F i : Set (Fin n → Fin n → ℝ)) =ᵐ[μ]
        ((F i)ᶜ : Set (Fin n → Fin n → ℝ)) := by
      refine Filter.eventuallyEq_set.2 ?_
      filter_upwards [hG] with A hA
      simp only [Set.mem_preimage, Set.mem_compl_iff]
      constructor
      · rintro ⟨x', ⟨hx'0, hx'1⟩, hx'i, hx'S⟩ ⟨x, ⟨hx0, hx1⟩, hxi, hxS⟩
        exact neither hA hx0 hx1 hxi hxS hx'0 hx'1 hx'i hx'S
      · intro hA'
        obtain ⟨x', hx'0, hx'1, hx'S⟩ := exists_opt hn0 (flp i A)
        by_cases hx'i : x' i = 0
        · exact ⟨x', ⟨hx'0, hx'1⟩, hx'i, hx'S⟩
        · obtain ⟨y, hy0, hy1, hyS⟩ := exists_opt hn0 A
          have hyi : y i ≠ 0 := fun h => hA' ⟨y, ⟨hy0, hy1⟩, h, hyS⟩
          exact (both hn hA hy0 (lt_of_le_of_ne (hy0 i) (Ne.symm hyi)) hyS hx'0
            (lt_of_le_of_ne (hx'0 i) (Ne.symm hx'i)) hx'S).elim
    have hc : μ (F i)ᶜ = μ (F i) := by rw [← measure_congr hae, hpre]
    have := measure_add_measure_compl (μ := μ) (hF i)
    rw [measure_univ, ← hc] at this
    rw [ENNReal.eq_div_iff two_ne_zero ENNReal.ofNat_ne_top, two_mul, this]
  rw [lintegral_congr_ae hcard, lintegral_finsetSum _ fun i _ =>
    (measurable_one.indicator (hF i).compl)]
  simp_rw [lintegral_indicator_one (hF _).compl, hhalf]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div]

lemma negPres : MeasurePreserving (fun t : ℝ => -t)
    (ProbabilityTheory.cond (volume : Measure ℝ) (Set.Icc (-1) 1))
    (ProbabilityTheory.cond (volume : Measure ℝ) (Set.Icc (-1) 1)) := by
  refine ⟨measurable_neg, ?_⟩
  ext s hs
  rw [Measure.map_apply measurable_neg hs, ProbabilityTheory.cond_apply measurableSet_Icc,
    ProbabilityTheory.cond_apply measurableSet_Icc]
  congr 1
  have : Set.Icc (-1 : ℝ) 1 ∩ (fun t => -t) ⁻¹' s = Neg.neg ⁻¹' (Set.Icc (-1) 1 ∩ s) := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_preimage]
    constructor <;> rintro ⟨⟨h1, h2⟩, h3⟩ <;> exact ⟨⟨by linarith, by linarith⟩, h3⟩
  rw [this, Measure.measure_preimage_neg]

end OMA.Mo400861H1Flip

open MeasureTheory OMA.Mo400861H1Flip in
theorem OMA.solution : OMA.R_mo_400861_R1.H1 := by
  intro n hn opt hopt
  haveI : IsProbabilityMeasure (ProbabilityTheory.cond (volume : Measure ℝ) (Set.Icc (-1) 1)) :=
    ProbabilityTheory.cond_isProbabilityMeasure_of_finite (by simp) (by simp)
  haveI : NullSingletonClass (ProbabilityTheory.cond (volume : Measure ℝ) (Set.Icc (-1) 1)) :=
    ⟨fun a => by
      rw [ProbabilityTheory.cond_apply measurableSet_Icc]
      simp [measure_mono_null Set.inter_subset_right (measure_singleton a)]⟩
  exact key hn _ negPres opt (opt_opt (by omega) opt hopt)
