import FormalConjectures.ErdosProblems.«789»
import Mathlib.Combinatorics.Pigeonhole

/-!
# A dense-interval reduction for Erdős Problem 789

Credit: @bigdegenenergy.
-/

namespace OMA.R_Erdos789_erdos_789_variants_sq_isBigO_R2

open Filter Erdos789
open scoped Asymptotics Finset

/-- The dense case, with the explicit size requirement `4 * k^2`. -/
def H1 : Prop :=
  ∀ (A : Finset ℤ) (k : ℕ), (∀ x ∈ A, 0 < x) → 4 * k * k ≤ #A →
    (∃ M : ℤ, 0 < M ∧ #A ≤ 2 * #(A.filter fun x ↦ M ≤ x ∧ x ≤ 2 * M)) →
    ∃ B : Finset ℤ, B ⊆ A ∧ k ≤ #B ∧
      (∀ᵉ (T ⊆ B) (S ⊆ B), S.Nonempty → T.Nonempty →
        ∑ a ∈ T, a = ∑ b ∈ S, b → #T = #S)

/-- The open remainder: one uniform quadratic size requirement for all dispersed positive sets. -/
def H2 : Prop :=
  ∃ C : ℕ, 0 < C ∧ ∀ (A : Finset ℤ) (k : ℕ), (∀ x ∈ A, 0 < x) → C * k * k ≤ #A →
    (∀ M : ℤ, 0 < M → 2 * #(A.filter fun x ↦ M ≤ x ∧ x ≤ 2 * M) < #A) →
    ∃ B : Finset ℤ, B ⊆ A ∧ k ≤ #B ∧
      (∀ᵉ (T ⊆ B) (S ⊆ B), S.Nonempty → T.Nonempty →
        ∑ a ∈ T, a = ∑ b ∈ S, b → #T = #S)

/-- For a bucket of scaled width `M` and lower endpoint at least `k*M`,
the scaled sum ranges of successive cardinalities up to `k` are disjoint. -/
lemma bucket_sum_lt {B T S : Finset ℤ} {k : ℕ} {M L : ℤ}
    (hM : 0 < M) (hL : (k : ℤ) * M ≤ L) (hB : #B ≤ k)
    (hx : ∀ x ∈ B, L ≤ (k : ℤ) * x ∧ (k : ℤ) * x ≤ L + M)
    (hT : T ⊆ B) (hS : S ⊆ B) (hlt : #T < #S) :
    (k : ℤ) * (∑ x ∈ T, x) < (k : ℤ) * (∑ x ∈ S, x) := by
  have ht : (k : ℤ) * (∑ x ∈ T, x) ≤ (#T : ℤ) * (L + M) := by
    rw [Finset.mul_sum, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun x hxT ↦ (hx x (hT hxT)).2
  have hs : (#S : ℤ) * L ≤ (k : ℤ) * (∑ x ∈ S, x) := by
    rw [Finset.mul_sum, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun x hxS ↦ (hx x (hS hxS)).1
  have hsK := (Finset.card_le_card hS).trans hB
  have htk : (#T : ℤ) < k := by exact_mod_cast hlt.trans_le hsK
  have hts : (#T : ℤ) + 1 ≤ #S := by exact_mod_cast hlt
  have hL0 : 0 ≤ L := (mul_nonneg (by positivity) hM.le).trans hL
  have hgap := mul_lt_mul_of_pos_right htk hM
  have hs' := mul_le_mul_of_nonneg_right hts hL0
  nlinarith only [ht, hs, hgap, hL, hs']

/-- Partition `[M,2M]` by the integer quotient of `k * (x-M)` by `M`.
There are at most `k+1` buckets, including the right endpoint. -/
theorem dense_case : H1 := by
  classical
  intro A k _ hA hd
  by_cases hk : k = 0
  · refine ⟨∅, Finset.empty_subset _, by simp [hk], ?_⟩
    intro T hT S hS hn
    obtain ⟨x, hx⟩ := hn
    exact (Finset.notMem_empty x (hS hx)).elim
  obtain ⟨M, hM, hhalf⟩ := hd
  let I := A.filter fun x ↦ M ≤ x ∧ x ≤ 2 * M
  let f : ℤ → ℤ := fun x ↦ ((k : ℤ) * (x - M)) / M
  have hf : ∀ x ∈ I, f x ∈ Finset.Icc (0 : ℤ) k := by
    intro x hx
    obtain ⟨_, hxmin, hxmax⟩ := Finset.mem_filter.mp hx
    have h0 := mul_nonneg (show (0 : ℤ) ≤ k by positivity) (sub_nonneg.mpr hxmin)
    have h1 := mul_le_mul_of_nonneg_left (show x - M ≤ M by omega)
      (show (0 : ℤ) ≤ k by positivity)
    apply Finset.mem_Icc.mpr
    constructor
    · exact Int.ediv_nonneg h0 hM.le
    · change (k * (x - M) : ℤ) / M ≤ k
      apply Int.lt_add_one_iff.mp
      apply (Int.ediv_lt_iff_lt_mul hM).mpr
      nlinarith only [h1, hM]
  have hcard : #(Finset.Icc (0 : ℤ) k) = k + 1 := by simp [Int.card_Icc]
  have hcapacity : #(Finset.Icc (0 : ℤ) k) * k ≤ #I := by
    rw [hcard]
    have hkk : k ≤ k * k := by
      simpa using Nat.mul_le_mul_right k (show 1 ≤ k by omega)
    change #A ≤ 2 * #I at hhalf
    nlinarith only [hkk, hA, hhalf]
  obtain ⟨j, hj, hjcard⟩ := Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to hf
    (show (Finset.Icc (0 : ℤ) k).Nonempty from ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, by positivity⟩⟩)
    hcapacity
  obtain ⟨B, hB, hBk⟩ := Finset.exists_subset_card_eq hjcard
  refine ⟨B, fun x hx ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp (hB hx)).1).1,
    hBk.ge, ?_⟩
  let L : ℤ := (k + j) * M
  have hj0 := (Finset.mem_Icc.mp hj).1
  have hL : (k : ℤ) * M ≤ L := by dsimp [L]; nlinarith only [mul_nonneg hj0 hM.le]
  have hbounds : ∀ x ∈ B, L ≤ (k : ℤ) * x ∧ (k : ℤ) * x ≤ L + M := by
    intro x hx
    have he : ((k : ℤ) * (x - M)) / M = j := (Finset.mem_filter.mp (hB hx)).2
    have hlow := (Int.le_ediv_iff_mul_le hM).mp he.ge
    have hhigh := (Int.ediv_lt_iff_lt_mul hM).mp (show ((k : ℤ) * (x - M)) / M < j + 1 by omega)
    dsimp [L]
    constructor <;> nlinarith only [hlow, hhigh]
  intro T hT S hS _ _ he
  rcases lt_trichotomy #T #S with h | h | h
  · simpa only [he, lt_self_iff_false] using bucket_sum_lt hM hL hBk.le hbounds hT hS h
  · exact h
  · have hh := bucket_sum_lt hM hL hBk.le hbounds hS hT h
    rw [he] at hh
    exact (lt_irrefl _ hh).elim

private lemma separating_of_positive {C n k : ℕ} (hn : 2 * C * k * k + 1 ≤ n)
    (hp : ∀ A : Finset ℤ, (∀ x ∈ A, 0 < x) → C * k * k ≤ #A →
      ∃ B : Finset ℤ, B ⊆ A ∧ k ≤ #B ∧
        (∀ᵉ (T ⊆ B) (S ⊆ B), S.Nonempty → T.Nonempty →
          ∑ a ∈ T, a = ∑ b ∈ S, b → #T = #S)) :
    IsSubsetSumSeparatingCard n k := by
  classical
  intro A hA
  let P := (A.erase 0).filter fun x ↦ 0 < x
  let N := (A.erase 0).filter fun x ↦ ¬ 0 < x
  have hsplit : #P + #N = #(A.erase 0) := Finset.card_filter_add_card_filter_not _
  have herase : n ≤ #(A.erase 0) + 1 := by
    rw [Finset.card_erase_eq_ite, hA]
    split <;> omega
  by_cases hpbig : C * k * k ≤ #P
  · obtain ⟨B, hBP, hBc, hsep⟩ := hp P (fun x hx ↦ (Finset.mem_filter.mp hx).2) hpbig
    exact ⟨B, fun x hx ↦ Finset.mem_of_mem_erase (Finset.mem_filter.mp (hBP hx)).1, hBc, hsep⟩
  · have hNbig : C * k * k ≤ #N := by
      have hm : 2 * C * k * k = 2 * (C * k * k) := by ring
      omega
    let e : ℤ ↪ ℤ := ⟨fun x ↦ -x, fun x y h ↦ neg_injective h⟩
    have emap (U : Finset ℤ) : (U.map e).map e = U := by
      rw [Finset.map_map]
      have he : e.trans e = Function.Embedding.refl ℤ := by
        ext x
        change -(-x) = x
        exact neg_neg x
      rw [he, Finset.map_refl]
    have hNpos : ∀ x ∈ N.map e, 0 < x := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨hye, hyn⟩ := Finset.mem_filter.mp hy
      have hy0 := (Finset.mem_erase.mp hye).1
      change 0 < -y
      omega
    obtain ⟨B, hBN, hBc, hsep⟩ := hp (N.map e) hNpos (by simpa using hNbig)
    have hBsub : B.map e ⊆ N := by
      have hh : B.map e ⊆ (N.map e).map e := Finset.map_subset_map.mpr hBN
      rwa [emap] at hh
    refine ⟨B.map e, fun x hx ↦ Finset.mem_of_mem_erase (Finset.mem_filter.mp (hBsub hx)).1,
      by simpa using hBc, ?_⟩
    intro T hT S hS hSn hTn hsum
    have hmap (U : Finset ℤ) : ∑ x ∈ U.map e, x = -(∑ x ∈ U, x) := by
      rw [Finset.sum_map, ← Finset.sum_neg_distrib]
      rfl
    have hT' : T.map e ⊆ B := by
      have hh : T.map e ⊆ (B.map e).map e := Finset.map_subset_map.mpr hT
      rwa [emap] at hh
    have hS' : S.map e ⊆ B := by
      have hh : S.map e ⊆ (B.map e).map e := Finset.map_subset_map.mpr hS
      rwa [emap] at hh
    have hh := hsep (T.map e) hT' (S.map e) hS' hSn.map hTn.map
      (by rw [hmap, hmap, hsum])
    simpa using hh

private lemma le_threshold {n k : ℕ} (hk : IsSubsetSumSeparatingCard n k) :
    k ≤ subsetSumThreshold n := by
  apply le_csSup _ (show k ∈ {m | IsSubsetSumSeparatingCard n m} from hk)
  refine ⟨n, ?_⟩
  intro m hm
  obtain ⟨A, hA⟩ := Infinite.exists_subset_card_eq ℤ n
  obtain ⟨B, hBA, hmB, _⟩ := (show IsSubsetSumSeparatingCard n m from hm) A hA
  exact hmB.trans ((Finset.card_le_card hBA).trans_eq hA)

/-- Use the larger quadratic size requirement, then retain a majority sign among
nonzero entries. The threshold is at least `k` once `n ≥ 2*C*k*k+1`. -/
theorem main : H1 → H2 → type_of% @Erdos789.erdos_789.variants.sq_isBigO := by
  classical
  intro h1 h2
  obtain ⟨D, hD, h2⟩ := h2
  let C := max 4 D
  have hsep (n k : ℕ) (hn : 2 * C * k * k + 1 ≤ n) : k ≤ subsetSumThreshold n := by
    apply le_threshold (separating_of_positive hn ?_)
    intro A hpos hsize
    by_cases hd : ∃ M : ℤ, 0 < M ∧ #A ≤ 2 * #(A.filter fun x ↦ M ≤ x ∧ x ≤ 2 * M)
    · exact h1 A k hpos ((Nat.mul_le_mul_right k (Nat.mul_le_mul_right k
        (le_max_left 4 D))).trans hsize) hd
    · apply h2 A k hpos ((Nat.mul_le_mul_right k (Nat.mul_le_mul_right k
        (le_max_right 4 D))).trans hsize)
      intro M hM
      exact lt_of_not_ge fun hh ↦ hd ⟨M, hM, hh⟩
  refine Asymptotics.isBigO_iff.mpr ⟨2 * Real.sqrt (2 * (C : ℝ)), ?_⟩
  filter_upwards [eventually_ge_atTop (2 * C + 1)] with n hn
  let h := subsetSumThreshold n
  have hpos : 1 ≤ h := hsep n 1 (by simpa using hn)
  have hn' : n ≤ 2 * C * (h + 1) * (h + 1) := by
    by_contra! hb
    have hh := hsep n (h + 1) hb
    change h + 1 ≤ h at hh
    omega
  have hnR : (n : ℝ) ≤ (2 * (C : ℝ)) * ((h : ℝ) + 1)^2 := by
    exact_mod_cast (show n ≤ 2 * C * (h + 1)^2 by simpa [pow_two, Nat.mul_assoc] using hn')
  change ‖Real.sqrt n‖ ≤ 2 * Real.sqrt (2 * (C : ℝ)) * ‖(h : ℝ)‖
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (h : ℝ))]
  calc
    Real.sqrt n ≤ Real.sqrt ((2 * (C : ℝ)) * ((h : ℝ) + 1)^2) := Real.sqrt_le_sqrt hnR
    _ = Real.sqrt (2 * (C : ℝ)) * ((h : ℝ) + 1) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    _ ≤ 2 * Real.sqrt (2 * (C : ℝ)) * (h : ℝ) := by
      have hh : (1 : ℝ) ≤ h := by exact_mod_cast hpos
      nlinarith only [mul_nonneg (Real.sqrt_nonneg (2 * (C : ℝ))) (sub_nonneg.mpr hh)]

end OMA.R_Erdos789_erdos_789_variants_sq_isBigO_R2
