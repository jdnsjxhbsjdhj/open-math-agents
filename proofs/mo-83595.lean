import OMAStatements.S_mo_83595
import Mathlib

open Filter
open OMA.S_mo_83595 (residueCount)

-- Credit: @marcusbuffett (#76132), fedja (two subsets) and Noam D. Elkies (parity case).
-- Source: https://mathoverflow.net/questions/83595

theorem OMA.solution : type_of% @OMA.S_mo_83595.main := by
  classical
  intro C _ N₀
  -- For N = 2^k, a k² by k² table of counts fits in fewer than N bits for large k.
  have growth := tendsto_pow_const_div_const_pow_of_one_lt 6
    (show (1 : ℝ) < 2 by norm_num)
  have large : ∀ᶠ k : ℕ in atTop, C * Real.log 2 ≤ (k : ℝ) :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop _)
  obtain ⟨k, hratio, hC, hk⟩ :=
    ((growth.eventually (gt_mem_nhds zero_lt_one)).and
      (large.and (eventually_ge_atTop (max N₀ 2)))).exists
  obtain ⟨hkN, hk₂⟩ := max_le_iff.mp hk
  let N : ℕ := 2 ^ k
  let K := k ^ 2
  have hN : 0 < N := by dsimp [N]; positivity
  have hexp : (k + 1) * (K * K) < N := calc
    _ ≤ k ^ 2 * (K * K) := Nat.mul_le_mul_right _ (by nlinarith [Nat.mul_le_mul_right k hk₂])
    _ = k ^ 6 := by dsimp [K]; ring
    _ < N := by
      dsimp [N]
      exact_mod_cast (div_lt_one (show (0 : ℝ) < 2 ^ k by positivity)).mp hratio
  have hcard : (N + 1) ^ (K * K) < 2 ^ N := calc
    _ ≤ (2 ^ (k + 1)) ^ (K * K) := by
      apply Nat.pow_le_pow_left
      rw [pow_succ]
      change N + 1 ≤ N * 2
      omega
    _ = 2 ^ ((k + 1) * (K * K)) := (pow_mul (2 : ℕ) (k + 1) (K * K)).symm
    _ < _ := Nat.pow_lt_pow_right (by decide) hexp
  have hlog : C * Real.log (N : ℝ) ≤ K := by
    simp only [N, K, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    rw [pow_two, mul_left_comm]
    exact mul_le_mul_of_nonneg_left hC (Nat.cast_nonneg _)
  let counts (S : Finset (Fin N)) (r : Fin K × Fin K) : Fin (N + 1) :=
    ⟨residueCount S r.1.val r.2.val, Nat.lt_succ_iff.mpr
      (by simpa [residueCount] using (Finset.card_le_univ
        (S.filter (fun i => (i.val + 1) % r.1.val = r.2.val))))⟩
  obtain ⟨S, T, hne, hST⟩ := Fintype.exists_ne_map_eq_of_card_lt counts
    (by simpa [Fintype.card_finset, Fintype.card_prod] using hcard)
  have hd : Disjoint (S \ T) (T \ S) := disjoint_sdiff_sdiff
  refine ⟨N, hkN.trans (show k < N from Nat.lt_two_pow_self).le, hN, S \ T, T \ S,
    hd, Finset.symmDiff_nonempty.mpr hne, ?_⟩
  intro p hp hp' a
  have hpK : p < K := by exact_mod_cast hp'.trans_le hlog
  have hcounts : residueCount S p a = residueCount T p a := by
    by_cases ha : a < K
    · exact congrArg Fin.val (congrFun hST (⟨p, hpK⟩, ⟨a, ha⟩))
    · have hbad (i : Fin N) : (i.val + 1) % p ≠ a := by
        exact ne_of_lt ((Nat.mod_lt _ hp).trans_le (hpK.le.trans (le_of_not_gt ha)))
      simp [residueCount, hbad]
  -- Remove the common elements in each residue class.
  have diff (U V : Finset (Fin N)) (P : Fin N → Prop) [DecidablePred P] :
      (U \ V).filter P = U.filter P \ V.filter P := by
    ext i
    simp
    tauto
  have heq : residueCount (S \ T) p a = residueCount (T \ S) p a := by
    unfold residueCount
    rw [diff, diff, Finset.card_sdiff_eq_card_sdiff_iff]
    exact hcounts
  refine ⟨heq, residueCount (S \ T) p a, ?_⟩
  unfold residueCount at heq ⊢
  rw [Finset.filter_union, Finset.card_union_of_disjoint
    (hd.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)), ← heq]
