import OMAStatements.S_mo_273860
import Mathlib

/-!
# Proof of MathOverflow 273860: Möbius-sieved Dirichlet series and Fourier multisection identities

1. **Möbius-sieved Dirichlet series**: since `|μ(k)| ≤ 1`, the family
   `(k, n) ↦ μ(k) · LSeries.term a s (n * k)` is absolutely summable. Grouped along the fibers
   `n * k = m` (`HasSum.tsum_fiberwise`), the fiber over `m` sums to
   `(∑_{k ∣ m} μ(k)) · LSeries.term a s m`, which is `a 1` for `m = 1` and `0` otherwise
   (`μ * ζ = 1`; the fiber over `0` vanishes as `LSeries.term a s 0 = 0`). Summing over `n` first
   (`HasSum.prod_fiberwise`) gives the series `∑_k μ(k) F_k`, whose partial sums over `Icc 1 N`
   are those over `range (N + 1)` because `μ(0) = 0`.
2. **Fourier multisection**: with `ζ = exp(2πi/k)` a primitive `k`-th root of unity,
   `k⁻¹ ∑_{b<k} a_j e(j(z + b/k)) = [k ∣ j] a_j e(jz)` by the geometric sum. Commuting the finite
   sum with the absolutely convergent series and reindexing the multiples of `k` along the
   injection `n ↦ (n + 1) k - 1` yields the identity.
-/

namespace OMA.P_mo_273860

open Complex in
private lemma inner_sum (a : ℕ → ℂ) (z : ℂ) (k j : ℕ) (hk : 0 < k) :
    (k : ℂ)⁻¹ * ∑ b ∈ Finset.range k, a j * exp (2 * Real.pi * I * j * (z + b / k)) =
      if k ∣ j then a j * exp (2 * Real.pi * I * j * z) else 0 := by
  have hζ := Complex.isPrimitiveRoot_exp k hk.ne'
  have h (b : ℕ) : a j * exp (2 * Real.pi * I * j * (z + b / k)) =
      (exp (2 * Real.pi * I / k) ^ j) ^ b *
        (a j * exp (2 * Real.pi * I * j * z)) := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, mul_left_comm, ← Complex.exp_add]
    congr 2
    ring
  simp_rw [h, ← Finset.sum_mul, ← hζ.pow_eq_one_iff_dvd]
  split_ifs with h1
  · simp [h1, hk.ne']
  · rw [geom_sum_eq h1, pow_right_comm, hζ.pow_eq_one]
    simp

end OMA.P_mo_273860

theorem OMA.solution : type_of% @OMA.S_mo_273860.main := by
  constructor
  · open ArithmeticFunction in
    intro a s hs
    have hg : Summable fun p : ℕ × ℕ ↦
        moebius p.1 * LSeries.term a s (p.2 * p.1) :=
      .of_norm_bounded hs.prod_symm fun p ↦ by
        rw [norm_mul, Complex.norm_intCast]
        exact mul_le_of_le_one_left (norm_nonneg _)
          (by exact_mod_cast abs_moebius_le_one)
    have H : ∑' p : ℕ × ℕ,
        moebius p.1 * LSeries.term a s (p.2 * p.1) = a 1 := by
      rw [← (hg.hasSum.tsum_fiberwise fun p ↦ p.2 * p.1).tsum_eq, ← tsum_ite_eq 1 a]
      refine tsum_congr fun m ↦ Eq.trans (tsum_congr fun p ↦ by
        rw [show p.1.2 * p.1.1 = m from p.2]) ?_
      rw [tsum_mul_right]
      rcases eq_or_ne m 0 with rfl | hm
      · simp
      rw [show (fun p : ℕ × ℕ ↦ p.2 * p.1) ⁻¹' {m} = m.divisorsAntidiagonal by
          ext; simp [hm, mul_comm],
        Finset.tsum_subtype' _ fun p : ℕ × ℕ ↦ (moebius p.1 : ℂ),
        Nat.sum_divisorsAntidiagonal fun x _ ↦ (moebius x : ℂ), ← Int.cast_sum,
        ← coe_mul_zeta_apply]
      split_ifs with h <;> simp [h, LSeries.term]
    rw [← H]
    refine ((Filter.tendsto_add_atTop_iff_nat 1).2 (hg.hasSum.prod_fiberwise
      fun k ↦ (hg.prod_factor k).hasSum).tendsto_sum_nat).congr fun N ↦ ?_
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot N.add_one_pos,
      Finset.Ico_add_one_right_eq_Icc]
    simp [tsum_mul_left]
  · intro a z k hk hsum
    rw [← Summable.tsum_finsetSum, ← tsum_mul_left]
    · simp_rw [OMA.P_mo_273860.inner_sum a z k _ hk]
      refine Eq.trans (tsum_congr fun n ↦ ?_)
        ((?_ : Function.Injective fun n ↦ (n + 1) * k - 1).tsum_eq fun m hm ↦ ?_)
      · simp [Nat.sub_one_add_one, hk.ne']
      · exact fun x y h ↦ by simpa [Nat.sub_one_add_one, hk.ne'] using congrArg Nat.succ h
      · obtain ⟨_ | q, hq⟩ : k ∣ m + 1 := by
          by_contra h
          simp [h] at hm
        · simp at hq
        · exact ⟨q, by dsimp only; rw [mul_comm] at hq; omega⟩
    · exact fun b _ ↦ .of_norm_bounded hsum fun m ↦ by
        rw [norm_mul, Complex.norm_exp]
        gcongr
        simp
