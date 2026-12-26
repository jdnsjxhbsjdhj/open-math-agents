import OMAReductions.R_BatemanHornConjecture_bateman_horn_conjecture_R2

-- Proof of BatemanHornConjecture.bateman_horn_conjecture.R2.H1
-- Credit: @longvvy

/-!
# Convergence of the Bateman–Horn singular product to a positive constant

We prove `OMA.R_BatemanHornConjecture_bateman_horn_conjecture_R2.H1`:
for any nonempty finite set `S ⊆ ℤ[X]` of irreducible nonconstant polynomials with positive
leading coefficients satisfying the Schinzel condition, the ordered Euler partial product
`BatemanHornPartialProduct S N` converges as `N → ∞` to a strictly positive real constant `C`.

## Outline of the proof (four self-contained stages, zero complex analysis)

1. **Karamata's slow-oscillation Tauberian theorem** (pure real analysis):
   For any prime-supported sequence `c : ℕ → ℝ` with `|c p| ≤ D₀ / p`, if
   `∑' p : Nat.Primes, c p * p^(-σ) → L` as `σ → 0⁺`, then `∑ p ∈ primesBelow N, c p → L`
   as `N → ∞`.
2. **Real Dedekind zeta comparison at `s → 1⁺`**:
   For any number field `K`, using multiplicativity of `a_K(n) = #{I ⊆ 𝓞 K : N(I) = n}`,
   Mathlib's `EulerProduct.eulerProduct_hasProd`, local prime factorization, and Mathlib's
   Dirichlet class number formula `NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT`, we
   obtain `lim_{σ → 0⁺} ∑' p : Nat.Primes, ((a_K p : ℝ) - 1) / p^(1 + σ) = L_K`.
3. **Kummer–Dedekind root counting**:
   For `f ∈ ℤ[X]` with `BunyakovskyCondition f`, we rescale to a monic irreducible `g ∈ ℤ[X]`
   with `a^(d-1) f(x) = g(a x)`, set `K = AdjoinRoot gℚ`, and apply Mathlib's
   `NumberField.Ideal.primesOverSpanEquivMonicFactorsMod` to show `OmegaP {f} p = a_K p` for
   all sufficiently large primes `p`.
4. **Euler product reduction**:
   Schinzel's condition ensures `OmegaP S p < p` for every prime `p`, so every Euler factor
   is strictly positive. Pairwise coprimality over `ℚ[X]` shows `OmegaP S p = ∑ f ∈ S, OmegaP {f} p`
   for large `p`, reducing convergence of `∑_{p < N} log(factor p)` to the single-polynomial
   sums `∑_{p < N} (OmegaP {f} p - 1) / p` up to an absolutely convergent `O(1/p^2)` error.
-/

namespace OMA.P_BatemanHornConjecture_bateman_horn_conjecture_R2_H1

open Polynomial Filter Topology MeasureTheory BatemanHornConjecture NumberField
open scoped Classical

/- ### Elementary real inequalities and summability helpers -/

private lemma abs_log_one_sub_add_le {x : ℝ} (_hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) :
    |Real.log (1 - x) + x| ≤ 2 * x ^ 2 := by
  have h1x : 0 < 1 - x := by linarith
  have hupper : Real.log (1 - x) + x ≤ 0 := by
    have := Real.log_le_sub_one_of_pos h1x
    linarith
  have hlower : -(2 * x ^ 2) ≤ Real.log (1 - x) + x := by
    have hinv : 0 < (1 - x)⁻¹ := inv_pos.mpr h1x
    have hlog := Real.log_le_sub_one_of_pos hinv
    rw [Real.log_inv] at hlog
    have h1 : (1 - x)⁻¹ - 1 = x / (1 - x) := by
      field_simp [h1x.ne']
      ring
    have h2 : x / (1 - x) - x = x ^ 2 / (1 - x) := by
      field_simp [h1x.ne']
      ring
    have h3 : x ^ 2 / (1 - x) ≤ 2 * x ^ 2 := by
      rw [div_le_iff₀ h1x]
      nlinarith
    linarith
  rw [abs_le]
  exact ⟨hlower, hupper.trans (by positivity)⟩

private lemma neg_log_one_sub_le_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) :
    -Real.log (1 - x) ≤ 2 * x := by
  have h := (abs_le.mp (abs_log_one_sub_add_le hx0 hx)).1
  nlinarith

private lemma neg_log_one_sub_sub_nonneg {x : ℝ} (hx : x < 1) :
    0 ≤ -Real.log (1 - x) - x := by
  have h := Real.log_le_sub_one_of_pos (show 0 < 1 - x by linarith)
  linarith

private lemma summable_one_div_primes_sq :
    Summable (fun p : Nat.Primes => (1 : ℝ) / (p.1 : ℝ) ^ 2) := by
  have h : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr one_lt_two
  exact h.comp_injective Subtype.val_injective

private lemma summable_primes_rpow_neg {s : ℝ} (hs : 1 < s) :
    Summable (fun p : Nat.Primes => (p.1 : ℝ) ^ (-s)) := by
  have h : Summable (fun n : ℕ => ((n : ℝ) ^ s)⁻¹) :=
    Real.summable_nat_rpow_inv.mpr hs
  refine (h.comp_injective Subtype.val_injective).congr fun p => ?_
  rw [Function.comp_apply, Real.rpow_neg (Nat.cast_nonneg _)]

private lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β]
    (s : Finset α) (f : α → Finset β) (g : β → ℝ) (hg : ∀ b, 0 ≤ g b) :
    ∑ b ∈ s.biUnion f, g b ≤ ∑ a ∈ s, ∑ b ∈ f a, g b := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    calc
      ∑ b ∈ f a ∪ s.biUnion f, g b
          ≤ (∑ b ∈ f a, g b) + ∑ b ∈ s.biUnion f, g b := by
            rw [← Finset.sum_union_inter]
            linarith [Finset.sum_nonneg (fun b _ => hg b : ∀ b ∈ f a ∩ s.biUnion f, 0 ≤ g b)]
      _ ≤ (∑ b ∈ f a, g b) + ∑ i ∈ s, ∑ b ∈ f i, g b := by linarith

private def finsetInsertFunEquiv {α : Type*} [DecidableEq α] {a : α} {s : Finset α} (ha : a ∉ s) :
    (↥(insert a s) → ℕ) ≃ ℕ × (↥s → ℕ) where
  toFun e := (e ⟨a, Finset.mem_insert_self a s⟩, fun x => e ⟨x.1, Finset.mem_insert_of_mem x.2⟩)
  invFun p x :=
    if h : x.1 = a then p.1
    else p.2 ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left h⟩
  left_inv e := by
    funext ⟨x, hx⟩
    by_cases hxa : x = a
    · subst hxa; simp
    · simp [hxa]
  right_inv p := by
    rcases p with ⟨n, g⟩
    refine Prod.ext (by simp) ?_
    funext ⟨x, hx⟩
    have hxa : x ≠ a := fun h => ha (h ▸ hx)
    simp [hxa]

private lemma finset_prod_tsum_of_nonneg {α : Type*} [DecidableEq α] (s : Finset α)
    (f : α → ℕ → ℝ) (hf_nn : ∀ a ∈ s, ∀ n, 0 ≤ f a n) (hf_sum : ∀ a ∈ s, Summable (f a)) :
    Summable (fun e : s → ℕ => ∏ a : s, f a.1 (e a)) ∧
    ∏ a ∈ s, ∑' n : ℕ, f a n = ∑' e : s → ℕ, ∏ a : s, f a.1 (e a) := by
  induction s using Finset.induction_on with
  | empty =>
    constructor
    · exact Summable.of_finite
    · simp
  | insert a s ha ih =>
    have hnn_s : ∀ x ∈ s, ∀ n, 0 ≤ f x n := fun x hx => hf_nn x (Finset.mem_insert_of_mem hx)
    have hsum_s : ∀ x ∈ s, Summable (f x) := fun x hx => hf_sum x (Finset.mem_insert_of_mem hx)
    have ih' := ih hnn_s hsum_s
    have hprod_equiv : ∀ e : ↥(insert a s) → ℕ,
        ∏ x : ↥(insert a s), f x.1 (e x) =
        f a (finsetInsertFunEquiv ha e).1 * ∏ x : ↥s, f x.1 ((finsetInsertFunEquiv ha e).2 x) := by
      intro e
      let e' : α → ℕ := fun x => if hx : x ∈ insert a s then e ⟨x, hx⟩ else 0
      have h1 : ∏ x : ↥(insert a s), f x.1 (e x) = ∏ x ∈ insert a s, f x (e' x) := by
        rw [← Finset.prod_attach (insert a s) (fun x => f x (e' x))]
        refine Finset.prod_congr rfl fun x _ => ?_
        dsimp only [e']
        rw [dif_pos x.2]
      have h2 : ∏ x : ↥s, f x.1 ((finsetInsertFunEquiv ha e).2 x) = ∏ x ∈ s, f x (e' x) := by
        rw [← Finset.prod_attach s (fun x => f x (e' x))]
        refine Finset.prod_congr rfl fun x _ => ?_
        dsimp only [e']
        rw [dif_pos (Finset.mem_insert_of_mem x.2)]
        rfl
      rw [h1, h2, Finset.prod_insert ha]
      congr 1
      dsimp only [e']
      rw [dif_pos (Finset.mem_insert_self a s)]
      rfl
    let F_a : ℕ → ℝ := f a
    let G_s : (↥s → ℕ) → ℝ := fun g => ∏ x : ↥s, f x.1 (g x)
    let H : ℕ × (↥s → ℕ) → ℝ := fun p => F_a p.1 * G_s p.2
    have hfa_norm : Summable (fun n : ℕ => ‖F_a n‖) := by
      refine (hf_sum a (Finset.mem_insert_self a s)).congr fun n => ?_
      exact (Real.norm_of_nonneg (hf_nn a (Finset.mem_insert_self a s) n)).symm
    have hih_norm : Summable (fun g : ↥s → ℕ => ‖G_s g‖) := by
      refine ih'.1.congr fun g => ?_
      exact (Real.norm_of_nonneg (Finset.prod_nonneg fun x _ => hnn_s x.1 x.2 (g x))).symm
    have hpair_sum : Summable H := summable_mul_of_summable_norm hfa_norm hih_norm
    constructor
    · refine (hpair_sum.comp_injective (finsetInsertFunEquiv ha).injective).congr fun e => ?_
      exact (hprod_equiv e).symm
    · rw [Finset.prod_insert ha, ih'.2]
      change (∑' n : ℕ, F_a n) * (∑' g : ↥s → ℕ, G_s g) = _
      rw [tsum_mul_tsum_of_summable_norm hfa_norm hih_norm]
      have hhs : HasSum (H ∘ finsetInsertFunEquiv ha) (∑' p : ℕ × (↥s → ℕ), H p) :=
        (finsetInsertFunEquiv ha).hasSum_iff.mpr hpair_sum.hasSum
      exact hhs.tsum_eq.symm.trans (tsum_congr fun e => (hprod_equiv e).symm)

private lemma multiset_prod_eq_finset_prod_count {α : Type*} [CommMonoid α] [DecidableEq α]
    (m : Multiset α) (T : Finset α) (hm : ∀ x ∈ m, x ∈ T) :
    m.prod = ∏ x ∈ T, x ^ m.count x := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    have haT : a ∈ T := hm a (Multiset.mem_cons_self a m)
    have hmT : ∀ x ∈ m, x ∈ T := fun x hx => hm x (Multiset.mem_cons_of_mem hx)
    rw [Multiset.prod_cons, ih hmT, ← Finset.mul_prod_erase T _ haT,
      ← Finset.mul_prod_erase T (fun x => x ^ (a ::ₘ m).count x) haT]
    have hrest : ∏ x ∈ T.erase a, x ^ (a ::ₘ m).count x = ∏ x ∈ T.erase a, x ^ m.count x := by
      refine Finset.prod_congr rfl fun x hx => ?_
      have hne : x ≠ a := (Finset.mem_erase.mp hx).1
      rw [Multiset.count_cons_of_ne hne]
    rw [hrest, Multiset.count_cons_self, pow_succ', mul_assoc]

/- ### Stage 1: Karamata's slow-oscillation Tauberian theorem -/

section Tauberian

/-- Chebyshev's upper bound `θ(x) ≤ log 4 * x` yields an elementary bound on
`∑_{e^u < p ≤ e^v} 1 / p` for `1 ≤ u ≤ v`. -/
private lemma sum_inv_primes_Ioc_exp_le {u v : ℝ} (hu : 1 ≤ u) (huv : u ≤ v) :
    ∑ p ∈ (Nat.primesBelow (⌊Real.exp v⌋₊ + 1)).filter (fun p => ⌊Real.exp u⌋₊ < p),
      (1 : ℝ) / (p : ℝ) ≤
      (Real.exp 1 * Real.log 4) * (Real.log (v / u) + 1 / u) := by
  set n : ℕ := ⌊v - u⌋₊
  let t : ℕ → ℝ := fun k => if k ≤ n then u + k else v
  have ht0 : t 0 = u := by simp [t]
  have htn : t (n + 1) = v := by simp [t]
  have ht_pos : ∀ k ≤ n, 1 ≤ t k := by
    intro k hk
    simp only [t, if_pos hk]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have ht_step : ∀ k ≤ n, t k ≤ t (k + 1) ∧ t (k + 1) ≤ t k + 1 := by
    intro k hk
    by_cases hk1 : k + 1 ≤ n
    · simp only [t, if_pos hk, if_pos hk1, Nat.cast_add, Nat.cast_one]
      constructor <;> linarith
    · have hkn : k = n := by omega
      subst hkn
      simp only [t, le_refl, if_pos, if_neg hk1]
      have hfl1 : (n : ℝ) ≤ v - u := Nat.floor_le (sub_nonneg.mpr huv)
      have hfl2 : v - u < (n : ℝ) + 1 := Nat.lt_floor_add_one (v - u)
      constructor <;> linarith
  let blk : ℕ → Finset ℕ := fun k =>
    (Nat.primesBelow (⌊Real.exp (t (k + 1))⌋₊ + 1)).filter (fun p => ⌊Real.exp (t k)⌋₊ < p)
  have hpart :
      ∑ p ∈ (Nat.primesBelow (⌊Real.exp v⌋₊ + 1)).filter (fun p => ⌊Real.exp u⌋₊ < p),
        (1 : ℝ) / (p : ℝ) ≤
      ∑ k ∈ Finset.range (n + 1), ∑ p ∈ blk k, (1 : ℝ) / (p : ℝ) := by
    calc
      ∑ p ∈ (Nat.primesBelow (⌊Real.exp v⌋₊ + 1)).filter (fun p => ⌊Real.exp u⌋₊ < p),
          (1 : ℝ) / (p : ℝ)
          ≤ ∑ p ∈ (Finset.range (n + 1)).biUnion blk, (1 : ℝ) / (p : ℝ) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro p hp
              simp only [Finset.mem_filter, Nat.mem_primesBelow, Nat.lt_succ_iff] at hp
              obtain ⟨⟨hpv, hprime⟩, hpu⟩ := hp
              let A := (Finset.range (n + 1)).filter (fun k => ⌊Real.exp (t k)⌋₊ < p)
              have hA : A.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨by simp, by simpa [ht0] using hpu⟩⟩
              set k := A.max' hA
              have hkA : k ∈ A := Finset.max'_mem A hA
              have hk_lt : k < n + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hkA).1
              have hkp_gt : ⌊Real.exp (t k)⌋₊ < p := (Finset.mem_filter.mp hkA).2
              have hkp_le : p ≤ ⌊Real.exp (t (k + 1))⌋₊ := by
                by_cases hkn : k = n
                · simpa [hkn, htn] using hpv
                · have hk1_mem : k + 1 ∈ Finset.range (n + 1) := by
                    rw [Finset.mem_range]; omega
                  by_contra hlt
                  push Not at hlt
                  have h1 : k + 1 ∈ A := Finset.mem_filter.mpr ⟨hk1_mem, hlt⟩
                  have h2 := Finset.le_max' A (k + 1) h1
                  omega
              exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr hk_lt,
                Finset.mem_filter.mpr ⟨Nat.mem_primesBelow.mpr ⟨Nat.lt_succ_of_le hkp_le, hprime⟩,
                  hkp_gt⟩⟩
            · intro _ _ _; positivity
      _ ≤ ∑ k ∈ Finset.range (n + 1), ∑ p ∈ blk k, (1 : ℝ) / (p : ℝ) :=
            sum_biUnion_le_of_nonneg _ _ _ (fun _ => by positivity)
  have hblk : ∀ k ∈ Finset.range (n + 1),
      ∑ p ∈ blk k, (1 : ℝ) / (p : ℝ) ≤ (Real.exp 1 * Real.log 4) / (u + k) := by
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have htk : t k = u + k := if_pos hkn
    have htk_pos : 0 < t k := lt_of_lt_of_le zero_lt_one (ht_pos k hkn)
    have hexp_pos : 0 < Real.exp (t k) := Real.exp_pos _
    have hden_pos : 0 < t k * Real.exp (t k) := mul_pos htk_pos hexp_pos
    have h1 : ∑ p ∈ blk k, (1 : ℝ) / (p : ℝ) ≤
        (1 / (t k * Real.exp (t k))) *
          Chebyshev.theta (Real.exp (t (k + 1))) := by
      rw [Chebyshev.theta, Finset.mul_sum]
      calc
        ∑ p ∈ blk k, (1 : ℝ) / (p : ℝ)
            ≤ ∑ p ∈ blk k, (1 / (t k * Real.exp (t k))) * Real.log (p : ℝ) := by
              apply Finset.sum_le_sum
              intro p hp
              simp only [blk, Finset.mem_filter, Nat.mem_primesBelow, Nat.lt_succ_iff] at hp
              have hp_gt : Real.exp (t k) < (p : ℝ) := by
                have hfl : (⌊Real.exp (t k)⌋₊ : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hp.2
                linarith [Nat.lt_floor_add_one (Real.exp (t k))]
              have hp_pos : (0 : ℝ) < (p : ℝ) := lt_trans hexp_pos hp_gt
              have hlog_gt : t k < Real.log (p : ℝ) := by
                rwa [Real.lt_log_iff_exp_lt hp_pos]
              rw [one_div_mul_eq_div, div_le_div_iff₀ hp_pos hden_pos, one_mul]
              nlinarith
        _ ≤ ∑ p ∈ (Finset.Ioc 0 ⌊Real.exp (t (k + 1))⌋₊).filter Nat.Prime,
              (1 / (t k * Real.exp (t k))) * Real.log (p : ℝ) := by
              apply Finset.sum_le_sum_of_subset_of_nonneg
              · intro p hp
                simp only [blk, Finset.mem_filter, Nat.mem_primesBelow, Nat.lt_succ_iff] at hp
                exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hp.1.2.pos, hp.1.1⟩, hp.1.2⟩
              · intro p hp _
                have hpr : p.Prime := (Finset.mem_filter.mp hp).2
                have hlog0 : 0 ≤ Real.log (p : ℝ) :=
                  Real.log_nonneg (by exact_mod_cast hpr.one_le)
                positivity
    have htheta : Chebyshev.theta (Real.exp (t (k + 1))) ≤
        Real.log 4 * Real.exp (t (k + 1)) :=
      Chebyshev.theta_le_log4_mul_x (Real.exp_nonneg _)
    have hexp_step : Real.exp (t (k + 1)) ≤ Real.exp 1 * Real.exp (t k) := by
      rw [← Real.exp_add, add_comm 1 (t k)]
      exact Real.exp_le_exp.mpr (ht_step k hkn).2
    have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    calc
      ∑ p ∈ blk k, (1 : ℝ) / (p : ℝ)
          ≤ (1 / (t k * Real.exp (t k))) * (Real.log 4 * (Real.exp 1 * Real.exp (t k))) := by
            have hprod := mul_le_mul_of_nonneg_left hexp_step hlog4
            exact h1.trans (mul_le_mul_of_nonneg_left (htheta.trans hprod) (by positivity))
      _ = (Real.exp 1 * Real.log 4) / t k := by
            field_simp [htk_pos.ne', hexp_pos.ne']
      _ = (Real.exp 1 * Real.log 4) / (u + k) := by rw [htk]
  have hharm : ∑ k ∈ Finset.range (n + 1), (1 : ℝ) / (u + k) ≤ Real.log (v / u) + 1 / u := by
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, add_zero, Nat.cast_add, Nat.cast_one]
    have hstep : ∑ k ∈ Finset.range n, (1 : ℝ) / (u + ((k : ℝ) + 1)) ≤
        ∑ k ∈ Finset.range n, (Real.log (u + (k : ℝ) + 1) - Real.log (u + (k : ℝ))) := by
      apply Finset.sum_le_sum
      intro k _
      have ha : 0 < u + (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hb : 0 < u + (k : ℝ) + 1 := by linarith
      have hlog := Real.log_le_sub_one_of_pos (div_pos ha hb)
      rw [Real.log_div ha.ne' hb.ne'] at hlog
      have hsub : (u + (k : ℝ)) / (u + (k : ℝ) + 1) - 1 = -1 / (u + (k : ℝ) + 1) := by
        field_simp [hb.ne']
        ring
      rw [hsub, neg_div] at hlog
      have : u + ((k : ℝ) + 1) = u + (k : ℝ) + 1 := by ring
      rw [this]
      linarith
    have htele : ∑ k ∈ Finset.range n, (Real.log (u + (k : ℝ) + 1) - Real.log (u + (k : ℝ))) =
        Real.log (u + n) - Real.log u := by
      have h := Finset.sum_range_sub (fun k : ℕ => Real.log (u + (k : ℝ))) n
      simpa [Nat.cast_add, Nat.cast_one, add_assoc] using h
    have hun_le : u + n ≤ v := by
      linarith [Nat.floor_le (sub_nonneg.mpr huv)]
    have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu
    have hv_pos : 0 < v := lt_of_lt_of_le hu_pos huv
    have hun_pos : 0 < u + (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hlog_le : Real.log (u + n) - Real.log u ≤ Real.log (v / u) := by
      rw [Real.log_div hv_pos.ne' hu_pos.ne']
      linarith [Real.log_le_log hun_pos hun_le]
    linarith
  calc
    ∑ p ∈ (Nat.primesBelow (⌊Real.exp v⌋₊ + 1)).filter (fun p => ⌊Real.exp u⌋₊ < p),
        (1 : ℝ) / (p : ℝ)
        ≤ ∑ k ∈ Finset.range (n + 1), (Real.exp 1 * Real.log 4) / (u + k) :=
          hpart.trans (Finset.sum_le_sum hblk)
    _ = (Real.exp 1 * Real.log 4) * ∑ k ∈ Finset.range (n + 1), (1 : ℝ) / (u + k) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          ring
    _ ≤ (Real.exp 1 * Real.log 4) * (Real.log (v / u) + 1 / u) := by
          have hc : 0 ≤ Real.exp 1 * Real.log 4 :=
            mul_nonneg (Real.exp_nonneg _) (Real.log_nonneg (by norm_num))
          exact mul_le_mul_of_nonneg_left hharm hc

/-- Change of variables `x = exp(-σ * t)` mapping `(0, ∞)` onto `(0, 1)`. -/
private lemma integral_Ioo_zero_one_eq_exp_mul {σ : ℝ} (hσ : 0 < σ) (h : ℝ → ℝ) :
    ∫ x in Set.Ioo (0 : ℝ) 1, h x =
      σ * ∫ t in Set.Ioi (0 : ℝ), Real.exp (-σ * t) * h (Real.exp (-σ * t)) := by
  let ψ : ℝ → ℝ := fun t => Real.exp (-σ * t)
  have himg : ψ '' Set.Ioi (0 : ℝ) = Set.Ioo (0 : ℝ) 1 := by
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by nlinarith [Set.mem_Ioi.mp ht])⟩
    · rintro ⟨hx0, hx1⟩
      refine ⟨-Real.log x / σ, ?_, ?_⟩
      · rw [Set.mem_Ioi]
        have : Real.log x < 0 := Real.log_neg hx0 hx1
        exact div_pos (neg_pos.mpr this) hσ
      · simp only [ψ]
        have : -σ * (-Real.log x / σ) = Real.log x := by field_simp [hσ.ne']
        rw [this, Real.exp_log hx0]
  have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasDerivWithinAt ψ (-σ * Real.exp (-σ * t)) (Set.Ioi (0 : ℝ)) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ => -σ * s) (-σ) t := by
      simpa using (hasDerivAt_id t).const_mul (-σ)
    have h2 : HasDerivAt ψ (Real.exp (-σ * t) * (-σ)) t := h1.exp
    rw [mul_comm] at h2
    exact h2.hasDerivWithinAt
  have hinj : Set.InjOn ψ (Set.Ioi (0 : ℝ)) := by
    intro a _ b _ hab
    have h1 := Real.exp_injective hab
    nlinarith
  rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj h]
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  simp only [ψ, smul_eq_mul, abs_mul, abs_neg, abs_of_pos hσ, abs_of_pos (Real.exp_pos _), mul_assoc]

/-- Integrability of `r ↦ (|log r| + 1) * exp(-r)` on `(0, ∞)`. -/
private lemma integrableOn_abs_log_add_one_mul_exp :
    IntegrableOn (fun r : ℝ => (|Real.log r| + 1) * Real.exp (-r)) (Set.Ioi (0 : ℝ)) := by
  have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) :=
    (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  rw [hsplit, integrableOn_union]
  constructor
  · have hdom : IntegrableOn (fun r : ℝ => 2 * r ^ (-(1 / 2 : ℝ)) + 1) (Set.Ioc (0 : ℝ) 1) := by
      have hr : IntegrableOn (fun r : ℝ => r ^ (-(1 / 2 : ℝ))) (Set.Ioc (0 : ℝ) 1) := by
        rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
        exact intervalIntegral.intervalIntegrable_rpow' (by norm_num)
      exact (hr.const_mul 2).add (integrableOn_const (hs := measure_Ioc_lt_top.ne))
    refine hdom.mono' ?_ ?_
    · exact ((Real.measurable_log.abs.add measurable_const).mul
        (measurable_neg.exp)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      rcases hr with ⟨hr0, hr1⟩
      rw [Real.norm_of_nonneg (by positivity)]
      have hexp : Real.exp (-r) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have hlog : |Real.log r| ≤ 2 * r ^ (-(1 / 2 : ℝ)) := by
        rw [abs_of_nonpos (Real.log_nonpos hr0.le hr1)]
        have hpos : 0 < r ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hr0 _
        have h1 := Real.log_le_sub_one_of_pos hpos
        rw [Real.log_rpow hr0] at h1
        linarith
      calc
        (|Real.log r| + 1) * Real.exp (-r) ≤ (|Real.log r| + 1) * 1 :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
        _ ≤ 2 * r ^ (-(1 / 2 : ℝ)) + 1 := by linarith
  · have hdom : IntegrableOn (fun r : ℝ => 3 * Real.exp (-(1 / 2 : ℝ) * r)) (Set.Ioi (1 : ℝ)) :=
      (integrableOn_exp_mul_Ioi (by norm_num : -(1 / 2 : ℝ) < 0) 1).const_mul 3
    refine hdom.mono' ?_ ?_
    · exact ((Real.measurable_log.abs.add measurable_const).mul
        (measurable_neg.exp)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      have hr1 : 1 < r := hr
      have hr0 : 0 < r := lt_trans zero_lt_one hr1
      rw [Real.norm_of_nonneg (by positivity)]
      have hlog : |Real.log r| ≤ r := by
        rw [abs_of_nonneg (Real.log_nonneg hr1.le)]
        linarith [Real.log_le_sub_one_of_pos hr0]
      have hexp_half : r / 2 + 1 ≤ Real.exp (r / 2) := by
        linarith [Real.add_one_le_exp (r / 2)]
      have hmul : (r + 1) * Real.exp (-(r / 2)) ≤ 3 := by
        have hpos : 0 < Real.exp (r / 2) := Real.exp_pos _
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ hpos]
        linarith
      have hsplit_exp : Real.exp (-r) = Real.exp (-(r / 2)) * Real.exp (-(1 / 2 : ℝ) * r) := by
        rw [← Real.exp_add]
        congr 1; ring
      calc
        (|Real.log r| + 1) * Real.exp (-r)
            ≤ (r + 1) * Real.exp (-r) := by gcongr
        _ = ((r + 1) * Real.exp (-(r / 2))) * Real.exp (-(1 / 2 : ℝ) * r) := by
            rw [hsplit_exp]; ring
        _ ≤ 3 * Real.exp (-(1 / 2 : ℝ) * r) := by gcongr

private noncomputable def primeStepFn (c : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑ p ∈ Nat.primesBelow (⌊Real.exp t⌋₊ + 1), c p

private lemma measurable_primeStepFn (c : ℕ → ℝ) : Measurable (primeStepFn c) := by
  have h1 : Measurable (fun n : ℕ => ∑ p ∈ Nat.primesBelow (n + 1), c p) :=
    measurable_of_countable _
  exact h1.comp (Nat.measurable_floor.comp Real.measurable_exp)

private lemma karamata_osc (c : ℕ → ℝ) (D₀ : ℝ) (hD₀ : 0 ≤ D₀)
    (hc : ∀ p : ℕ, p.Prime → |c p| ≤ D₀ / (p : ℝ))
    {u v : ℝ} (hu : 1 ≤ u) (huv : u ≤ v) :
    |primeStepFn c v - primeStepFn c u| ≤
      (D₀ * (Real.exp 1 * Real.log 4) + 1) * Real.log (v / u) +
      (D₀ * (Real.exp 1 * Real.log 4) + 1) / u := by
  set S := primeStepFn c
  set C₁ : ℝ := D₀ * (Real.exp 1 * Real.log 4) + 1
  have hsub : Nat.primesBelow (⌊Real.exp u⌋₊ + 1) ⊆
      Nat.primesBelow (⌊Real.exp v⌋₊ + 1) := by
    intro p hp
    rw [Nat.mem_primesBelow] at hp ⊢
    refine ⟨lt_of_lt_of_le hp.1 ?_, hp.2⟩
    exact Nat.add_le_add_right (Nat.floor_mono (Real.exp_le_exp.mpr huv)) 1
  have hdiff : S v - S u =
      ∑ p ∈ (Nat.primesBelow (⌊Real.exp v⌋₊ + 1)).filter (fun p => ⌊Real.exp u⌋₊ < p),
        c p := by
    dsimp only [S, primeStepFn]
    rw [← Finset.sum_sdiff hsub, add_sub_cancel_right]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext p
    simp only [Finset.mem_sdiff, Finset.mem_filter, Nat.mem_primesBelow, Nat.lt_succ_iff]
    constructor
    · rintro ⟨⟨hpv, hpr⟩, hnot⟩
      refine ⟨⟨hpv, hpr⟩, ?_⟩
      by_contra hle
      exact hnot ⟨not_lt.mp hle, hpr⟩
    · rintro ⟨⟨hpv, hpr⟩, hgt⟩
      exact ⟨⟨hpv, hpr⟩, fun h => absurd h.1 (not_le.mpr hgt)⟩
  rw [hdiff]
  calc
    |∑ p ∈ (Nat.primesBelow (⌊Real.exp v⌋₊ + 1)).filter (fun p => ⌊Real.exp u⌋₊ < p), c p|
        ≤ ∑ p ∈ (Nat.primesBelow (⌊Real.exp v⌋₊ + 1)).filter (fun p => ⌊Real.exp u⌋₊ < p),
            |c p| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ (Nat.primesBelow (⌊Real.exp v⌋₊ + 1)).filter (fun p => ⌊Real.exp u⌋₊ < p),
            D₀ * ((1 : ℝ) / (p : ℝ)) := by
          apply Finset.sum_le_sum
          intro p hp
          have hpr : p.Prime := (Nat.mem_primesBelow.mp (Finset.mem_filter.mp hp).1).2
          rw [mul_one_div]
          exact hc p hpr
    _ = D₀ * ∑ p ∈ (Nat.primesBelow (⌊Real.exp v⌋₊ + 1)).filter (fun p => ⌊Real.exp u⌋₊ < p),
            (1 : ℝ) / (p : ℝ) := (Finset.mul_sum _ _ _).symm
    _ ≤ D₀ * ((Real.exp 1 * Real.log 4) * (Real.log (v / u) + 1 / u)) :=
          mul_le_mul_of_nonneg_left (sum_inv_primes_Ioc_exp_le hu huv) hD₀
    _ ≤ C₁ * Real.log (v / u) + C₁ / u := by
          have hlog0 : 0 ≤ Real.log (v / u) := by
            apply Real.log_nonneg
            rw [one_le_div (lt_of_lt_of_le zero_lt_one hu)]
            exact huv
          have hu0 : 0 < 1 / u := by positivity
          have hexp : D₀ * ((Real.exp 1 * Real.log 4) * (Real.log (v / u) + 1 / u)) =
              (D₀ * (Real.exp 1 * Real.log 4)) * Real.log (v / u) +
              (D₀ * (Real.exp 1 * Real.log 4)) * (1 / u) := by ring
          have hC1_eq : C₁ * Real.log (v / u) + C₁ / u =
              (D₀ * (Real.exp 1 * Real.log 4)) * Real.log (v / u) +
              (D₀ * (Real.exp 1 * Real.log 4)) * (1 / u) +
              Real.log (v / u) + 1 / u := by
            dsimp only [C₁]; ring
          linarith

private lemma karamata_laplace_identity (c : ℕ → ℝ) (D₀ : ℝ) (_hD₀ : 0 ≤ D₀)
    (hc : ∀ p : ℕ, p.Prime → |c p| ≤ D₀ / (p : ℝ)) {σ : ℝ} (hσ : 0 < σ) :
    IntegrableOn (fun t : ℝ => primeStepFn c t * Real.exp (-σ * t)) (Set.Ioi (0 : ℝ)) ∧
    σ * ∫ t in Set.Ioi (0 : ℝ), primeStepFn c t * Real.exp (-σ * t) =
      ∑' p : Nat.Primes, c p.1 * (p.1 : ℝ) ^ (-σ) := by
  set S := primeStepFn c
  have hS_meas : Measurable S := measurable_primeStepFn c
  let g : Nat.Primes → ℝ → ℝ := fun p =>
    Set.indicator (Set.Ici (Real.log (p.1 : ℝ))) (fun t => c p.1 * Real.exp (-σ * t))
  have hlogp_pos : ∀ p : Nat.Primes, 0 < Real.log (p.1 : ℝ) := fun p =>
    Real.log_pos (by exact_mod_cast p.2.one_lt)
  have hg_int : ∀ p : Nat.Primes, IntegrableOn (g p) (Set.Ioi (0 : ℝ)) := by
    intro p
    have h1 : IntegrableOn (fun t : ℝ => c p.1 * Real.exp (-σ * t))
        (Set.Ici (Real.log (p.1 : ℝ))) := by
      rw [integrableOn_Ici_iff_integrableOn_Ioi]
      exact (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hσ) _).const_mul _
    have h2 : IntegrableOn (g p) (Set.Ioi (0 : ℝ)) ↔
        IntegrableOn (fun t : ℝ => c p.1 * Real.exp (-σ * t))
          (Set.Ici (Real.log (p.1 : ℝ)) ∩ Set.Ioi (0 : ℝ)) :=
      integrableOn_indicator_iff measurableSet_Ici
    rw [h2]
    have hinter : Set.Ici (Real.log (p.1 : ℝ)) ∩ Set.Ioi (0 : ℝ) =
        Set.Ici (Real.log (p.1 : ℝ)) :=
      Set.inter_eq_left.mpr fun t ht => lt_of_lt_of_le (hlogp_pos p) ht
    rw [hinter]
    exact h1
  have hg_val : ∀ p : Nat.Primes,
      ∫ t in Set.Ioi (0 : ℝ), g p t = c p.1 * (p.1 : ℝ) ^ (-σ) / σ := by
    intro p
    rw [setIntegral_indicator measurableSet_Ici]
    have hinter : Set.Ioi (0 : ℝ) ∩ Set.Ici (Real.log (p.1 : ℝ)) =
        Set.Ici (Real.log (p.1 : ℝ)) :=
      Set.inter_eq_right.mpr fun t ht => lt_of_lt_of_le (hlogp_pos p) ht
    rw [hinter, integral_Ici_eq_integral_Ioi, integral_const_mul,
      integral_exp_mul_Ioi (neg_lt_zero.mpr hσ)]
    have hp_pos : (0 : ℝ) < (p.1 : ℝ) := by exact_mod_cast p.2.pos
    have hexp_eq : Real.exp (-σ * Real.log (p.1 : ℝ)) = (p.1 : ℝ) ^ (-σ) := by
      rw [Real.rpow_def_of_pos hp_pos, mul_comm]
    rw [hexp_eq]
    field_simp [hσ.ne']
  have hg_norm : ∀ p : Nat.Primes,
      ∫ t in Set.Ioi (0 : ℝ), ‖g p t‖ = |c p.1| * (p.1 : ℝ) ^ (-σ) / σ := by
    intro p
    have hnorm_eq : (fun t => ‖g p t‖) =
        Set.indicator (Set.Ici (Real.log (p.1 : ℝ))) (fun t => |c p.1| * Real.exp (-σ * t)) := by
      ext t
      by_cases ht : t ∈ Set.Ici (Real.log (p.1 : ℝ))
      · simp [g, ht, abs_of_pos (Real.exp_pos _)]
      · simp [g, ht]
    rw [hnorm_eq, setIntegral_indicator measurableSet_Ici]
    have hinter : Set.Ioi (0 : ℝ) ∩ Set.Ici (Real.log (p.1 : ℝ)) =
        Set.Ici (Real.log (p.1 : ℝ)) :=
      Set.inter_eq_right.mpr fun t ht => lt_of_lt_of_le (hlogp_pos p) ht
    rw [hinter, integral_Ici_eq_integral_Ioi, integral_const_mul,
      integral_exp_mul_Ioi (neg_lt_zero.mpr hσ)]
    have hp_pos : (0 : ℝ) < (p.1 : ℝ) := by exact_mod_cast p.2.pos
    have hexp_eq : Real.exp (-σ * Real.log (p.1 : ℝ)) = (p.1 : ℝ) ^ (-σ) := by
      rw [Real.rpow_def_of_pos hp_pos, mul_comm]
    rw [hexp_eq]
    field_simp [hσ.ne']
  have hsum_norm : Summable (fun p : Nat.Primes => ∫ t in Set.Ioi (0 : ℝ), ‖g p t‖) := by
    simp_rw [hg_norm]
    have hdom : Summable (fun p : Nat.Primes => (D₀ / σ) * (p.1 : ℝ) ^ (-(1 + σ))) :=
      (summable_primes_rpow_neg (by linarith)).mul_left (D₀ / σ)
    refine hdom.of_nonneg_of_le (fun p => by positivity) fun p => ?_
    have hp_pos : (0 : ℝ) < (p.1 : ℝ) := by exact_mod_cast p.2.pos
    have hrpow : (p.1 : ℝ) ^ (-(1 + σ)) = (p.1 : ℝ)⁻¹ * (p.1 : ℝ) ^ (-σ) := by
      rw [neg_add, Real.rpow_add hp_pos, Real.rpow_neg_one]
    have hcp := hc p.1 p.2
    rw [hrpow]
    calc
      |c p.1| * (p.1 : ℝ) ^ (-σ) / σ
          ≤ (D₀ / (p.1 : ℝ)) * (p.1 : ℝ) ^ (-σ) / σ := by gcongr
      _ = D₀ / σ * ((p.1 : ℝ)⁻¹ * (p.1 : ℝ) ^ (-σ)) := by ring
  have hpt : ∀ t : ℝ, S t * Real.exp (-σ * t) = ∑' p : Nat.Primes, g p t := by
    intro t
    let finP : Finset Nat.Primes :=
      (Nat.primesBelow (⌊Real.exp t⌋₊ + 1)).attach.map
        ⟨fun (q : ↥(Nat.primesBelow (⌊Real.exp t⌋₊ + 1))) =>
            (⟨q.1, (Nat.mem_primesBelow.mp q.2).2⟩ : Nat.Primes),
          fun _ _ h => Subtype.ext (congrArg (fun x : Nat.Primes => x.1) h)⟩
    rw [tsum_eq_sum (s := finP)]
    · simp only [finP, Finset.sum_map]
      dsimp only [S, primeStepFn]
      rw [Finset.sum_mul, ← Finset.sum_attach (Nat.primesBelow (⌊Real.exp t⌋₊ + 1))]
      refine Finset.sum_congr rfl fun q _ => ?_
      have hq := Nat.mem_primesBelow.mp q.2
      have hq_le : (q.1 : ℝ) ≤ Real.exp t :=
        (Nat.le_floor_iff (Real.exp_nonneg t)).mp (Nat.lt_succ_iff.mp hq.1)
      have hlog_le : Real.log (q.1 : ℝ) ≤ t :=
        (Real.log_le_iff_le_exp (by exact_mod_cast hq.2.pos)).mpr hq_le
      change c q.1 * Real.exp (-σ * t) =
        (Set.Ici (Real.log (q.1 : ℝ))).indicator (fun t₁ => c q.1 * Real.exp (-σ * t₁)) t
      rw [Set.indicator_of_mem (Set.mem_Ici.mpr hlog_le)]
    · intro p hp
      have hnot : ¬ (Real.log (p.1 : ℝ) ≤ t) := by
        intro hle
        apply hp
        have hp_le : (p.1 : ℝ) ≤ Real.exp t :=
          (Real.log_le_iff_le_exp (by exact_mod_cast p.2.pos)).mp hle
        have hp_mem : p.1 ∈ Nat.primesBelow (⌊Real.exp t⌋₊ + 1) :=
          Nat.mem_primesBelow.mpr
            ⟨Nat.lt_succ_of_le ((Nat.le_floor_iff (Real.exp_nonneg t)).mpr hp_le), p.2⟩
        exact Finset.mem_map.mpr ⟨⟨p.1, hp_mem⟩, Finset.mem_attach _ _, rfl⟩
      simp [g, Set.mem_Ici, hnot]
  have hint_S : IntegrableOn (fun t : ℝ => S t * Real.exp (-σ * t)) (Set.Ioi (0 : ℝ)) := by
    have hdom_enorm : ∀ t : ℝ, ‖S t * Real.exp (-σ * t)‖ₑ ≤ ∑' p : Nat.Primes, ‖g p t‖ₑ := by
      intro t
      rw [hpt t]
      let finP : Finset Nat.Primes :=
        (Nat.primesBelow (⌊Real.exp t⌋₊ + 1)).attach.map
          ⟨fun (q : ↥(Nat.primesBelow (⌊Real.exp t⌋₊ + 1))) =>
              (⟨q.1, (Nat.mem_primesBelow.mp q.2).2⟩ : Nat.Primes),
            fun _ _ h => Subtype.ext (congrArg (fun x : Nat.Primes => x.1) h)⟩
      have hsupp : ∀ p : Nat.Primes, p ∉ finP → g p t = 0 := by
        intro p hp
        have hnot : ¬ (Real.log (p.1 : ℝ) ≤ t) := by
          intro hle
          apply hp
          have hp_le : (p.1 : ℝ) ≤ Real.exp t :=
            (Real.log_le_iff_le_exp (by exact_mod_cast p.2.pos)).mp hle
          have hp_mem : p.1 ∈ Nat.primesBelow (⌊Real.exp t⌋₊ + 1) :=
            Nat.mem_primesBelow.mpr
              ⟨Nat.lt_succ_of_le ((Nat.le_floor_iff (Real.exp_nonneg t)).mpr hp_le), p.2⟩
          exact Finset.mem_map.mpr ⟨⟨p.1, hp_mem⟩, Finset.mem_attach _ _, rfl⟩
        simp [g, Set.mem_Ici, hnot]
      rw [tsum_eq_sum (s := finP) hsupp, tsum_eq_sum (s := finP) (fun p hp => by simp [hsupp p hp])]
      exact enorm_sum_le finP (fun p => g p t)
    refine ⟨(hS_meas.mul (measurable_const.mul measurable_id).exp).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    calc
      ∫⁻ t in Set.Ioi (0 : ℝ), ‖S t * Real.exp (-σ * t)‖ₑ
          ≤ ∫⁻ t in Set.Ioi (0 : ℝ), ∑' p : Nat.Primes, ‖g p t‖ₑ :=
            lintegral_mono hdom_enorm
      _ = ∑' p : Nat.Primes, ∫⁻ t in Set.Ioi (0 : ℝ), ‖g p t‖ₑ :=
            lintegral_tsum fun p => (hg_int p).aestronglyMeasurable.enorm
      _ = ∑' p : Nat.Primes, ENNReal.ofReal (∫ t in Set.Ioi (0 : ℝ), ‖g p t‖) := by
            refine tsum_congr fun p => ?_
            rw [← ofReal_integral_norm_eq_lintegral_enorm (hg_int p)]
      _ = ENNReal.ofReal (∑' p : Nat.Primes, ∫ t in Set.Ioi (0 : ℝ), ‖g p t‖) :=
            (ENNReal.ofReal_tsum_of_nonneg
              (fun p => integral_nonneg fun _ => norm_nonneg _) hsum_norm).symm
      _ < ⊤ := ENNReal.ofReal_lt_top
  refine ⟨hint_S, ?_⟩
  have hswap := integral_tsum_of_summable_integral_norm (μ := volume.restrict (Set.Ioi (0 : ℝ)))
    hg_int hsum_norm
  simp_rw [hpt, ← hswap, hg_val, ← tsum_mul_left]
  refine tsum_congr fun p => ?_
  field_simp [hσ.ne']

private lemma karamata_uniform_bound (c : ℕ → ℝ) (D₀ : ℝ) (hD₀ : 0 ≤ D₀)
    (hc : ∀ p : ℕ, p.Prime → |c p| ≤ D₀ / (p : ℝ)) (L : ℝ)
    (hF_lim : Tendsto (fun σ : ℝ => σ * ∫ t in Set.Ioi (0 : ℝ), primeStepFn c t * Real.exp (-σ * t))
      (𝓝[>] 0) (𝓝 L)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, |primeStepFn c t| ≤ M := by
  set S := primeStepFn c
  let F : ℝ → ℝ := fun σ => σ * ∫ t in Set.Ioi (0 : ℝ), S t * Real.exp (-σ * t)
  set C₁ : ℝ := D₀ * (Real.exp 1 * Real.log 4) + 1
  have hC₁_pos : 0 < C₁ := by
    have : 0 ≤ Real.exp 1 * Real.log 4 :=
      mul_nonneg (Real.exp_nonneg _) (Real.log_nonneg (by norm_num))
    positivity
  have hosc : ∀ {u v : ℝ}, 1 ≤ u → u ≤ v → |S v - S u| ≤ C₁ * Real.log (v / u) + C₁ / u :=
    fun hu huv => karamata_osc c D₀ hD₀ hc hu huv
  have hLaplace : ∀ {σ : ℝ}, 0 < σ →
      IntegrableOn (fun t : ℝ => S t * Real.exp (-σ * t)) (Set.Ioi (0 : ℝ)) :=
    fun hσ => (karamata_laplace_identity c D₀ hD₀ hc hσ).1
  have hev : ∀ᶠ σ in 𝓝[>] (0 : ℝ), |F σ - L| < 1 :=
    (Metric.tendsto_nhds.mp hF_lim) 1 zero_lt_one
  obtain ⟨δ, hδ, hF_bd⟩ := Metric.mem_nhdsWithin_iff.mp hev
  set T₀ : ℝ := max 2 (2 / δ)
  have hT₀_ge2 : 2 ≤ T₀ := le_max_left _ _
  let M_small : ℝ := ∑ p ∈ Nat.primesBelow (⌊Real.exp T₀⌋₊ + 1), |c p|
  have hM_small : ∀ t ≤ T₀, |S t| ≤ M_small := by
    intro t ht
    calc
      |S t| ≤ ∑ p ∈ Nat.primesBelow (⌊Real.exp t⌋₊ + 1), |c p| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ M_small := Finset.sum_le_sum_of_subset_of_nonneg
          (fun p hp => Nat.mem_primesBelow.mpr
            ⟨lt_of_lt_of_le (Nat.mem_primesBelow.mp hp).1
              (Nat.add_le_add_right (Nat.floor_mono (Real.exp_le_exp.mpr ht)) 1),
              (Nat.mem_primesBelow.mp hp).2⟩)
          (fun _ _ _ => abs_nonneg _)
  let M₀ : ℝ := ∑ p ∈ Nat.primesBelow (⌊Real.exp 1⌋₊ + 1), |c p|
  have hM₀ : ∀ t ≤ 1, |S t| ≤ M₀ := by
    intro t ht
    calc
      |S t| ≤ ∑ p ∈ Nat.primesBelow (⌊Real.exp t⌋₊ + 1), |c p| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ M₀ := Finset.sum_le_sum_of_subset_of_nonneg
          (fun p hp => Nat.mem_primesBelow.mpr
            ⟨lt_of_lt_of_le (Nat.mem_primesBelow.mp hp).1
              (Nat.add_le_add_right (Nat.floor_mono (Real.exp_le_exp.mpr ht)) 1),
              (Nat.mem_primesBelow.mp hp).2⟩)
          (fun _ _ _ => abs_nonneg _)
  let M₁ : ℝ := C₁ * ∫ r in Set.Ioi (0 : ℝ), (|Real.log r| + 1) * Real.exp (-r)
  have hbig : ∀ T : ℝ, T₀ ≤ T → |S T| ≤ 2 * (|L| + 1) + M₀ + 2 * M₁ := by
    intro T hT
    have hT2 : 2 ≤ T := le_trans hT₀_ge2 hT
    have hT_pos : 0 < T := by linarith
    set σ : ℝ := 1 / T
    have hσ_pos : 0 < σ := by positivity
    have hσ_lt_δ : σ < δ := by
      have h1 : 2 / δ ≤ T := le_trans (le_max_right _ _) hT
      have h2 : 2 / T ≤ δ := (div_le_iff₀ hT_pos).mpr (by rwa [div_le_iff₀ hδ, mul_comm] at h1)
      have h3 : 1 / T < 2 / T := div_lt_div_of_pos_right (by norm_num) hT_pos
      linarith
    have hFσ : |F σ| ≤ |L| + 1 := by
      have hmem : σ ∈ Metric.ball (0 : ℝ) δ ∩ Set.Ioi (0 : ℝ) :=
        ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hσ_pos]; exact hσ_lt_δ,
          Set.mem_Ioi.mpr hσ_pos⟩
      have hlt : |F σ - L| < 1 := hF_bd hmem
      have := abs_sub_abs_le_abs_sub (F σ) L
      linarith
    have hint_exp : IntegrableOn (fun t : ℝ => Real.exp (-σ * t)) (Set.Ioi (0 : ℝ)) :=
      integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hσ_pos) 0
    have hval_exp : σ * ∫ t in Set.Ioi (0 : ℝ), Real.exp (-σ * t) = 1 := by
      rw [integral_exp_mul_Ioi (neg_lt_zero.mpr hσ_pos) 0]
      simp only [mul_zero, Real.exp_zero]
      field_simp [hσ_pos.ne']
    have hint_diff : IntegrableOn (fun t : ℝ => (S T - S t) * Real.exp (-σ * t))
        (Set.Ioi (0 : ℝ)) := by
      have h1 : IntegrableOn (fun t : ℝ => S T * Real.exp (-σ * t)) (Set.Ioi (0 : ℝ)) :=
        hint_exp.const_mul (S T)
      have h2 := hLaplace hσ_pos
      exact (h1.sub h2).congr_fun (fun t _ => by simp [sub_mul]) measurableSet_Ioi
    have hdiff_eq : S T - F σ =
        σ * ∫ t in Set.Ioi (0 : ℝ), (S T - S t) * Real.exp (-σ * t) := by
      have h1 : S T = σ * ∫ t in Set.Ioi (0 : ℝ), S T * Real.exp (-σ * t) := by
        rw [integral_const_mul, ← mul_assoc, mul_comm σ (S T), mul_assoc, hval_exp, mul_one]
      conv_lhs => rw [h1]
      dsimp only [F]
      rw [← mul_sub, ← integral_sub (hint_exp.const_mul (S T)) (hLaplace hσ_pos)]
      congr 2; ext t; ring
    have hsplit_int :
        ∫ t in Set.Ioi (0 : ℝ), (S T - S t) * Real.exp (-σ * t) =
        (∫ t in Set.Ioc (0 : ℝ) 1, (S T - S t) * Real.exp (-σ * t)) +
        (∫ t in Set.Ioi (1 : ℝ), (S T - S t) * Real.exp (-σ * t)) := by
      rw [← setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hint_diff.mono_set Set.Ioc_subset_Ioi_self)
        (hint_diff.mono_set (Set.Ioi_subset_Ioi zero_le_one)),
        Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
    have hpart1 : |σ * ∫ t in Set.Ioc (0 : ℝ) 1, (S T - S t) * Real.exp (-σ * t)| ≤
        (1 / 2 : ℝ) * |S T| + M₀ / 2 := by
      rw [abs_mul, abs_of_pos hσ_pos]
      have hle : |∫ t in Set.Ioc (0 : ℝ) 1, (S T - S t) * Real.exp (-σ * t)| ≤
          ∫ _t in Set.Ioc (0 : ℝ) 1, (|S T| + M₀) := by
        calc
          |∫ t in Set.Ioc (0 : ℝ) 1, (S T - S t) * Real.exp (-σ * t)|
              ≤ ∫ t in Set.Ioc (0 : ℝ) 1, |(S T - S t) * Real.exp (-σ * t)| :=
                abs_integral_le_integral_abs
          _ ≤ ∫ _t in Set.Ioc (0 : ℝ) 1, (|S T| + M₀) := by
                apply setIntegral_mono_on (hint_diff.mono_set Set.Ioc_subset_Ioi_self).abs
                  (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc
                intro t ht
                rw [abs_mul, abs_of_pos (Real.exp_pos _)]
                have hexp1 : Real.exp (-σ * t) ≤ 1 :=
                  Real.exp_le_one_iff.mpr (by nlinarith [ht.1])
                have hsub1 : |S T - S t| ≤ |S T| + M₀ := by
                  calc |S T - S t| ≤ |S T| + |S t| := abs_sub _ _
                    _ ≤ |S T| + M₀ := by linarith [hM₀ t ht.2]
                calc |S T - S t| * Real.exp (-σ * t) ≤ (|S T| + M₀) * 1 :=
                      mul_le_mul hsub1 hexp1 (Real.exp_nonneg _) (by positivity)
                  _ = |S T| + M₀ := mul_one _
      have hconst : ∫ _t in Set.Ioc (0 : ℝ) 1, (|S T| + M₀) = |S T| + M₀ := by simp
      have hσ_half : σ ≤ 1 / 2 := by
        dsimp only [σ]; rw [div_le_div_iff₀ hT_pos (by norm_num)]; linarith
      have hM₀_nonneg : 0 ≤ M₀ := Finset.sum_nonneg fun _ _ => abs_nonneg _
      calc
        σ * |∫ t in Set.Ioc (0 : ℝ) 1, (S T - S t) * Real.exp (-σ * t)|
            ≤ σ * (|S T| + M₀) := mul_le_mul_of_nonneg_left (hconst ▸ hle) hσ_pos.le
        _ ≤ (1 / 2 : ℝ) * (|S T| + M₀) := mul_le_mul_of_nonneg_right hσ_half (by positivity)
        _ = (1 / 2 : ℝ) * |S T| + M₀ / 2 := by ring
    have hpart2 : |σ * ∫ t in Set.Ioi (1 : ℝ), (S T - S t) * Real.exp (-σ * t)| ≤ M₁ := by
      rw [abs_mul, abs_of_pos hσ_pos]
      let φ : ℝ → ℝ := fun r => T * r
      have himg : φ '' Set.Ioi (1 / T) = Set.Ioi (1 : ℝ) := by
        ext t
        constructor
        · rintro ⟨r, hr, rfl⟩
          simp only [φ, Set.mem_Ioi] at hr ⊢
          have := mul_lt_mul_of_pos_left hr hT_pos
          rwa [mul_one_div_cancel hT_pos.ne'] at this
        · intro ht
          refine ⟨t / T, div_lt_div_of_pos_right ht hT_pos,
            by simp [φ, mul_div_cancel₀ _ hT_pos.ne']⟩
      have hderiv : ∀ r ∈ Set.Ioi (1 / T), HasDerivWithinAt φ T (Set.Ioi (1 / T)) r := fun r _ => by
        simpa [φ] using ((hasDerivAt_id r).const_mul T).hasDerivWithinAt
      have hinj : Set.InjOn φ (Set.Ioi (1 / T)) := fun a _ b _ h => by
        dsimp only [φ] at h; exact mul_left_cancel₀ hT_pos.ne' h
      have hcov : ∫ t in Set.Ioi (1 : ℝ),
          C₁ * (|Real.log (t / T)| + 1) * Real.exp (-σ * t) =
          T * ∫ r in Set.Ioi (1 / T), C₁ * (|Real.log r| + 1) * Real.exp (-r) := by
        rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj,
          ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
        simp only [φ, smul_eq_mul, abs_of_pos hT_pos, mul_div_cancel_left₀ _ hT_pos.ne']
        have hσT : -σ * (T * r) = -r := by dsimp only [σ]; field_simp [hT_pos.ne']
        rw [hσT]
      have hint_dom_r : IntegrableOn
          (fun r : ℝ => C₁ * (|Real.log r| + 1) * Real.exp (-r)) (Set.Ioi (1 / T)) := by
        have h0 : IntegrableOn (fun r : ℝ => C₁ * ((|Real.log r| + 1) * Real.exp (-r)))
            (Set.Ioi (0 : ℝ)) := integrableOn_abs_log_add_one_mul_exp.const_mul C₁
        have h1 := h0.mono_set (Set.Ioi_subset_Ioi (by positivity : (0 : ℝ) ≤ 1 / T))
        simpa [mul_assoc] using h1
      have hint_dom_t : IntegrableOn
          (fun t : ℝ => C₁ * (|Real.log (t / T)| + 1) * Real.exp (-σ * t)) (Set.Ioi (1 : ℝ)) := by
        rw [← himg, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hderiv hinj]
        have hT_dom : IntegrableOn
            (fun r : ℝ => T * (C₁ * (|Real.log r| + 1) * Real.exp (-r))) (Set.Ioi (1 / T)) :=
          hint_dom_r.const_mul T
        refine hT_dom.congr_fun (fun r _ => ?_) measurableSet_Ioi
        simp only [φ, smul_eq_mul, abs_of_pos hT_pos, mul_div_cancel_left₀ _ hT_pos.ne']
        have hσT : -σ * (T * r) = -r := by dsimp only [σ]; field_simp [hT_pos.ne']
        rw [hσT]
      have hle1 : |∫ t in Set.Ioi (1 : ℝ), (S T - S t) * Real.exp (-σ * t)| ≤
          ∫ t in Set.Ioi (1 : ℝ), C₁ * (|Real.log (t / T)| + 1) * Real.exp (-σ * t) := by
        calc
          |∫ t in Set.Ioi (1 : ℝ), (S T - S t) * Real.exp (-σ * t)|
              ≤ ∫ t in Set.Ioi (1 : ℝ), |(S T - S t) * Real.exp (-σ * t)| :=
                abs_integral_le_integral_abs
          _ ≤ ∫ t in Set.Ioi (1 : ℝ), C₁ * (|Real.log (t / T)| + 1) * Real.exp (-σ * t) := by
                apply setIntegral_mono_on (hint_diff.mono_set (Set.Ioi_subset_Ioi zero_le_one)).abs
                  hint_dom_t measurableSet_Ioi
                intro t ht
                rw [abs_mul, abs_of_pos (Real.exp_pos _)]
                have ht1 : 1 ≤ t := le_of_lt ht
                have hosc_t : |S T - S t| ≤ C₁ * (|Real.log (t / T)| + 1) := by
                  rcases le_total T t with hTt | htT
                  · rw [abs_sub_comm]
                    have h1 := hosc (by linarith : (1 : ℝ) ≤ T) hTt
                    have h2 : C₁ / T ≤ C₁ := by rw [div_le_iff₀ hT_pos]; nlinarith
                    have h3 : Real.log (t / T) ≤ |Real.log (t / T)| := le_abs_self _
                    nlinarith
                  · have h1 := hosc ht1 htT
                    have h2 : C₁ / t ≤ C₁ := by
                      rw [div_le_iff₀ (lt_trans zero_lt_one ht)]; nlinarith
                    have hlog_inv : Real.log (T / t) = -Real.log (t / T) := by
                      rw [← Real.log_inv, inv_div]
                    have h3 : Real.log (T / t) ≤ |Real.log (t / T)| := by
                      rw [hlog_inv]; exact neg_le_abs _
                    nlinarith
                exact mul_le_mul_of_nonneg_right hosc_t (Real.exp_nonneg _)
      have hle2 : ∫ r in Set.Ioi (1 / T), C₁ * (|Real.log r| + 1) * Real.exp (-r) ≤ M₁ := by
        dsimp only [M₁]
        rw [← integral_const_mul]
        have h0 : IntegrableOn (fun r : ℝ => C₁ * ((|Real.log r| + 1) * Real.exp (-r)))
            (Set.Ioi (0 : ℝ)) := integrableOn_abs_log_add_one_mul_exp.const_mul C₁
        have hcongr : (fun r : ℝ => C₁ * (|Real.log r| + 1) * Real.exp (-r)) =
            (fun r : ℝ => C₁ * ((|Real.log r| + 1) * Real.exp (-r))) := by ext r; ring
        rw [hcongr]
        exact setIntegral_mono_set h0 (ae_of_all _ fun _ => by positivity)
          (Set.Ioi_subset_Ioi (by positivity : (0 : ℝ) ≤ 1 / T)).eventuallyLE
      have hσT1 : σ * T = 1 := by dsimp only [σ]; field_simp [hT_pos.ne']
      calc
        σ * |∫ t in Set.Ioi (1 : ℝ), (S T - S t) * Real.exp (-σ * t)|
            ≤ σ * (T * ∫ r in Set.Ioi (1 / T),
                C₁ * (|Real.log r| + 1) * Real.exp (-r)) := by
              rw [← hcov]; exact mul_le_mul_of_nonneg_left hle1 hσ_pos.le
        _ = ∫ r in Set.Ioi (1 / T), C₁ * (|Real.log r| + 1) * Real.exp (-r) := by
              rw [← mul_assoc, hσT1, one_mul]
        _ ≤ M₁ := hle2
    have htri : |S T - F σ| ≤ (1 / 2 : ℝ) * |S T| + M₀ / 2 + M₁ := by
      rw [hdiff_eq, hsplit_int, mul_add]
      exact (abs_add_le _ _).trans (add_le_add hpart1 hpart2)
    have hrev := abs_sub_abs_le_abs_sub (S T) (F σ)
    linarith
  refine ⟨max M_small (2 * (|L| + 1) + M₀ + 2 * M₁), ?_, fun t => ?_⟩
  · exact le_trans (Finset.sum_nonneg fun _ _ => abs_nonneg _) (le_max_left _ _)
  · rcases le_total t T₀ with ht | ht
    · exact (hM_small t ht).trans (le_max_left _ _)
    · exact (hbig t ht).trans (le_max_right _ _)

private lemma karamata_poly_limit (S : ℝ → ℝ) (hS_meas : Measurable S) (M : ℝ)
    (hS_le_M : ∀ t : ℝ, |S t| ≤ M) (L : ℝ)
    (hF_lim : Tendsto (fun σ : ℝ => σ * ∫ t in Set.Ioi (0 : ℝ), S t * Real.exp (-σ * t))
      (𝓝[>] 0) (𝓝 L)) (P : ℝ[X]) :
    Tendsto (fun σ : ℝ => σ * ∫ t in Set.Ioi (0 : ℝ),
        S t * Real.exp (-σ * t) * P.eval (Real.exp (-σ * t)))
      (𝓝[>] 0) (𝓝 (L * ∫ x in (0 : ℝ)..1, P.eval x)) := by
  let F : ℝ → ℝ := fun σ => σ * ∫ t in Set.Ioi (0 : ℝ), S t * Real.exp (-σ * t)
  let I_S : ℝ → (ℝ → ℝ) → ℝ := fun σ φ =>
    σ * ∫ t in Set.Ioi (0 : ℝ), S t * Real.exp (-σ * t) * φ (Real.exp (-σ * t))
  induction P using Polynomial.induction_on' with
    | add p q hp hq =>
      have hlin : ∀ σ : ℝ, 0 < σ →
          I_S σ (fun x => (p + q).eval x) =
          I_S σ (fun x => p.eval x) + I_S σ (fun x => q.eval x) := by
        intro σ hσ
        dsimp only [I_S]
        have hint_poly : ∀ r : ℝ[X],
            IntegrableOn (fun t : ℝ => S t * Real.exp (-σ * t) * r.eval (Real.exp (-σ * t)))
              (Set.Ioi (0 : ℝ)) := by
          intro r
          obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
            (r.continuous.continuousOn (s := Set.Icc (0 : ℝ) 1))
          have hdom : IntegrableOn (fun t : ℝ => (M * max B 0) * Real.exp (-σ * t))
              (Set.Ioi (0 : ℝ)) :=
            (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hσ) 0).const_mul _
          refine hdom.mono' ?_ ?_
          · exact ((hS_meas.mul (measurable_const.mul measurable_id).exp).mul
              (r.continuous.measurable.comp (measurable_const.mul measurable_id).exp)).aestronglyMeasurable
          · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
            have hx_mem : Real.exp (-σ * t) ∈ Set.Icc (0 : ℝ) 1 :=
              ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by nlinarith [Set.mem_Ioi.mp ht])⟩
            have hrx : |r.eval (Real.exp (-σ * t))| ≤ max B 0 :=
              le_trans (by simpa using hB _ hx_mem) (le_max_left _ _)
            rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
            have hM_nn : 0 ≤ M := le_trans (abs_nonneg (S 0)) (hS_le_M 0)
            calc
              |S t| * Real.exp (-σ * t) * |r.eval (Real.exp (-σ * t))|
                  ≤ M * Real.exp (-σ * t) * max B 0 := by
                    gcongr; exact hS_le_M t
              _ = M * max B 0 * Real.exp (-σ * t) := by ring
        rw [← mul_add, ← integral_add (hint_poly p) (hint_poly q)]
        congr 2; ext t; simp only [Polynomial.eval_add]; ring
      have hint_add : ∫ x in (0 : ℝ)..1, (p + q).eval x =
          (∫ x in (0 : ℝ)..1, p.eval x) + ∫ x in (0 : ℝ)..1, q.eval x := by
        simp only [Polynomial.eval_add]
        exact intervalIntegral.integral_add
          (p.continuous.intervalIntegrable 0 1) (q.continuous.intervalIntegrable 0 1)
      rw [hint_add, mul_add]
      exact (hp.add hq).congr'
        (by filter_upwards [self_mem_nhdsWithin] with σ hσ using (hlin σ hσ).symm)
    | monomial k a =>
      have hmon : ∀ σ : ℝ, 0 < σ →
          I_S σ (fun x => (Polynomial.monomial k a).eval x) =
          (a / ((k : ℝ) + 1)) * F (((k : ℝ) + 1) * σ) := by
        intro σ hσ
        dsimp only [I_S, F]
        have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        have hcongr : (fun t : ℝ => S t * Real.exp (-σ * t) * (a * (Real.exp (-σ * t)) ^ k)) =
            (fun t : ℝ => a * (S t * Real.exp (-(((k : ℝ) + 1) * σ) * t))) := by
          ext t
          rw [← Real.exp_nat_mul]
          have : Real.exp (-σ * t) * Real.exp ((k : ℝ) * (-σ * t)) =
              Real.exp (-(((k : ℝ) + 1) * σ) * t) := by
            rw [← Real.exp_add]; congr 1; ring
          calc
            S t * Real.exp (-σ * t) * (a * Real.exp ((k : ℝ) * (-σ * t)))
                = a * (S t * (Real.exp (-σ * t) * Real.exp ((k : ℝ) * (-σ * t)))) := by ring
            _ = a * (S t * Real.exp (-(((k : ℝ) + 1) * σ) * t)) := by rw [this]
        simp only [Polynomial.eval_monomial]
        rw [hcongr, integral_const_mul]
        field_simp [hk1.ne']
      have hint_mon : ∫ x in (0 : ℝ)..1, (Polynomial.monomial k a).eval x = a / ((k : ℝ) + 1) := by
        simp only [Polynomial.eval_monomial, intervalIntegral.integral_const_mul, integral_pow]
        ring
      rw [hint_mon]
      have hscale : Tendsto (fun σ : ℝ => ((k : ℝ) + 1) * σ) (𝓝[>] 0) (𝓝[>] 0) := by
        have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · have h0 : Tendsto (fun σ : ℝ => ((k : ℝ) + 1) * σ) (𝓝 0) (𝓝 0) := by
            simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).const_mul ((k : ℝ) + 1)
          exact h0.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with σ hσ using mul_pos hk1 hσ
      have hlim_k : Tendsto (fun σ : ℝ => (a / ((k : ℝ) + 1)) * F (((k : ℝ) + 1) * σ))
          (𝓝[>] 0) (𝓝 (L * (a / ((k : ℝ) + 1)))) := by
        rw [mul_comm L]
        exact (hF_lim.comp hscale).const_mul (a / ((k : ℝ) + 1))
      exact hlim_k.congr'
        (by filter_upwards [self_mem_nhdsWithin] with σ hσ using (hmon σ hσ).symm)

private lemma karamata_window_limit (S : ℝ → ℝ) (hS_meas : Measurable S)
    (M : ℝ) (hM_nonneg : 0 ≤ M) (hS_le_M : ∀ t : ℝ, |S t| ≤ M) (L : ℝ)
    (hF_lim : Tendsto (fun σ : ℝ => σ * ∫ t in Set.Ioi (0 : ℝ), S t * Real.exp (-σ * t))
      (𝓝[>] 0) (𝓝 L)) (lam : ℝ) (hlam : 1 < lam) :
    Tendsto (fun T : ℝ => (1 / ((lam - 1) * T)) * ∫ t in T..(lam * T), S t) atTop (𝓝 L) := by
  let I_S : ℝ → (ℝ → ℝ) → ℝ := fun σ φ =>
    σ * ∫ t in Set.Ioi (0 : ℝ), S t * Real.exp (-σ * t) * φ (Real.exp (-σ * t))
  have hIS_poly : ∀ P : ℝ[X],
      Tendsto (fun σ : ℝ => I_S σ (fun x => P.eval x)) (𝓝[>] 0)
        (𝓝 (L * ∫ x in (0 : ℝ)..1, P.eval x)) :=
    karamata_poly_limit S hS_meas M hS_le_M L hF_lim
  set a : ℝ := Real.exp (-lam)
  set b : ℝ := Real.exp (-1)
  have ha_pos : 0 < a := Real.exp_pos _
  have hab : a < b := Real.exp_lt_exp.mpr (by linarith)
  have hb_lt1 : b < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  let g : ℝ → ℝ := fun x => if x ∈ Set.Icc a b then x⁻¹ else 0
  have hg_int : ∫ x in Set.Ioo (0 : ℝ) 1, g x = lam - 1 := by
    have hsub : Set.Icc a b ⊆ Set.Ioo (0 : ℝ) 1 := fun x hx =>
      ⟨lt_of_lt_of_le ha_pos hx.1, lt_of_le_of_lt hx.2 hb_lt1⟩
    have h1 : g = Set.indicator (Set.Icc a b) (fun x : ℝ => x⁻¹) := by
      ext x; simp [g, Set.indicator]
    rw [h1, setIntegral_indicator measurableSet_Icc, Set.inter_eq_right.mpr hsub,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab.le,
      integral_inv_of_pos ha_pos (lt_trans ha_pos hab)]
    simp only [a, b]
    rw [Real.log_div (Real.exp_pos _).ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp]
    ring
  have hIS_g : ∀ σ : ℝ, 0 < σ →
      I_S σ g = σ * ∫ t in (1 / σ)..(lam / σ), S t := by
    intro σ hσ
    dsimp only [I_S]
    congr 1
    have h1_le : 1 / σ ≤ lam / σ := div_le_div_of_nonneg_right hlam.le hσ.le
    rw [intervalIntegral.integral_of_le h1_le, ← integral_Icc_eq_integral_Ioc]
    have hind : ∀ t ∈ Set.Ioi (0 : ℝ),
        S t * Real.exp (-σ * t) * g (Real.exp (-σ * t)) =
        Set.indicator (Set.Icc (1 / σ) (lam / σ)) S t := by
      intro t _
      have hiff : Real.exp (-σ * t) ∈ Set.Icc a b ↔ t ∈ Set.Icc (1 / σ) (lam / σ) := by
        simp only [Set.mem_Icc, a, b, Real.exp_le_exp]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨(div_le_iff₀ hσ).mpr (by linarith), (le_div_iff₀ hσ).mpr (by linarith)⟩
        · rintro ⟨h1, h2⟩
          exact ⟨by linarith [(le_div_iff₀ hσ).mp h2], by linarith [(div_le_iff₀ hσ).mp h1]⟩
      by_cases ht : t ∈ Set.Icc (1 / σ) (lam / σ)
      · rw [Set.indicator_of_mem ht]
        simp only [g, if_pos (hiff.mpr ht)]
        rw [mul_assoc, mul_inv_cancel₀ (Real.exp_pos _).ne', mul_one]
      · rw [Set.indicator_of_notMem ht]
        simp only [g, if_neg (mt hiff.mp ht), mul_zero]
    have hinter : Set.Ioi (0 : ℝ) ∩ Set.Icc (1 / σ) (lam / σ) = Set.Icc (1 / σ) (lam / σ) :=
      Set.inter_eq_right.mpr fun t ht => lt_of_lt_of_le (by positivity : (0 : ℝ) < 1 / σ) ht.1
    rw [setIntegral_congr_fun measurableSet_Ioi hind, setIntegral_indicator measurableSet_Icc,
      hinter]
  have hIS_g_lim : Tendsto (fun σ : ℝ => I_S σ g) (𝓝[>] 0) (𝓝 (L * (lam - 1))) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    set K : ℝ := M + |L| + 1
    have hK_pos : 0 < K := by positivity
    set δ : ℝ := min (a / 4) (min ((1 - b) / 4) (ε * a / (16 * K)))
    have hδ_pos : 0 < δ := by
      have h1 : 0 < 1 - b := by linarith
      positivity
    have hδ_err : 4 * δ / a ≤ ε / (4 * K) := by
      have h1 : δ ≤ ε * a / (16 * K) := le_trans (min_le_right _ _) (min_le_right _ _)
      rw [div_le_iff₀ ha_pos]
      calc 4 * δ ≤ 4 * (ε * a / (16 * K)) := by linarith
        _ = ε / (4 * K) * a := by field_simp [hK_pos.ne']; ring
    let h : ℝ → ℝ := fun x =>
      min 1 (max 0 ((x - (a - δ)) / δ)) *
      min 1 (max 0 (((b + δ) - x) / δ)) *
      (max (a / 2) x)⁻¹
    have hh_cont : ContinuousOn h (Set.Icc (0 : ℝ) 1) := by
      apply Continuous.continuousOn
      refine Continuous.mul (Continuous.mul ?_ ?_) ?_
      · fun_prop
      · fun_prop
      · refine Continuous.inv₀ (by fun_prop) fun x => ?_
        exact ne_of_gt (lt_of_lt_of_le (by positivity : 0 < a / 2) (le_max_left _ _))
    have hh_eq_g : ∀ x : ℝ, x ∉ Set.Icc (a - δ) a → x ∉ Set.Icc b (b + δ) → h x = g x := by
      intro x hx1 hx2
      by_cases hxb : x ∈ Set.Icc a b
      · have h1 : min 1 (max 0 ((x - (a - δ)) / δ)) = 1 := by
          have : 1 ≤ (x - (a - δ)) / δ := by rw [one_le_div hδ_pos]; linarith [hxb.1]
          rw [max_eq_right (by linarith), min_eq_left this]
        have h2 : min 1 (max 0 (((b + δ) - x) / δ)) = 1 := by
          have : 1 ≤ ((b + δ) - x) / δ := by rw [one_le_div hδ_pos]; linarith [hxb.2]
          rw [max_eq_right (by linarith), min_eq_left this]
        have h3 : max (a / 2) x = x := max_eq_right (by linarith [hxb.1])
        simp only [h, g, h1, h2, h3, if_pos hxb, one_mul]
      · have hxb_not : x ∉ Set.Icc a b := hxb
        simp only [g, if_neg hxb_not]
        rw [Set.mem_Icc, not_and_or] at hxb
        rcases hxb with hlt_a | hgt_b
        · have hlt : x < a - δ := by
            by_contra hge
            exact hx1 ⟨not_lt.mp hge, le_of_lt (not_le.mp hlt_a)⟩
          have h1 : min 1 (max 0 ((x - (a - δ)) / δ)) = 0 := by
            have : (x - (a - δ)) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ_pos.le
            rw [max_eq_left this, min_eq_right zero_le_one]
          simp only [h, h1, zero_mul]
        · have hgt : b + δ < x := by
            by_contra hle
            exact hx2 ⟨le_of_lt (not_le.mp hgt_b), not_lt.mp hle⟩
          have h2 : min 1 (max 0 (((b + δ) - x) / δ)) = 0 := by
            have : ((b + δ) - x) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ_pos.le
            rw [max_eq_left this, min_eq_right zero_le_one]
          simp only [h, h2, mul_zero, zero_mul]
    have hh_diff_bd : ∀ x : ℝ, |h x - g x| ≤ 2 / a := by
      intro x
      have h1_nn : 0 ≤ min 1 (max 0 ((x - (a - δ)) / δ)) := le_min zero_le_one (le_max_left _ _)
      have h1_le : min 1 (max 0 ((x - (a - δ)) / δ)) ≤ 1 := min_le_left _ _
      have h2_nn : 0 ≤ min 1 (max 0 (((b + δ) - x) / δ)) := le_min zero_le_one (le_max_left _ _)
      have h2_le : min 1 (max 0 (((b + δ) - x) / δ)) ≤ 1 := min_le_left _ _
      have h3_pos : a / 2 ≤ max (a / 2) x := le_max_left _ _
      have h3_inv : (max (a / 2) x)⁻¹ ≤ 2 / a := by
        rw [show (2 : ℝ) / a = (a / 2)⁻¹ by field_simp [ha_pos.ne']]
        exact inv_anti₀ (by positivity) h3_pos
      have hh_nn : 0 ≤ h x := by
        dsimp only [h]
        exact mul_nonneg (mul_nonneg h1_nn h2_nn) (inv_nonneg.mpr (by linarith))
      have hh_le : h x ≤ 2 / a := by
        dsimp only [h]
        calc
          min 1 (max 0 ((x - (a - δ)) / δ)) * min 1 (max 0 (((b + δ) - x) / δ)) *
              (max (a / 2) x)⁻¹
              ≤ 1 * 1 * (2 / a) := by
                gcongr
          _ = 2 / a := by ring
      have hg_nn : 0 ≤ g x := by
        dsimp only [g]; split_ifs with hx
        · exact inv_nonneg.mpr (le_trans ha_pos.le hx.1)
        · exact le_rfl
      have hg_le : g x ≤ 2 / a := by
        dsimp only [g]; split_ifs with hx
        · calc x⁻¹ ≤ a⁻¹ := inv_anti₀ ha_pos hx.1
            _ ≤ 2 / a := by rw [inv_eq_one_div]; gcongr; norm_num
        · positivity
      rw [abs_le]; constructor <;> linarith
    obtain ⟨P, hP⟩ := exists_polynomial_near_of_continuousOn 0 1 h hh_cont (ε / (4 * K)) (by positivity)
    have hg_int' : IntegrableOn g (Set.Ioo (0 : ℝ) 1) := by
      have hsub : Set.Icc a b ⊆ Set.Ioo (0 : ℝ) 1 := fun x hx =>
        ⟨lt_of_lt_of_le ha_pos hx.1, lt_of_le_of_lt hx.2 hb_lt1⟩
      have hinv_c : ContinuousOn (fun x : ℝ => x⁻¹) (Set.Icc a b) :=
        continuousOn_inv₀.mono fun x hx => ne_of_gt (lt_of_lt_of_le ha_pos hx.1)
      have h1 : g = Set.indicator (Set.Icc a b) (fun x : ℝ => x⁻¹) := by
        ext x; simp [g, Set.indicator]
      rw [h1, integrableOn_indicator_iff measurableSet_Icc, Set.inter_eq_left.mpr hsub]
      exact hinv_c.integrableOn_compact isCompact_Icc
    have hP_int : IntegrableOn (fun x => P.eval x) (Set.Ioo (0 : ℝ) 1) :=
      (P.continuous.continuousOn.integrableOn_compact isCompact_Icc).mono_set
        Set.Ioo_subset_Icc_self
    have hh_int : IntegrableOn h (Set.Ioo (0 : ℝ) 1) :=
      (hh_cont.integrableOn_compact isCompact_Icc).mono_set Set.Ioo_subset_Icc_self
    have hL1 : ∫ x in Set.Ioo (0 : ℝ) 1, |P.eval x - g x| ≤ ε / (2 * K) := by
      let E : Set ℝ := Set.Icc (a - δ) a ∪ Set.Icc b (b + δ)
      have hE_meas : MeasurableSet E := measurableSet_Icc.union measurableSet_Icc
      have hdom_hg : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
          |h x - g x| ≤ Set.indicator E (fun _ => 2 / a) x := by
        intro x _
        by_cases hx : x ∈ E
        · rw [Set.indicator_of_mem hx]; exact hh_diff_bd x
        · rw [Set.indicator_of_notMem hx]
          simp only [E, Set.mem_union, not_or] at hx
          rw [hh_eq_g x hx.1 hx.2, sub_self, abs_zero]
      have hint_hg : ∫ x in Set.Ioo (0 : ℝ) 1, |h x - g x| ≤ 4 * δ / a := by
        have hint_ind : IntegrableOn (Set.indicator E (fun _ : ℝ => 2 / a)) (Set.Ioo (0 : ℝ) 1) :=
          (integrableOn_const (hs := measure_Ioo_lt_top.ne)).indicator hE_meas
        calc
          ∫ x in Set.Ioo (0 : ℝ) 1, |h x - g x|
              ≤ ∫ x in Set.Ioo (0 : ℝ) 1, Set.indicator E (fun _ => 2 / a) x :=
                setIntegral_mono_on (hh_int.sub hg_int').abs hint_ind measurableSet_Ioo hdom_hg
          _ = (volume (Set.Ioo (0 : ℝ) 1 ∩ E)).toReal * (2 / a) := by
                rw [setIntegral_indicator hE_meas, setIntegral_const, smul_eq_mul,
                  Measure.real_def]
          _ ≤ (2 * δ) * (2 / a) := by
                have hvol : volume (Set.Ioo (0 : ℝ) 1 ∩ E) ≤ ENNReal.ofReal (2 * δ) := by
                  calc
                    volume (Set.Ioo (0 : ℝ) 1 ∩ E) ≤ volume E :=
                      measure_mono Set.inter_subset_right
                    _ ≤ volume (Set.Icc (a - δ) a) + volume (Set.Icc b (b + δ)) :=
                      measure_union_le _ _
                    _ = ENNReal.ofReal δ + ENNReal.ofReal δ := by
                      simp [Real.volume_Icc]
                    _ = ENNReal.ofReal (2 * δ) := by
                      rw [← ENNReal.ofReal_add hδ_pos.le hδ_pos.le]; ring_nf
                have hreal : (volume (Set.Ioo (0 : ℝ) 1 ∩ E)).toReal ≤ 2 * δ := by
                  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol
                  rwa [ENNReal.toReal_ofReal (by positivity)] at h
                gcongr
          _ = 4 * δ / a := by ring
      have hint_Ph : ∫ x in Set.Ioo (0 : ℝ) 1, |P.eval x - h x| ≤ ε / (4 * K) := by
        calc
          ∫ x in Set.Ioo (0 : ℝ) 1, |P.eval x - h x|
              ≤ ∫ _x in Set.Ioo (0 : ℝ) 1, ε / (4 * K) := by
                apply setIntegral_mono_on (hP_int.sub hh_int).abs
                  (integrableOn_const (hs := measure_Ioo_lt_top.ne)) measurableSet_Ioo
                intro x hx
                exact (hP x (Set.Ioo_subset_Icc_self hx)).le
          _ = ε / (4 * K) := by simp
      have htri_int : ∫ x in Set.Ioo (0 : ℝ) 1, |P.eval x - g x| ≤
          (∫ x in Set.Ioo (0 : ℝ) 1, |P.eval x - h x|) +
          (∫ x in Set.Ioo (0 : ℝ) 1, |h x - g x|) := by
        have h1i : IntegrableOn (fun x => |P.eval x - h x|) (Set.Ioo (0 : ℝ) 1) :=
          (hP_int.sub hh_int).abs
        have h2i : IntegrableOn (fun x => |h x - g x|) (Set.Ioo (0 : ℝ) 1) :=
          (hh_int.sub hg_int').abs
        have h3i : IntegrableOn (fun x => |P.eval x - g x|) (Set.Ioo (0 : ℝ) 1) :=
          (hP_int.sub hg_int').abs
        rw [← integral_add h1i h2i]
        apply setIntegral_mono_on h3i (h1i.add h2i) measurableSet_Ioo
        intro x _
        simpa using abs_sub_le (P.eval x) (h x) (g x)
      have hhalf : ε / (4 * K) + ε / (4 * K) = ε / (2 * K) := by ring
      linarith [htri_int, hint_Ph, hint_hg, hδ_err, hhalf]
    have hIS_diff : ∀ σ : ℝ, 0 < σ → |I_S σ (fun x => P.eval x) - I_S σ g| ≤ M * (ε / (2 * K)) := by
      intro σ hσ
      obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (P.continuous.continuousOn (s := Set.Icc (0 : ℝ) 1))
      have hg_meas : Measurable g := by
        have h1 : g = Set.indicator (Set.Icc a b) (fun x : ℝ => x⁻¹) := by
          ext x; simp [g, Set.indicator]
        rw [h1]
        exact measurable_inv.indicator measurableSet_Icc
      have hint_P : IntegrableOn
          (fun t : ℝ => S t * Real.exp (-σ * t) * P.eval (Real.exp (-σ * t))) (Set.Ioi (0 : ℝ)) := by
        have hdom : IntegrableOn (fun t : ℝ => (M * max B 0) * Real.exp (-σ * t)) (Set.Ioi (0 : ℝ)) :=
          (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hσ) 0).const_mul _
        refine hdom.mono' ?_ ?_
        · exact ((hS_meas.mul (measurable_const.mul measurable_id).exp).mul
            (P.continuous.measurable.comp (measurable_const.mul measurable_id).exp)).aestronglyMeasurable
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          have hx_mem : Real.exp (-σ * t) ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by nlinarith [Set.mem_Ioi.mp ht])⟩
          have hPx : |P.eval (Real.exp (-σ * t))| ≤ max B 0 :=
            le_trans (by simpa using hB _ hx_mem) (le_max_left _ _)
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
          calc
            |S t| * Real.exp (-σ * t) * |P.eval (Real.exp (-σ * t))|
                ≤ M * Real.exp (-σ * t) * max B 0 := by
                  gcongr; exact hS_le_M t
            _ = M * max B 0 * Real.exp (-σ * t) := by ring
      have hint_g : IntegrableOn
          (fun t : ℝ => S t * Real.exp (-σ * t) * g (Real.exp (-σ * t))) (Set.Ioi (0 : ℝ)) := by
        have hdom : IntegrableOn (fun t : ℝ => (M * (1 / a)) * Real.exp (-σ * t)) (Set.Ioi (0 : ℝ)) :=
          (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hσ) 0).const_mul _
        refine hdom.mono' ?_ ?_
        · exact ((hS_meas.mul (measurable_const.mul measurable_id).exp).mul
            (hg_meas.comp (measurable_const.mul measurable_id).exp)).aestronglyMeasurable
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
          have hgx : |g (Real.exp (-σ * t))| ≤ 1 / a := by
            dsimp only [g]; split_ifs with hx
            · rw [abs_of_nonneg (inv_nonneg.mpr (le_trans ha_pos.le hx.1)), one_div]
              exact inv_anti₀ ha_pos hx.1
            · rw [abs_zero]; positivity
          calc
            |S t| * Real.exp (-σ * t) * |g (Real.exp (-σ * t))|
                ≤ M * Real.exp (-σ * t) * (1 / a) := by gcongr; exact hS_le_M t
            _ = M * (1 / a) * Real.exp (-σ * t) := by ring
      have hint_cov : IntegrableOn
          (fun t : ℝ => Real.exp (-σ * t) * |P.eval (Real.exp (-σ * t)) - g (Real.exp (-σ * t))|)
          (Set.Ioi (0 : ℝ)) := by
        have hdom : IntegrableOn (fun t : ℝ => (max B 0 + 1 / a) * Real.exp (-σ * t))
            (Set.Ioi (0 : ℝ)) :=
          (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hσ) 0).const_mul _
        refine hdom.mono' ?_ ?_
        · exact ((measurable_const.mul measurable_id).exp.mul
            ((P.continuous.measurable.sub hg_meas).abs.comp
              (measurable_const.mul measurable_id).exp)).aestronglyMeasurable
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (abs_nonneg _))]
          have hx_mem : Real.exp (-σ * t) ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by nlinarith [Set.mem_Ioi.mp ht])⟩
          have hPx : |P.eval (Real.exp (-σ * t))| ≤ max B 0 :=
            le_trans (by simpa using hB _ hx_mem) (le_max_left _ _)
          have hgx : |g (Real.exp (-σ * t))| ≤ 1 / a := by
            dsimp only [g]; split_ifs with hx
            · rw [abs_of_nonneg (inv_nonneg.mpr (le_trans ha_pos.le hx.1)), one_div]
              exact inv_anti₀ ha_pos hx.1
            · rw [abs_zero]; positivity
          have hsub : |P.eval (Real.exp (-σ * t)) - g (Real.exp (-σ * t))| ≤ max B 0 + 1 / a :=
            (abs_sub _ _).trans (add_le_add hPx hgx)
          calc
            Real.exp (-σ * t) * |P.eval (Real.exp (-σ * t)) - g (Real.exp (-σ * t))|
                ≤ Real.exp (-σ * t) * (max B 0 + 1 / a) := by gcongr
            _ = (max B 0 + 1 / a) * Real.exp (-σ * t) := by ring
      dsimp only [I_S]
      rw [← mul_sub, ← integral_sub hint_P hint_g, abs_mul, abs_of_pos hσ]
      calc
        σ * |∫ t in Set.Ioi (0 : ℝ),
            (S t * Real.exp (-σ * t) * P.eval (Real.exp (-σ * t)) -
              S t * Real.exp (-σ * t) * g (Real.exp (-σ * t)))|
            ≤ σ * ∫ t in Set.Ioi (0 : ℝ),
                |S t * Real.exp (-σ * t) * P.eval (Real.exp (-σ * t)) -
                  S t * Real.exp (-σ * t) * g (Real.exp (-σ * t))| :=
              mul_le_mul_of_nonneg_left abs_integral_le_integral_abs hσ.le
        _ ≤ σ * ∫ t in Set.Ioi (0 : ℝ),
                M * (Real.exp (-σ * t) * |P.eval (Real.exp (-σ * t)) - g (Real.exp (-σ * t))|) := by
              apply mul_le_mul_of_nonneg_left _ hσ.le
              apply setIntegral_mono_on (hint_P.sub hint_g).abs (hint_cov.const_mul M)
                measurableSet_Ioi
              intro t _
              dsimp only [Pi.sub_apply]
              have hfac : S t * Real.exp (-σ * t) * P.eval (Real.exp (-σ * t)) -
                  S t * Real.exp (-σ * t) * g (Real.exp (-σ * t)) =
                  S t * (Real.exp (-σ * t) * (P.eval (Real.exp (-σ * t)) - g (Real.exp (-σ * t)))) := by
                ring
              rw [hfac, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
              gcongr
              exact hS_le_M t
        _ = M * (σ * ∫ t in Set.Ioi (0 : ℝ),
                Real.exp (-σ * t) * |P.eval (Real.exp (-σ * t)) - g (Real.exp (-σ * t))|) := by
              rw [integral_const_mul]; ring
        _ = M * ∫ x in Set.Ioo (0 : ℝ) 1, |P.eval x - g x| :=
              congrArg (M * ·) (integral_Ioo_zero_one_eq_exp_mul hσ (fun x => |P.eval x - g x|)).symm
        _ ≤ M * (ε / (2 * K)) := mul_le_mul_of_nonneg_left hL1 hM_nonneg
    have hL_diff : |L * (∫ x in (0 : ℝ)..1, P.eval x) - L * (lam - 1)| ≤
        |L| * (ε / (2 * K)) := by
      rw [← mul_sub, abs_mul]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg L)
      rw [← hg_int, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
        ← integral_sub hP_int hg_int']
      exact abs_integral_le_integral_abs.trans hL1
    have hevP : ∀ᶠ σ in 𝓝[>] (0 : ℝ),
        |I_S σ (fun x => P.eval x) - L * ∫ x in (0 : ℝ)..1, P.eval x| < ε / 3 :=
      (Metric.tendsto_nhds.mp (hIS_poly P)) (ε / 3) (by positivity)
    filter_upwards [self_mem_nhdsWithin, hevP] with σ hσ hPσ
    rw [Real.dist_eq]
    have h1 := hIS_diff σ hσ
    have hMK : (M + |L|) * (ε / (2 * K)) ≤ ε / 2 := by
      have hle : M + |L| ≤ K := by dsimp only [K]; linarith
      calc
        (M + |L|) * (ε / (2 * K)) ≤ K * (ε / (2 * K)) := by gcongr
        _ = ε / 2 := by field_simp [hK_pos.ne']
    have htri : |I_S σ g - L * (lam - 1)| ≤
        |I_S σ g - I_S σ (fun x => P.eval x)| +
        |I_S σ (fun x => P.eval x) - L * ∫ x in (0 : ℝ)..1, P.eval x| +
        |L * (∫ x in (0 : ℝ)..1, P.eval x) - L * (lam - 1)| := by
      have h1' := abs_sub_le (I_S σ g) (I_S σ (fun x => P.eval x)) (L * (lam - 1))
      have h2' := abs_sub_le (I_S σ (fun x => P.eval x))
        (L * ∫ x in (0 : ℝ)..1, P.eval x) (L * (lam - 1))
      linarith
    rw [abs_sub_comm (I_S σ g) (I_S σ (fun x => P.eval x))] at htri
    linarith
  have hinv_T : Tendsto (fun T : ℝ => 1 / T) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · exact tendsto_const_nhds.div_atTop tendsto_id
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT using
        Set.mem_Ioi.mpr (by positivity)
  have hdiv : Tendsto (fun T : ℝ => I_S (1 / T) g / (lam - 1)) atTop (𝓝 L) := by
    have h1 := (hIS_g_lim.comp hinv_T).div_const (lam - 1)
    rwa [mul_div_cancel_right₀ L (sub_ne_zero.mpr hlam.ne')] at h1
  refine hdiv.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  rw [hIS_g (1 / T) (by positivity)]
  have h1 : 1 / (1 / T) = T := by field_simp [hT.ne']
  have h2 : lam / (1 / T) = lam * T := by field_simp [hT.ne']
  rw [h1, h2]
  field_simp [hT.ne', (sub_ne_zero.mpr hlam.ne')]

/-- **Karamata's slow-oscillation Tauberian theorem** for prime Dirichlet series:
if `|c p| ≤ D₀ / p` for primes `p` and `∑'_p c p * p^(-σ) → L` as `σ → 0⁺`, then
`∑_{p < N} c p → L` as `N → ∞`. -/
private theorem karamata_prime_tauberian
    (c : ℕ → ℝ) (D₀ : ℝ) (hD₀ : 0 ≤ D₀)
    (hc : ∀ p : ℕ, p.Prime → |c p| ≤ D₀ / (p : ℝ))
    (L : ℝ)
    (hlim : Tendsto (fun σ : ℝ => ∑' p : Nat.Primes, c p.1 * (p.1 : ℝ) ^ (-σ))
      (𝓝[>] 0) (𝓝 L)) :
    Tendsto (fun N : ℕ => ∑ p ∈ Nat.primesBelow N, c p) atTop (𝓝 L) := by
  set S := primeStepFn c
  have hS_meas : Measurable S := measurable_primeStepFn c
  set C₁ : ℝ := D₀ * (Real.exp 1 * Real.log 4) + 1
  have hC₁_pos : 0 < C₁ := by
    have : 0 ≤ Real.exp 1 * Real.log 4 :=
      mul_nonneg (Real.exp_nonneg _) (Real.log_nonneg (by norm_num))
    positivity
  have hosc : ∀ {u v : ℝ}, 1 ≤ u → u ≤ v → |S v - S u| ≤ C₁ * Real.log (v / u) + C₁ / u :=
    fun hu huv => karamata_osc c D₀ hD₀ hc hu huv
  have hF_lim : Tendsto (fun σ : ℝ => σ * ∫ t in Set.Ioi (0 : ℝ), S t * Real.exp (-σ * t))
      (𝓝[>] 0) (𝓝 L) := by
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    exact (karamata_laplace_identity c D₀ hD₀ hc hσ).2.symm
  obtain ⟨M, hM_nonneg, hS_le_M⟩ := karamata_uniform_bound c D₀ hD₀ hc L hF_lim
  have hwindow : ∀ lam : ℝ, 1 < lam →
      Tendsto (fun T : ℝ => (1 / ((lam - 1) * T)) * ∫ t in T..(lam * T), S t) atTop (𝓝 L) :=
    karamata_window_limit S hS_meas M hM_nonneg hS_le_M L hF_lim
  -- Recover `S T → L`
  have hS_lim : Tendsto S atTop (𝓝 L) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    set lam : ℝ := Real.exp (ε / (4 * C₁))
    have hlam : 1 < lam := Real.one_lt_exp_iff.mpr (by positivity)
    have hlog_lam : C₁ * Real.log lam = ε / 4 := by
      simp only [lam, Real.log_exp]
      field_simp [hC₁_pos.ne']
    have hev_win : ∀ᶠ T : ℝ in atTop,
        |(1 / ((lam - 1) * T)) * (∫ t in T..(lam * T), S t) - L| < ε / 3 :=
      (Metric.tendsto_nhds.mp (hwindow lam hlam)) (ε / 3) (by positivity)
    filter_upwards [eventually_ge_atTop (max 1 (4 * C₁ / ε)), hev_win] with T hT hwin
    have hT1 : 1 ≤ T := le_trans (le_max_left _ _) hT
    have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one hT1
    have hCT : C₁ / T ≤ ε / 4 := by
      have h1 : 4 * C₁ / ε ≤ T := le_trans (le_max_right _ _) hT
      rw [div_le_iff₀ hT_pos]
      have h2 := (div_le_iff₀ hε).mp h1
      linarith
    have hT_le : T ≤ lam * T := by nlinarith
    have hint_S_int : IntervalIntegrable S volume T (lam * T) := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT_le]
      refine (integrableOn_const (C := M) (hs := measure_Ioc_lt_top.ne)).mono'
        hS_meas.aestronglyMeasurable ?_
      filter_upwards with t
      exact hS_le_M t
    have hdiff_win : S T - (1 / ((lam - 1) * T)) * ∫ t in T..(lam * T), S t =
        (1 / ((lam - 1) * T)) * ∫ t in T..(lam * T), (S T - S t) := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const hint_S_int,
        intervalIntegral.integral_const, smul_eq_mul]
      have hsub : lam * T - T = (lam - 1) * T := by ring
      rw [hsub]
      have hlam1 : lam - 1 ≠ 0 := sub_ne_zero.mpr hlam.ne'
      field_simp [hlam1, hT_pos.ne']
    have hdiff_bd : |S T - (1 / ((lam - 1) * T)) * ∫ t in T..(lam * T), S t| ≤
        C₁ * Real.log lam + C₁ / T := by
      rw [hdiff_win, abs_mul, abs_of_pos (by positivity : 0 < 1 / ((lam - 1) * T))]
      have hint_abs : |∫ t in T..(lam * T), (S T - S t)| ≤
          ∫ _t in T..(lam * T), (C₁ * Real.log lam + C₁ / T) := by
        rw [intervalIntegral.integral_of_le hT_le, intervalIntegral.integral_of_le hT_le]
        calc
          |∫ t in Set.Ioc T (lam * T), (S T - S t)|
              ≤ ∫ t in Set.Ioc T (lam * T), |S T - S t| := abs_integral_le_integral_abs
          _ ≤ ∫ _t in Set.Ioc T (lam * T), (C₁ * Real.log lam + C₁ / T) := by
                apply setIntegral_mono_on
                  ((intervalIntegrable_const.sub hint_S_int).1.abs)
                  (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc
                intro t ht
                rw [abs_sub_comm]
                have h1 := hosc hT1 ht.1.le
                have h2 : Real.log (t / T) ≤ Real.log lam :=
                  Real.log_le_log (div_pos (lt_trans hT_pos ht.1) hT_pos)
                    ((div_le_iff₀ hT_pos).mpr ht.2)
                nlinarith
      rw [intervalIntegral.integral_const, smul_eq_mul] at hint_abs
      have hsub : lam * T - T = (lam - 1) * T := by ring
      rw [hsub] at hint_abs
      have hden_pos : 0 < (lam - 1) * T := by positivity
      calc
        1 / ((lam - 1) * T) * |∫ t in T..(lam * T), (S T - S t)|
            ≤ 1 / ((lam - 1) * T) * ((lam - 1) * T * (C₁ * Real.log lam + C₁ / T)) :=
              mul_le_mul_of_nonneg_left hint_abs (by positivity)
        _ = C₁ * Real.log lam + C₁ / T := by
              rw [← mul_assoc, one_div_mul_cancel hden_pos.ne', one_mul]
    rw [Real.dist_eq]
    have htri := abs_sub_le (S T) ((1 / ((lam - 1) * T)) * ∫ t in T..(lam * T), S t) L
    linarith
  have hlogN : Tendsto (fun N : ℕ => Real.log ((N - 1 : ℕ) : ℝ)) atTop atTop := by
    have h1 : Tendsto (fun N : ℕ => ((N - 1 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_sub_atTop_nat 1)
    exact Real.tendsto_log_atTop.comp h1
  refine (hS_lim.comp hlogN).congr' ?_
  filter_upwards [eventually_ge_atTop 2] with N hN
  dsimp only [Function.comp_apply, S, primeStepFn]
  have hN1_pos : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := by
    have : 0 < N - 1 := by omega
    exact_mod_cast this
  rw [Real.exp_log hN1_pos, Nat.floor_natCast, Nat.sub_add_cancel (by omega)]

end Tauberian

/- ### Stage 2: Real Dedekind zeta comparison at `s → 1⁺` -/

section DedekindZetaComparison

variable (K : Type*) [Field K] [NumberField K]

/-- Number of integral ideals of `𝓞 K` with absolute norm `n`. -/
private noncomputable def idealNormCount (n : ℕ) : ℕ :=
  Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n}

private lemma idealNormCount_one : idealNormCount K 1 = 1 := by
  dsimp only [idealNormCount]
  have huniq : Unique {I : Ideal (𝓞 K) // Ideal.absNorm I = 1} :=
    { default := ⟨⊤, Ideal.absNorm_top⟩
      uniq := fun ⟨I, hI⟩ => Subtype.ext (Ideal.absNorm_eq_one_iff.mp hI) }
  exact Nat.card_unique

/-- Multiplicativity of `idealNormCount K` on coprime positive integers. -/
private lemma idealNormCount_mul_of_coprime {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hcop : m.Coprime n) :
    idealNormCount K (m * n) = idealNormCount K m * idealNormCount K n := by
  dsimp only [idealNormCount]
  rw [← Nat.card_prod]
  refine Nat.card_congr ?_
  have hspan_top : Ideal.span {(m : 𝓞 K)} ⊔ Ideal.span {(n : 𝓞 K)} = ⊤ := by
    have hcopZ : IsCoprime (m : 𝓞 K) (n : 𝓞 K) := by
      have := hcop.isCoprime.map (Int.castRingHom (𝓞 K))
      simpa using this
    rw [Ideal.eq_top_iff_one]
    obtain ⟨u, v, huv⟩ := hcopZ
    have hu : u * (m : 𝓞 K) ∈ Ideal.span {(m : 𝓞 K)} :=
      Ideal.mul_mem_left _ u (Ideal.subset_span rfl)
    have hv : v * (n : 𝓞 K) ∈ Ideal.span {(n : 𝓞 K)} :=
      Ideal.mul_mem_left _ v (Ideal.subset_span rfl)
    rw [← huv]
    exact Ideal.add_mem _ (Ideal.mem_sup_left hu) (Ideal.mem_sup_right hv)
  have hdecomp : ∀ (L : Ideal (𝓞 K)), Ideal.absNorm L = m * n →
      Ideal.absNorm (L ⊔ Ideal.span {(m : 𝓞 K)}) = m ∧
      Ideal.absNorm (L ⊔ Ideal.span {(n : 𝓞 K)}) = n ∧
      (L ⊔ Ideal.span {(m : 𝓞 K)}) * (L ⊔ Ideal.span {(n : 𝓞 K)}) = L := by
    intro L hL
    set I := L ⊔ Ideal.span {(m : 𝓞 K)}
    set J := L ⊔ Ideal.span {(n : 𝓞 K)}
    have hIJ_top : I ⊔ J = ⊤ := by
      rw [eq_top_iff, ← hspan_top]
      exact sup_le (le_trans le_sup_right le_sup_left) (le_trans le_sup_right le_sup_right)
    have hIJ_eq : I * J = L := by
      apply le_antisymm
      · dsimp only [I, J]
        rw [Ideal.sup_mul, Ideal.mul_sup, Ideal.mul_sup]
        refine sup_le (sup_le Ideal.mul_le_left Ideal.mul_le_left)
          (sup_le Ideal.mul_le_right ?_)
        rw [Ideal.span_singleton_mul_span_singleton, ← Nat.cast_mul, ← hL]
        exact Ideal.span_singleton_absNorm_le L
      · rw [Ideal.mul_eq_inf_of_isCoprime (Ideal.isCoprime_iff_sup_eq.mpr hIJ_top)]
        exact le_inf le_sup_left le_sup_left
    have hmul : Ideal.absNorm I * Ideal.absNorm J = m * n := by
      rw [← map_mul, hIJ_eq, hL]
    have hI_dvd_pow : Ideal.absNorm I ∣ m ^ Module.finrank ℤ (𝓞 K) := by
      rw [← Ideal.absNorm_span_natCast]
      exact Ideal.absNorm_dvd_absNorm_of_le le_sup_right
    have hJ_dvd_pow : Ideal.absNorm J ∣ n ^ Module.finrank ℤ (𝓞 K) := by
      rw [← Ideal.absNorm_span_natCast]
      exact Ideal.absNorm_dvd_absNorm_of_le le_sup_right
    have hI_cop_n : (Ideal.absNorm I).Coprime n :=
      (hcop.pow_left _).coprime_dvd_left hI_dvd_pow
    have hJ_cop_m : (Ideal.absNorm J).Coprime m :=
      (hcop.symm.pow_left _).coprime_dvd_left hJ_dvd_pow
    have hI_dvd_m : Ideal.absNorm I ∣ m :=
      hI_cop_n.dvd_of_dvd_mul_right ⟨Ideal.absNorm J, hmul.symm⟩
    have hJ_dvd_n : Ideal.absNorm J ∣ n :=
      hJ_cop_m.dvd_of_dvd_mul_left ⟨Ideal.absNorm I, by
        rw [mul_comm (Ideal.absNorm J)]; exact hmul.symm⟩
    have hI_le : Ideal.absNorm I ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hI_dvd_m
    have hJ_le : Ideal.absNorm J ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hJ_dvd_n
    have hI_eq : Ideal.absNorm I = m := by
      have hpos : 0 < m * n := Nat.mul_pos (Nat.pos_of_ne_zero hm) (Nat.pos_of_ne_zero hn)
      have hJ_pos : 0 < Ideal.absNorm J := by
        by_contra h0; simp only [Nat.not_lt, Nat.le_zero] at h0; rw [h0, mul_zero] at hmul; omega
      by_contra hne
      have : Ideal.absNorm I * Ideal.absNorm J < m * n :=
        Nat.mul_lt_mul_of_lt_of_le' (lt_of_le_of_ne hI_le hne) hJ_le hJ_pos
      omega
    have hJ_eq : Ideal.absNorm J = n := by
      have hI_pos : 0 < Ideal.absNorm I := by rw [hI_eq]; exact Nat.pos_of_ne_zero hm
      by_contra hne
      have : Ideal.absNorm I * Ideal.absNorm J < m * n :=
        Nat.mul_lt_mul_of_le_of_lt' hI_le (lt_of_le_of_ne hJ_le hne) hI_pos
      omega
    exact ⟨hI_eq, hJ_eq, hIJ_eq⟩
  refine
    { toFun := fun ⟨L, hL⟩ =>
        (⟨L ⊔ Ideal.span {(m : 𝓞 K)}, (hdecomp L hL).1⟩,
         ⟨L ⊔ Ideal.span {(n : 𝓞 K)}, (hdecomp L hL).2.1⟩)
      invFun := fun ⟨⟨I, hI⟩, ⟨J, hJ⟩⟩ =>
        ⟨I * J, by rw [map_mul, hI, hJ]⟩
      left_inv := fun ⟨L, hL⟩ => Subtype.ext (hdecomp L hL).2.2
      right_inv := fun ⟨⟨I, hI⟩, ⟨J, hJ⟩⟩ => ?_ }
  have hmI : Ideal.span {(m : 𝓞 K)} ≤ I := hI ▸ Ideal.span_singleton_absNorm_le I
  have hnJ : Ideal.span {(n : 𝓞 K)} ≤ J := hJ ▸ Ideal.span_singleton_absNorm_le J
  ext1 <;> ext1 <;> dsimp only
  · apply le_antisymm
    · exact sup_le Ideal.mul_le_left hmI
    · have htop : J ⊔ Ideal.span {(m : 𝓞 K)} = ⊤ := by
        rw [eq_top_iff, ← hspan_top]
        exact sup_le le_sup_right (le_trans hnJ le_sup_left)
      calc
        I = I * ⊤ := (Ideal.mul_top I).symm
        _ = I * (J ⊔ Ideal.span {(m : 𝓞 K)}) := by rw [htop]
        _ = I * J ⊔ I * Ideal.span {(m : 𝓞 K)} := Ideal.mul_sup _ _ _
        _ ≤ I * J ⊔ Ideal.span {(m : 𝓞 K)} := sup_le_sup_left Ideal.mul_le_right _
  · apply le_antisymm
    · exact sup_le Ideal.mul_le_right hnJ
    · have htop : I ⊔ Ideal.span {(n : 𝓞 K)} = ⊤ := by
        rw [eq_top_iff, ← hspan_top]
        exact sup_le (le_trans hmI le_sup_left) le_sup_right
      calc
        J = ⊤ * J := (Ideal.top_mul J).symm
        _ = (I ⊔ Ideal.span {(n : 𝓞 K)}) * J := by rw [htop]
        _ = I * J ⊔ Ideal.span {(n : 𝓞 K)} * J := Ideal.sup_mul _ _ _
        _ ≤ I * J ⊔ Ideal.span {(n : 𝓞 K)} := sup_le_sup_left Ideal.mul_le_left _

private lemma normalizedFactors_ideal_pow {P : Ideal (𝓞 K)} (hP : Prime P) (k : ℕ) :
    UniqueFactorizationMonoid.normalizedFactors (P ^ k) = Multiset.replicate k P := by
  have hnormP : normalize P = P := by
    have hassoc : Associated (normalize P) P := normalize_associated P
    obtain ⟨u, hu⟩ := hassoc
    have hu1 : (u : Ideal (𝓞 K)) = 1 := by
      rw [Ideal.one_eq_top]; exact Ideal.isUnit_iff.mp u.isUnit
    rw [hu1, mul_one] at hu
    exact hu
  rw [UniqueFactorizationMonoid.normalizedFactors_pow,
    UniqueFactorizationMonoid.normalizedFactors_irreducible hP.irreducible, hnormP,
    Multiset.nsmul_singleton]

private lemma normalizedFactors_finset_prod_count {s : Finset (Ideal (𝓞 K))}
    (hs : ∀ P ∈ s, Prime P) (e : Ideal (𝓞 K) → ℕ) {Q : Ideal (𝓞 K)} (hQ : Q ∈ s) :
    (UniqueFactorizationMonoid.normalizedFactors (∏ P ∈ s, P ^ e P)).count Q = e Q := by
  induction s using Finset.induction_on with
  | empty => exact absurd hQ (Finset.notMem_empty _)
  | insert A s hAs ih =>
    have hA : Prime A := hs A (Finset.mem_insert_self A s)
    have hs' : ∀ P ∈ s, Prime P := fun P hP => hs P (Finset.mem_insert_of_mem hP)
    have hprod_ne : (∏ P ∈ s, P ^ e P) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro P hP
      exact pow_ne_zero _ (hs' P hP).ne_zero
    rw [Finset.prod_insert hAs,
      UniqueFactorizationMonoid.normalizedFactors_mul (pow_ne_zero _ hA.ne_zero) hprod_ne,
      Multiset.count_add, normalizedFactors_ideal_pow K hA (e A), Multiset.count_replicate]
    by_cases hQA : Q = A
    · subst hQA
      have hnot : Q ∉ UniqueFactorizationMonoid.normalizedFactors (∏ P ∈ s, P ^ e P) := by
        intro hmem
        have hdvd : Q ∣ ∏ P ∈ s, P ^ e P :=
          UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hmem
        obtain ⟨P, hPs, hQP⟩ := (hA.dvd_finsetProd_iff _).mp hdvd
        have hQP1 : Q ∣ P := hA.dvd_of_dvd_pow hQP
        have hP : Prime P := hs' P hPs
        have hassoc : Associated Q P := by
          obtain ⟨c, hc⟩ := hQP1
          rcases hP.irreducible.isUnit_or_isUnit hc with hQu | hcu
          · exact absurd hQu hA.not_isUnit
          · exact ⟨hcu.unit, hc.symm⟩
        obtain ⟨u, hu⟩ := hassoc
        have hu1 : (u : Ideal (𝓞 K)) = 1 := by
          rw [Ideal.one_eq_top]; exact Ideal.isUnit_iff.mp u.isUnit
        have hQP_eq : Q = P := by rw [hu1, mul_one] at hu; exact hu
        exact hAs (hQP_eq ▸ hPs)
      rw [if_pos rfl, Multiset.count_eq_zero.mpr hnot, add_zero]
    · rw [if_neg (Ne.symm hQA), zero_add]
      exact ih hs' ((Finset.mem_insert.mp hQ).resolve_left hQA)

/-- Local Euler factor identity at a rational prime `p`:
`∑'_k a_K(p^k) * (p^k)^(-s) = ∏_{𝔭 | p} (1 - N(𝔭)^(-s))⁻¹`. -/
private lemma local_euler_factor_eq {p : ℕ} (hp : p.Prime) {s : ℝ} (hs : 1 < s) :
    letI : Fintype ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) :=
      (Algebra.QuasiFinite.finite_primesOver (Ideal.span {(p : ℤ)})).fintype
    ∑' k : ℕ, (idealNormCount K (p ^ k) : ℝ) * ((p ^ k : ℕ) : ℝ) ^ (-s) =
      ∏ 𝔭 : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K),
        (1 - (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s))⁻¹ := by
  let : Fintype ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) :=
    (Algebra.QuasiFinite.finite_primesOver (Ideal.span {(p : ℤ)})).fintype
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hterm_lt1 : ∀ 𝔭 : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K),
      (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s) < 1 := by
    intro 𝔭
    have : 𝔭.1.IsPrime := 𝔭.2.1
    have : 𝔭.1.LiesOver (Ideal.span {(p : ℤ)}) := 𝔭.2.2
    have hnorm := Ideal.pow_inertiaDeg p 𝔭.1
    have hf_pos : 0 < 𝔭.1.inertiaDeg ℤ := Ideal.inertiaDeg_pos 𝔭.1 ℤ
    have h1 : 1 < Ideal.absNorm 𝔭.1 := by
      rw [← hnorm]; exact one_lt_pow₀ hp.one_lt hf_pos.ne'
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast h1) (by linarith)
  have hgeom : ∀ 𝔭 : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K),
      (1 - (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s))⁻¹ =
        ∑' e : ℕ, ((Ideal.absNorm 𝔭.1 : ℝ) ^ (-s)) ^ e := fun 𝔭 =>
    (tsum_geometric_of_lt_one (by positivity) (hterm_lt1 𝔭)).symm
  have hsumm : ∀ 𝔭 : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K),
      Summable (fun e : ℕ => ((Ideal.absNorm 𝔭.1 : ℝ) ^ (-s)) ^ e) := fun 𝔭 =>
    summable_geometric_of_lt_one (by positivity) (hterm_lt1 𝔭)
  let Sfin : Finset (Ideal (𝓞 K)) :=
    ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)).toFinset
  have hSfin_mem : ∀ P : Ideal (𝓞 K), P ∈ Sfin ↔ P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 K) :=
    fun P => Set.mem_toFinset
  have hSfin_prime : ∀ P ∈ Sfin, Prime P := by
    intro P hP
    rw [hSfin_mem] at hP
    have : P.IsPrime := hP.1
    have : P.LiesOver (Ideal.span {(p : ℤ)}) := hP.2
    have hne : P ≠ ⊥ := by
      intro hbot
      have hnorm := Ideal.pow_inertiaDeg p P
      rw [hbot, Ideal.absNorm_bot] at hnorm
      exact (pow_ne_zero _ hp.ne_zero) hnorm
    exact Ideal.prime_of_isPrime hne hP.1
  let eS : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K) ≃ ↥Sfin :=
    Equiv.subtypeEquivRight (fun P => (hSfin_mem P).symm)
  have hpt := finset_prod_tsum_of_nonneg Sfin
    (fun P e => ((Ideal.absNorm P : ℝ) ^ (-s)) ^ e)
    (fun _ _ _ => by positivity)
    (fun P hP => hsumm ⟨P, (hSfin_mem P).mp hP⟩)
  -- Bijection `Φ : (↥Sfin → ℕ) → Σ k, {I // absNorm I = p ^ k}`
  let Φ : (↥Sfin → ℕ) → Σ k : ℕ, {I : Ideal (𝓞 K) // Ideal.absNorm I = p ^ k} := fun e =>
    ⟨∑ 𝔭 : ↥Sfin, 𝔭.1.inertiaDeg ℤ * e 𝔭,
      ⟨∏ 𝔭 : ↥Sfin, 𝔭.1 ^ e 𝔭, by
        rw [map_prod, ← Finset.prod_pow_eq_pow_sum]
        refine Finset.prod_congr rfl fun 𝔭 _ => ?_
        have hmem := (hSfin_mem 𝔭.1).mp 𝔭.2
        have : 𝔭.1.IsPrime := hmem.1
        have : 𝔭.1.LiesOver (Ideal.span {(p : ℤ)}) := hmem.2
        rw [map_pow, ← Ideal.pow_inertiaDeg p 𝔭.1, ← pow_mul]⟩⟩
  have hΦ_bij : Function.Bijective Φ := by
    constructor
    · intro e₁ e₂ heq
      have hprod_eq : (∏ 𝔭 : ↥Sfin, 𝔭.1 ^ e₁ 𝔭) = (∏ 𝔭 : ↥Sfin, 𝔭.1 ^ e₂ 𝔭) :=
        congrArg (fun x => x.2.1) heq
      ext 𝔭
      let e₁' : Ideal (𝓞 K) → ℕ := fun P => if hP : P ∈ Sfin then e₁ ⟨P, hP⟩ else 0
      let e₂' : Ideal (𝓞 K) → ℕ := fun P => if hP : P ∈ Sfin then e₂ ⟨P, hP⟩ else 0
      have h1 : (∏ 𝔮 : ↥Sfin, 𝔮.1 ^ e₁ 𝔮) = ∏ P ∈ Sfin, P ^ e₁' P := by
        rw [← Finset.prod_attach Sfin (fun P => P ^ e₁' P)]
        refine Finset.prod_congr rfl fun 𝔮 _ => ?_
        simp [e₁', 𝔮.2]
      have h2 : (∏ 𝔮 : ↥Sfin, 𝔮.1 ^ e₂ 𝔮) = ∏ P ∈ Sfin, P ^ e₂' P := by
        rw [← Finset.prod_attach Sfin (fun P => P ^ e₂' P)]
        refine Finset.prod_congr rfl fun 𝔮 _ => ?_
        simp [e₂', 𝔮.2]
      have hc1 := normalizedFactors_finset_prod_count K hSfin_prime e₁' 𝔭.2
      have hc2 := normalizedFactors_finset_prod_count K hSfin_prime e₂' 𝔭.2
      rw [← h1, hprod_eq, h2, hc2] at hc1
      simpa [e₁', e₂', 𝔭.2] using hc1.symm
    · rintro ⟨k, ⟨I, hI⟩⟩
      have hI_ne_bot : I ≠ ⊥ := by
        intro hbot
        rw [hbot, Ideal.absNorm_bot] at hI
        exact pow_ne_zero k hp.ne_zero hI.symm
      let e : ↥Sfin → ℕ := fun 𝔭 =>
        (UniqueFactorizationMonoid.normalizedFactors I).count 𝔭.1
      refine ⟨e, ?_⟩
      have hfac_mem : ∀ 𝔮 ∈ UniqueFactorizationMonoid.normalizedFactors I, 𝔮 ∈ Sfin := by
        intro 𝔮 h𝔮
        rw [hSfin_mem]
        have h𝔮_prime : Prime 𝔮 := UniqueFactorizationMonoid.prime_of_normalized_factor 𝔮 h𝔮
        have h𝔮_isPrime : 𝔮.IsPrime := Ideal.isPrime_of_prime h𝔮_prime
        have h𝔮_dvd : 𝔮 ∣ I := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors h𝔮
        have hp_mem : (p : 𝓞 K) ∈ 𝔮 := by
          have hpk_mem : ((p : 𝓞 K) ^ k) ∈ 𝔮 := by
            rw [← Nat.cast_pow, ← hI]
            exact (Ideal.dvd_iff_le.mp h𝔮_dvd) (Ideal.absNorm_mem I)
          exact h𝔮_isPrime.mem_of_pow_mem k hpk_mem
        have hp_max : (Ideal.span {(p : ℤ)}).IsMaximal := by
          have : Fact p.Prime := ⟨hp⟩
          exact Int.ideal_span_isMaximal_of_prime p
        have hcomap_ne_top : 𝔮.comap (algebraMap ℤ (𝓞 K)) ≠ ⊤ :=
          (h𝔮_isPrime.comap (algebraMap ℤ (𝓞 K))).ne_top
        have hle : Ideal.span {(p : ℤ)} ≤ 𝔮.comap (algebraMap ℤ (𝓞 K)) := by
          rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap]
          simpa using hp_mem
        exact ⟨h𝔮_isPrime, ⟨hp_max.eq_of_le hcomap_ne_top hle⟩⟩
      have hprod_I : ∏ 𝔭 : ↥Sfin, 𝔭.1 ^ e 𝔭 = I := by
        have hassoc := UniqueFactorizationMonoid.prod_normalizedFactors hI_ne_bot
        have hI_eq : (UniqueFactorizationMonoid.normalizedFactors I).prod = I := by
          obtain ⟨u, hu⟩ := hassoc
          have hu1 : (u : Ideal (𝓞 K)) = 1 := by
            rw [Ideal.one_eq_top]; exact Ideal.isUnit_iff.mp u.isUnit
          rw [hu1, mul_one] at hu
          exact hu
        rw [← hI_eq, multiset_prod_eq_finset_prod_count _ Sfin hfac_mem,
          ← Finset.prod_attach Sfin]
        rfl
      have hk_eq : ∑ 𝔭 : ↥Sfin, 𝔭.1.inertiaDeg ℤ * e 𝔭 = k := by
        have h1 : p ^ (∑ 𝔭 : ↥Sfin, 𝔭.1.inertiaDeg ℤ * e 𝔭) = p ^ k := by
          rw [← hI, ← hprod_I, map_prod, ← Finset.prod_pow_eq_pow_sum]
          refine Finset.prod_congr rfl fun 𝔭 _ => ?_
          have hmem := (hSfin_mem 𝔭.1).mp 𝔭.2
          have : 𝔭.1.IsPrime := hmem.1
          have : 𝔭.1.LiesOver (Ideal.span {(p : ℤ)}) := hmem.2
          rw [map_pow, ← Ideal.pow_inertiaDeg p 𝔭.1, ← pow_mul]
        exact Nat.pow_right_injective hp.two_le h1
      cases hk_eq
      exact Sigma.ext rfl (heq_of_eq (Subtype.ext hprod_I))
  have hΦ_term : ∀ e : ↥Sfin → ℕ,
      (∏ 𝔭 : ↥Sfin, ((Ideal.absNorm 𝔭.1 : ℝ) ^ (-s)) ^ (e 𝔭)) =
      ((p ^ (Φ e).1 : ℕ) : ℝ) ^ (-s) := by
    intro e
    dsimp only [Φ]
    rw [Nat.cast_pow, ← Real.rpow_natCast_mul hp_pos.le, Nat.cast_sum,
      Finset.sum_mul, Real.rpow_sum_of_pos hp_pos]
    refine Finset.prod_congr rfl fun 𝔭 _ => ?_
    have hmem := (hSfin_mem 𝔭.1).mp 𝔭.2
    have : 𝔭.1.IsPrime := hmem.1
    have : 𝔭.1.LiesOver (Ideal.span {(p : ℤ)}) := hmem.2
    rw [← Ideal.pow_inertiaDeg p 𝔭.1, Nat.cast_pow, ← Real.rpow_natCast (p : ℝ),
      ← Real.rpow_mul hp_pos.le, ← Real.rpow_natCast _ (e 𝔭), ← Real.rpow_mul hp_pos.le]
    congr 1; push_cast; ring
  have hsumm_sigma : Summable (fun x : Σ k : ℕ, {I : Ideal (𝓞 K) // Ideal.absNorm I = p ^ k} =>
      ((p ^ x.1 : ℕ) : ℝ) ^ (-s)) := by
    rw [← (Equiv.ofBijective Φ hΦ_bij).summable_iff]
    exact hpt.1.congr hΦ_term
  have hprod_Sfin :
      ∏ 𝔭 : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K),
        (1 - (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s))⁻¹ =
      ∏ P ∈ Sfin, ∑' e : ℕ, ((Ideal.absNorm P : ℝ) ^ (-s)) ^ e := by
    simp_rw [hgeom]
    have h1 := Equiv.prod_comp eS
      (fun 𝔭 : ↥Sfin => ∑' e : ℕ, ((Ideal.absNorm 𝔭.1 : ℝ) ^ (-s)) ^ e)
    exact h1.trans (Finset.prod_coe_sort Sfin (fun P => ∑' e : ℕ, ((Ideal.absNorm P : ℝ) ^ (-s)) ^ e))
  rw [hprod_Sfin, hpt.2]
  simp_rw [hΦ_term]
  have hreidx := (Equiv.ofBijective Φ hΦ_bij).tsum_eq
    (fun x : Σ k : ℕ, {I : Ideal (𝓞 K) // Ideal.absNorm I = p ^ k} =>
      ((p ^ x.1 : ℕ) : ℝ) ^ (-s))
  change ∑' k : ℕ, (idealNormCount K (p ^ k) : ℝ) * ((p ^ k : ℕ) : ℝ) ^ (-s) =
    ∑' c : ↥Sfin → ℕ, ((p ^ ((Equiv.ofBijective Φ hΦ_bij) c).1 : ℕ) : ℝ) ^ (-s)
  rw [hreidx, hsumm_sigma.tsum_sigma' (fun k => by
      have : Finite {I : Ideal (𝓞 K) // Ideal.absNorm I = p ^ k} :=
        Ideal.finite_setOfPred_absNorm_eq (p ^ k)
      exact Summable.of_finite)]
  refine tsum_congr fun k => ?_
  have : Finite {I : Ideal (𝓞 K) // Ideal.absNorm I = p ^ k} :=
    Ideal.finite_setOfPred_absNorm_eq (p ^ k)
  let : Fintype {I : Ideal (𝓞 K) // Ideal.absNorm I = p ^ k} := Fintype.ofFinite _
  rw [tsum_fintype]
  dsimp only
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
  rfl

/-- Number of prime ideals of `𝓞 K` above `p` is at most `Module.finrank ℤ (𝓞 K)`. -/
private lemma card_primesOver_le_finrank {p : ℕ} (hp : p.Prime) :
    letI : Fintype ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) :=
      (Algebra.QuasiFinite.finite_primesOver (Ideal.span {(p : ℤ)})).fintype
    Fintype.card ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) ≤ Module.finrank ℤ (𝓞 K) := by
  let : Fintype ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) :=
    (Algebra.QuasiFinite.finite_primesOver (Ideal.span {(p : ℤ)})).fintype
  have : Fact p.Prime := ⟨hp⟩
  have : (Ideal.span {(p : ℤ)}).IsPrime :=
    (Int.ideal_span_isMaximal_of_prime p).isPrime
  have hsum := Ideal.sum_ramification_inertia_eq_finrank (Ideal.span {(p : ℤ)}) (𝓞 K)
  rw [← hsum, Fintype.card_eq_sum_ones]
  refine Finset.sum_le_sum fun 𝔭 _ => ?_
  have : 𝔭.1.IsPrime := 𝔭.2.1
  have : 𝔭.1.LiesOver (Ideal.span {(p : ℤ)}) := 𝔭.2.2
  have he : 1 ≤ 𝔭.1.ramificationIdx ℤ :=
    Nat.one_le_iff_ne_zero.mpr (Ideal.ramificationIdx_pos 𝔭.1 ℤ).ne'
  have hf : 1 ≤ 𝔭.1.inertiaDeg ℤ :=
    Nat.one_le_iff_ne_zero.mpr (Ideal.inertiaDeg_pos 𝔭.1 ℤ).ne'
  exact Nat.mul_pos he hf

/-- For a prime `p`, the ideals of norm `p` are precisely the primes above `p` of norm `p`. -/
private lemma idealNormCount_prime_eq_card_filter {p : ℕ} (hp : p.Prime) :
    letI : Fintype ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) :=
      (Algebra.QuasiFinite.finite_primesOver (Ideal.span {(p : ℤ)})).fintype
    idealNormCount K p =
      (Finset.univ.filter (fun 𝔭 : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K) =>
        Ideal.absNorm 𝔭.1 = p)).card := by
  let : Fintype ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) :=
    (Algebra.QuasiFinite.finite_primesOver (Ideal.span {(p : ℤ)})).fintype
  dsimp only [idealNormCount]
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  refine Nat.card_congr ?_
  refine
    { toFun := fun ⟨I, hI⟩ =>
        ⟨⟨I, ?_, ?_⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hI⟩⟩
      invFun := fun x => ⟨x.1.1, (Finset.mem_filter.mp x.2).2⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
  · exact Ideal.isPrime_of_irreducible_absNorm (hI ▸ (Nat.irreducible_iff_nat_prime p).mpr hp)
  · exact ⟨by
      rw [Ideal.under_def]
      simpa [hI] using Ideal.span_singleton_absNorm (I := I) (hI ▸ hp)⟩

/-- For a number field `K`, the real Dedekind zeta series converges for `s > 1`, matches
`(NumberField.dedekindZeta K s).re`, and its logarithm splits as
`∑'_p a_K(p) p^(-s) + ∑'_p err_K(p, s)` where the error converges as `s → 1⁺`. -/
private lemma dedekindZeta_log_decomp :
    ∃ err : Nat.Primes → ℝ → ℝ,
      (∀ s : ℝ, 1 < s →
        Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else (idealNormCount K n : ℝ) * (n : ℝ) ^ (-s)) ∧
        Summable (fun p : Nat.Primes => (idealNormCount K p.1 : ℝ) * (p.1 : ℝ) ^ (-s)) ∧
        Summable (fun p : Nat.Primes => err p s) ∧
        0 < ∑' n : ℕ, (if n = 0 then (0 : ℝ) else (idealNormCount K n : ℝ) * (n : ℝ) ^ (-s)) ∧
        (((∑' n : ℕ, (if n = 0 then (0 : ℝ) else (idealNormCount K n : ℝ) * (n : ℝ) ^ (-s)) : ℝ) : ℂ) =
          NumberField.dedekindZeta K (s : ℂ)) ∧
        Real.log (∑' n : ℕ, (if n = 0 then (0 : ℝ) else (idealNormCount K n : ℝ) * (n : ℝ) ^ (-s))) =
          (∑' p : Nat.Primes, (idealNormCount K p.1 : ℝ) * (p.1 : ℝ) ^ (-s)) +
          (∑' p : Nat.Primes, err p s)) ∧
      (∃ E_K : ℝ, Tendsto (fun s : ℝ => ∑' p : Nat.Primes, err p s) (𝓝[>] 1) (𝓝 E_K)) := by
  let fK : ℝ → ℕ → ℝ := fun s n =>
    if n = 0 then 0 else (idealNormCount K n : ℝ) * (n : ℝ) ^ (-s)
  let err : Nat.Primes → ℝ → ℝ := fun p s =>
    letI : Fintype ((Ideal.span {(p.1 : ℤ)}).primesOver (𝓞 K)) :=
      (Algebra.QuasiFinite.finite_primesOver (Ideal.span {(p.1 : ℤ)})).fintype
    (∑ 𝔭 : (Ideal.span {(p.1 : ℤ)}).primesOver (𝓞 K),
      -Real.log (1 - (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s))) -
    (idealNormCount K p.1 : ℝ) * (p.1 : ℝ) ^ (-s)
  have herr_rewrite : ∀ (p : Nat.Primes) (s : ℝ),
      letI : Fintype ((Ideal.span {(p.1 : ℤ)}).primesOver (𝓞 K)) :=
        (Algebra.QuasiFinite.finite_primesOver (Ideal.span {(p.1 : ℤ)})).fintype
      err p s = ∑ 𝔭 : (Ideal.span {(p.1 : ℤ)}).primesOver (𝓞 K),
        if Ideal.absNorm 𝔭.1 = p.1
        then -Real.log (1 - (p.1 : ℝ) ^ (-s)) - (p.1 : ℝ) ^ (-s)
        else -Real.log (1 - (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s)) := by
    intro p s
    let : Fintype ((Ideal.span {(p.1 : ℤ)}).primesOver (𝓞 K)) :=
      (Algebra.QuasiFinite.finite_primesOver (Ideal.span {(p.1 : ℤ)})).fintype
    dsimp only [err]
    rw [idealNormCount_prime_eq_card_filter K p.2, ← nsmul_eq_mul, ← Finset.sum_const,
      Finset.sum_filter, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun 𝔭 _ => ?_
    split_ifs with h
    · rw [h]
    · simp
  have herr_bd : ∀ (p : Nat.Primes) {s : ℝ}, 1 ≤ s →
      0 ≤ err p s ∧ err p s ≤ (2 * (Module.finrank ℤ (𝓞 K) : ℝ)) * ((1 : ℝ) / (p.1 : ℝ) ^ 2) := by
    intro p s hs
    let : Fintype ((Ideal.span {(p.1 : ℤ)}).primesOver (𝓞 K)) :=
      (Algebra.QuasiFinite.finite_primesOver (Ideal.span {(p.1 : ℤ)})).fintype
    rw [herr_rewrite p s]
    have hp_ge2 : (2 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast p.2.two_le
    have hp_pos : (0 : ℝ) < (p.1 : ℝ) := by linarith
    have hp_inv : (p.1 : ℝ) ^ (-s) ≤ (p.1 : ℝ)⁻¹ := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have hp_half : (p.1 : ℝ) ^ (-s) ≤ 1 / 2 := by
      calc (p.1 : ℝ) ^ (-s) ≤ (p.1 : ℝ)⁻¹ := hp_inv
        _ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ (by norm_num) hp_ge2
    have hterm : ∀ 𝔭 : (Ideal.span {(p.1 : ℤ)}).primesOver (𝓞 K),
        0 ≤ (if Ideal.absNorm 𝔭.1 = p.1
              then -Real.log (1 - (p.1 : ℝ) ^ (-s)) - (p.1 : ℝ) ^ (-s)
              else -Real.log (1 - (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s))) ∧
        (if Ideal.absNorm 𝔭.1 = p.1
              then -Real.log (1 - (p.1 : ℝ) ^ (-s)) - (p.1 : ℝ) ^ (-s)
              else -Real.log (1 - (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s))) ≤
          2 / (p.1 : ℝ) ^ 2 := by
      intro 𝔭
      split_ifs with h
      · constructor
        · exact neg_log_one_sub_sub_nonneg (lt_of_le_of_lt hp_half (by norm_num))
        · have habs := abs_log_one_sub_add_le (by positivity) hp_half
          have h1 : -Real.log (1 - (p.1 : ℝ) ^ (-s)) - (p.1 : ℝ) ^ (-s) ≤
              2 * ((p.1 : ℝ) ^ (-s)) ^ 2 := by
            have := (abs_le.mp habs).1
            linarith
          have hsq : ((p.1 : ℝ) ^ (-s)) ^ 2 ≤ 1 / (p.1 : ℝ) ^ 2 := by
            rw [one_div, ← inv_pow]
            exact pow_le_pow_left₀ (by positivity) hp_inv 2
          calc
            -Real.log (1 - (p.1 : ℝ) ^ (-s)) - (p.1 : ℝ) ^ (-s)
                ≤ 2 * ((p.1 : ℝ) ^ (-s)) ^ 2 := h1
            _ ≤ 2 * (1 / (p.1 : ℝ) ^ 2) := by gcongr
            _ = 2 / (p.1 : ℝ) ^ 2 := by ring
      · have : 𝔭.1.IsPrime := 𝔭.2.1
        have : 𝔭.1.LiesOver (Ideal.span {(p.1 : ℤ)}) := 𝔭.2.2
        have hnorm := Ideal.pow_inertiaDeg p.1 𝔭.1
        have hf_pos : 0 < 𝔭.1.inertiaDeg ℤ := Ideal.inertiaDeg_pos 𝔭.1 ℤ
        have hf_ge2 : 2 ≤ 𝔭.1.inertiaDeg ℤ := by
          by_contra hlt
          have hf1 : 𝔭.1.inertiaDeg ℤ = 1 := by omega
          rw [hf1, pow_one] at hnorm
          exact h hnorm.symm
        have hnorm_ge : p.1 ^ 2 ≤ Ideal.absNorm 𝔭.1 := by
          rw [← hnorm]; exact Nat.pow_le_pow_right p.2.pos hf_ge2
        have hx_le : (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s) ≤ 1 / (p.1 : ℝ) ^ 2 := by
          have h1 : (p.1 : ℝ) ^ 2 ≤ (Ideal.absNorm 𝔭.1 : ℝ) := by exact_mod_cast hnorm_ge
          have h1_ge1 : (1 : ℝ) ≤ (Ideal.absNorm 𝔭.1 : ℝ) := by nlinarith
          calc
            (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s)
                ≤ (Ideal.absNorm 𝔭.1 : ℝ) ^ (-1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le h1_ge1 (by linarith)
            _ = (Ideal.absNorm 𝔭.1 : ℝ)⁻¹ := Real.rpow_neg_one _
            _ ≤ ((p.1 : ℝ) ^ 2)⁻¹ := inv_anti₀ (by positivity) h1
            _ = 1 / (p.1 : ℝ) ^ 2 := by rw [one_div]
        have hx_half : (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s) ≤ 1 / 2 := by
          have : (4 : ℝ) ≤ (p.1 : ℝ) ^ 2 := by nlinarith
          have : 1 / (p.1 : ℝ) ^ 2 ≤ 1 / 4 := by
            rw [one_div, one_div]; exact inv_anti₀ (by norm_num) this
          linarith
        constructor
        · have := neg_log_one_sub_sub_nonneg (lt_of_le_of_lt hx_half (by norm_num))
          linarith [Real.rpow_nonneg (Nat.cast_nonneg (Ideal.absNorm 𝔭.1)) (-s)]
        · calc
            -Real.log (1 - (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s))
                ≤ 2 * (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s) :=
                  neg_log_one_sub_le_two_mul (by positivity) hx_half
            _ ≤ 2 * (1 / (p.1 : ℝ) ^ 2) := by gcongr
            _ = 2 / (p.1 : ℝ) ^ 2 := by ring
    constructor
    · exact Finset.sum_nonneg fun 𝔭 _ => (hterm 𝔭).1
    · calc
        ∑ 𝔭 : (Ideal.span {(p.1 : ℤ)}).primesOver (𝓞 K),
            (if Ideal.absNorm 𝔭.1 = p.1
              then -Real.log (1 - (p.1 : ℝ) ^ (-s)) - (p.1 : ℝ) ^ (-s)
              else -Real.log (1 - (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s)))
            ≤ ∑ _𝔭 : (Ideal.span {(p.1 : ℤ)}).primesOver (𝓞 K), 2 / (p.1 : ℝ) ^ 2 :=
              Finset.sum_le_sum fun 𝔭 _ => (hterm 𝔭).2
        _ = (Fintype.card ((Ideal.span {(p.1 : ℤ)}).primesOver (𝓞 K)) : ℝ) *
              (2 / (p.1 : ℝ) ^ 2) := by simp
        _ ≤ (Module.finrank ℤ (𝓞 K) : ℝ) * (2 / (p.1 : ℝ) ^ 2) := by
              gcongr; exact_mod_cast card_primesOver_le_finrank K p.2
        _ = (2 * (Module.finrank ℤ (𝓞 K) : ℝ)) * ((1 : ℝ) / (p.1 : ℝ) ^ 2) := by ring
  -- BigO bound on partial sums of `idealNormCount K` (matching `DedekindZeta.lean`)
  have hbigO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (idealNormCount K k : ℝ)) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ (1 : ℝ) := by
    have hlim_norm : Tendsto (fun n : ℕ => (∑ k ∈ Finset.Icc 1 n, (idealNormCount K k : ℝ)) / (n : ℝ))
        atTop (𝓝 (NumberField.dedekindZeta_residue K)) := by
      refine ((NumberField.Ideal.tendsto_norm_le_div_atTop₀ K).comp
        tendsto_natCast_atTop_atTop).congr fun n => ?_
      simp only [Function.comp_apply, Nat.cast_le, ← Nat.cast_sum]
      congr 2
      rw [← add_left_inj 1, ← Ideal.card_norm_le_eq_card_norm_le_add_one,
        show Finset.Icc 1 n = Finset.Ioc 0 n from Finset.Icc_succ_left_eq_Ioc _ _,
        show 1 = idealNormCount K 0 by simp [idealNormCount, Ideal.absNorm_eq_zero_iff],
        Finset.sum_Ioc_add_eq_sum_Icc n.zero_le]
      dsimp only [idealNormCount]
      rw [← Finset.card_preimage_eq_sum_card_image_eq (fun k _ => Ideal.finite_setOfPred_absNorm_eq k)]
      simp [Set.coe_eq_subtype]
    have h1 : Tendsto (fun n : ℕ =>
        (∑ k ∈ Finset.Icc 1 n, (idealNormCount K k : ℝ)) / ((n : ℝ) ^ (1 : ℝ)))
        atTop (𝓝 (NumberField.dedekindZeta_residue K)) := by
      simpa using hlim_norm
    exact Asymptotics.isBigO_atTop_natCast_rpow_of_tendsto_div_rpow h1
  refine ⟨err, ?_, ?_⟩
  · intro s hs
    have hLsum : LSeriesSummable (fun n => (idealNormCount K n : ℂ)) (s : ℂ) :=
      LSeriesSummable_of_sum_norm_bigO_and_nonneg hbigO (fun _ => Nat.cast_nonneg _)
        zero_le_one (by simpa using hs)
    have hterm_eq : ∀ n : ℕ,
        LSeries.term (fun k => (idealNormCount K k : ℂ)) (s : ℂ) n = ((fK s n : ℝ) : ℂ) := by
      intro n
      rcases eq_or_ne n 0 with rfl | hn
      · simp [fK]
      · simp only [LSeries.term_of_ne_zero hn, fK, if_neg hn, Complex.ofReal_mul,
          Complex.ofReal_natCast, div_eq_mul_inv]
        congr 1
        rw [Real.rpow_neg (Nat.cast_nonneg n), Complex.ofReal_inv,
          Complex.ofReal_cpow (Nat.cast_nonneg n), Complex.ofReal_natCast]
    have hfK_sum : Summable (fK s) := by
      have h1 : Summable (fun n : ℕ => ((fK s n : ℝ) : ℂ)) :=
        hLsum.congr hterm_eq
      exact Complex.summable_ofReal.mp h1
    have hfK_norm : Summable (fun n : ℕ => ‖fK s n‖) :=
      hfK_sum.congr fun n => by
        rw [Real.norm_of_nonneg]
        dsimp only [fK]; split_ifs <;> positivity
    have hZ_eq : (((∑' n : ℕ, fK s n : ℝ) : ℂ)) = NumberField.dedekindZeta K (s : ℂ) := by
      rw [Complex.ofReal_tsum, NumberField.dedekindZeta, LSeries]
      exact tsum_congr fun n => (hterm_eq n).symm
    have hZ_pos : 0 < ∑' n : ℕ, fK s n := by
      have h1 : fK s 1 ≤ ∑' n : ℕ, fK s n :=
        hfK_sum.le_tsum 1 (fun n _ => by dsimp only [fK]; split_ifs <;> positivity)
      have hf1 : fK s 1 = 1 := by simp [fK, idealNormCount_one K]
      linarith
    have haK_sum : Summable (fun p : Nat.Primes => (idealNormCount K p.1 : ℝ) * (p.1 : ℝ) ^ (-s)) := by
      have hdom : Summable (fun p : Nat.Primes =>
          (Module.finrank ℤ (𝓞 K) : ℝ) * (p.1 : ℝ) ^ (-s)) :=
        (summable_primes_rpow_neg hs).mul_left _
      refine hdom.of_nonneg_of_le (fun _ => by positivity) fun p => ?_
      have hle : idealNormCount K p.1 ≤ Module.finrank ℤ (𝓞 K) := by
        let : Fintype ((Ideal.span {(p.1 : ℤ)}).primesOver (𝓞 K)) :=
          (Algebra.QuasiFinite.finite_primesOver (Ideal.span {(p.1 : ℤ)})).fintype
        rw [idealNormCount_prime_eq_card_filter K p.2]
        exact (Finset.card_filter_le _ _).trans (card_primesOver_le_finrank K p.2)
      gcongr
    have herr_sum : Summable (fun p : Nat.Primes => err p s) := by
      have hdom := summable_one_div_primes_sq.mul_left (2 * (Module.finrank ℤ (𝓞 K) : ℝ))
      exact hdom.of_nonneg_of_le (fun p => (herr_bd p hs.le).1) (fun p => (herr_bd p hs.le).2)
    -- Apply `EulerProduct.eulerProduct_hasProd`
    have hfK1 : fK s 1 = 1 := by simp [fK, idealNormCount_one K]
    have hfK_mul : ∀ {m n : ℕ}, m.Coprime n → fK s (m * n) = fK s m * fK s n := by
      intro m n hcop
      rcases eq_or_ne m 0 with rfl | hm
      · simp [fK]
      rcases eq_or_ne n 0 with rfl | hn
      · simp [fK]
      simp only [fK, if_neg (mul_ne_zero hm hn), if_neg hm, if_neg hn,
        idealNormCount_mul_of_coprime K hm hn hcop, Nat.cast_mul,
        Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)]
      ring
    have hprod := EulerProduct.eulerProduct_hasProd hfK1 hfK_mul hfK_norm (by simp [fK])
    -- Rewrite each local factor as `exp (a_K(p) p^(-s) + err p s)`
    have hfac_exp : ∀ p : Nat.Primes,
        ∑' k : ℕ, fK s (p.1 ^ k) =
          Real.exp ((idealNormCount K p.1 : ℝ) * (p.1 : ℝ) ^ (-s) + err p s) := by
      intro p
      have hcongr : (fun k : ℕ => fK s (p.1 ^ k)) =
          fun k : ℕ => (idealNormCount K (p.1 ^ k) : ℝ) * ((p.1 ^ k : ℕ) : ℝ) ^ (-s) := by
        ext k
        have hne : p.1 ^ k ≠ 0 := pow_ne_zero k p.2.ne_zero
        simp only [fK, if_neg hne]
      rw [hcongr, local_euler_factor_eq K p.2 hs]
      let : Fintype ((Ideal.span {(p.1 : ℤ)}).primesOver (𝓞 K)) :=
        (Algebra.QuasiFinite.finite_primesOver (Ideal.span {(p.1 : ℤ)})).fintype
      have hadd : (idealNormCount K p.1 : ℝ) * (p.1 : ℝ) ^ (-s) + err p s =
          ∑ 𝔭 : (Ideal.span {(p.1 : ℤ)}).primesOver (𝓞 K),
            -Real.log (1 - (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s)) := by
        dsimp only [err]; ring
      rw [hadd, Real.exp_sum]
      refine Finset.prod_congr rfl fun 𝔭 _ => ?_
      have : 𝔭.1.IsPrime := 𝔭.2.1
      have : 𝔭.1.LiesOver (Ideal.span {(p.1 : ℤ)}) := 𝔭.2.2
      have hnorm := Ideal.pow_inertiaDeg p.1 𝔭.1
      have hgt1 : 1 < Ideal.absNorm 𝔭.1 := by
        rw [← hnorm]; exact one_lt_pow₀ p.2.one_lt (Ideal.inertiaDeg_pos 𝔭.1 ℤ).ne'
      have hlt1 : (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hgt1) (by linarith)
      rw [Real.exp_neg, Real.exp_log (by linarith)]
    have hlog_hasSum : HasSum
        (fun p : Nat.Primes => (idealNormCount K p.1 : ℝ) * (p.1 : ℝ) ^ (-s) + err p s)
        (Real.log (∑' n : ℕ, fK s n)) := by
      have hprod' : HasProd
          (fun p : Nat.Primes =>
            Real.exp ((idealNormCount K p.1 : ℝ) * (p.1 : ℝ) ^ (-s) + err p s))
          (∑' n : ℕ, fK s n) := by
        simpa [hfac_exp] using hprod
      rw [HasSum]
      have hcont := (Real.continuousAt_log hZ_pos.ne').tendsto.comp hprod'
      refine hcont.congr fun t => ?_
      simp [Function.comp_apply, ← Real.exp_sum, Real.log_exp]
    have hlog_eq : Real.log (∑' n : ℕ, fK s n) =
        (∑' p : Nat.Primes, (idealNormCount K p.1 : ℝ) * (p.1 : ℝ) ^ (-s)) +
        (∑' p : Nat.Primes, err p s) := by
      rw [← hlog_hasSum.tsum_eq, Summable.tsum_add haK_sum herr_sum]
    exact ⟨hfK_sum, haK_sum, herr_sum, hZ_pos, hZ_eq, hlog_eq⟩
  · -- Dominated convergence of `∑'_p err p s` as `s → 1⁺`
    refine ⟨∑' p : Nat.Primes, err p 1, ?_⟩
    refine tendsto_tsum_of_dominated_convergence
      (summable_one_div_primes_sq.mul_left (2 * (Module.finrank ℤ (𝓞 K) : ℝ))) ?_ ?_
    · intro p
      let : Fintype ((Ideal.span {(p.1 : ℤ)}).primesOver (𝓞 K)) :=
        (Algebra.QuasiFinite.finite_primesOver (Ideal.span {(p.1 : ℤ)})).fintype
      have hcont : ContinuousAt (fun s : ℝ => err p s) 1 := by
        dsimp only [err]
        refine ContinuousAt.sub ?_ ?_
        · refine tendsto_finsetSum _ fun 𝔭 _ => ?_
          have : 𝔭.1.IsPrime := 𝔭.2.1
          have : 𝔭.1.LiesOver (Ideal.span {(p.1 : ℤ)}) := 𝔭.2.2
          have hnorm := Ideal.pow_inertiaDeg p.1 𝔭.1
          have hgt1 : 1 < Ideal.absNorm 𝔭.1 := by
            rw [← hnorm]; exact one_lt_pow₀ p.2.one_lt (Ideal.inertiaDeg_pos 𝔭.1 ℤ).ne'
          have hpos : (0 : ℝ) < (Ideal.absNorm 𝔭.1 : ℝ) := by exact_mod_cast lt_trans zero_lt_one hgt1
          have h1sub : 1 - (Ideal.absNorm 𝔭.1 : ℝ) ^ (-1 : ℝ) ≠ 0 := by
            rw [Real.rpow_neg_one]
            have hlt1 : (Ideal.absNorm 𝔭.1 : ℝ)⁻¹ < 1 :=
              inv_lt_one_of_one_lt₀ (by exact_mod_cast hgt1)
            linarith
          have hrpow : ContinuousAt (fun s : ℝ => (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s)) 1 :=
            (Real.continuousAt_const_rpow hpos.ne').comp continuousAt_neg
          exact ((continuousAt_const.sub hrpow).log h1sub).neg.tendsto
        · have hp_pos : (0 : ℝ) < (p.1 : ℝ) := by exact_mod_cast p.2.pos
          exact continuousAt_const.mul ((Real.continuousAt_const_rpow hp_pos.ne').comp continuousAt_neg)
      exact hcont.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs p
      have hbd := herr_bd p (le_of_lt hs)
      rw [Real.norm_of_nonneg hbd.1]
      exact hbd.2

/-- Real Riemann zeta comparison at `s → 1⁺`. -/
private lemma riemannZeta_log_decomp :
    ∃ errQ : Nat.Primes → ℝ → ℝ,
      (∀ s : ℝ, 1 < s →
        Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-s)) ∧
        Summable (fun p : Nat.Primes => (p.1 : ℝ) ^ (-s)) ∧
        Summable (fun p : Nat.Primes => errQ p s) ∧
        0 < ∑' n : ℕ, (if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-s)) ∧
        Real.log (∑' n : ℕ, (if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-s))) =
          (∑' p : Nat.Primes, (p.1 : ℝ) ^ (-s)) + (∑' p : Nat.Primes, errQ p s)) ∧
      Tendsto (fun s : ℝ => (s - 1) * ∑' n : ℕ, (if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-s)))
        (𝓝[>] 1) (𝓝 1) ∧
      (∃ E_Q : ℝ, Tendsto (fun s : ℝ => ∑' p : Nat.Primes, errQ p s) (𝓝[>] 1) (𝓝 E_Q)) := by
  let fQ : ℝ → ℕ → ℝ := fun s n => if n = 0 then 0 else (n : ℝ) ^ (-s)
  let errQ : Nat.Primes → ℝ → ℝ := fun p s => -Real.log (1 - (p.1 : ℝ) ^ (-s)) - (p.1 : ℝ) ^ (-s)
  have herr_bd : ∀ (p : Nat.Primes) {s : ℝ}, 1 ≤ s →
      0 ≤ errQ p s ∧ errQ p s ≤ 2 * ((1 : ℝ) / (p.1 : ℝ) ^ 2) := by
    intro p s hs
    have hp_ge2 : (2 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast p.2.two_le
    have hp_inv : (p.1 : ℝ) ^ (-s) ≤ (p.1 : ℝ)⁻¹ := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have hp_half : (p.1 : ℝ) ^ (-s) ≤ 1 / 2 :=
      hp_inv.trans (by rw [one_div]; exact inv_anti₀ (by norm_num) hp_ge2)
    refine ⟨neg_log_one_sub_sub_nonneg (lt_of_le_of_lt hp_half (by norm_num)), ?_⟩
    have habs := abs_log_one_sub_add_le (by positivity) hp_half
    have h1 : errQ p s ≤ 2 * ((p.1 : ℝ) ^ (-s)) ^ 2 := by
      have := (abs_le.mp habs).1
      dsimp only [errQ]; linarith
    have hsq : ((p.1 : ℝ) ^ (-s)) ^ 2 ≤ 1 / (p.1 : ℝ) ^ 2 := by
      rw [one_div, ← inv_pow]
      exact pow_le_pow_left₀ (by positivity) hp_inv 2
    exact h1.trans (by gcongr)
  refine ⟨errQ, ?_, ?_, ?_⟩
  · intro s hs
    have hfQ_sum : Summable (fQ s) := by
      have h1 : Summable (fun n : ℕ => ((n : ℝ) ^ s)⁻¹) := Real.summable_nat_rpow_inv.mpr hs
      refine h1.congr fun n => ?_
      rcases eq_or_ne n 0 with rfl | hn
      · simp [fQ, Real.zero_rpow (by linarith : s ≠ 0)]
      · simp [fQ, hn, Real.rpow_neg (Nat.cast_nonneg n)]
    have hfQ_norm : Summable (fun n : ℕ => ‖fQ s n‖) :=
      hfQ_sum.congr fun n => by
        rw [Real.norm_of_nonneg]; dsimp only [fQ]; split_ifs <;> positivity
    have hZ_pos : 0 < ∑' n : ℕ, fQ s n := by
      have h1 : fQ s 1 ≤ ∑' n : ℕ, fQ s n :=
        hfQ_sum.le_tsum 1 (fun n _ => by dsimp only [fQ]; split_ifs <;> positivity)
      have hf1 : fQ s 1 = 1 := by simp [fQ]
      linarith
    have hp_sum : Summable (fun p : Nat.Primes => (p.1 : ℝ) ^ (-s)) :=
      summable_primes_rpow_neg hs
    have herr_sum : Summable (fun p : Nat.Primes => errQ p s) :=
      (summable_one_div_primes_sq.mul_left 2).of_nonneg_of_le
        (fun p => (herr_bd p hs.le).1) (fun p => (herr_bd p hs.le).2)
    have hfQ1 : fQ s 1 = 1 := by simp [fQ]
    have hfQ_mul : ∀ {m n : ℕ}, m.Coprime n → fQ s (m * n) = fQ s m * fQ s n := by
      intro m n _
      rcases eq_or_ne m 0 with rfl | hm
      · simp [fQ]
      rcases eq_or_ne n 0 with rfl | hn
      · simp [fQ]
      simp [fQ, mul_ne_zero hm hn, hm, hn, Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)]
    have hprod := EulerProduct.eulerProduct_hasProd hfQ1 hfQ_mul hfQ_norm (by simp [fQ])
    have hfac_exp : ∀ p : Nat.Primes,
        ∑' k : ℕ, fQ s (p.1 ^ k) = Real.exp ((p.1 : ℝ) ^ (-s) + errQ p s) := by
      intro p
      have hlt1 : (p.1 : ℝ) ^ (-s) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast p.2.one_lt) (by linarith)
      have hcongr : (fun k : ℕ => fQ s (p.1 ^ k)) = fun k : ℕ => ((p.1 : ℝ) ^ (-s)) ^ k := by
        ext k
        simp only [fQ, if_neg (pow_ne_zero k p.2.ne_zero), Nat.cast_pow,
          ← Real.rpow_natCast_mul (Nat.cast_nonneg p.1), ← Real.rpow_mul_natCast (Nat.cast_nonneg p.1)]
        congr 1; ring
      rw [hcongr, tsum_geometric_of_lt_one (by positivity) hlt1]
      have hadd : (p.1 : ℝ) ^ (-s) + errQ p s = -Real.log (1 - (p.1 : ℝ) ^ (-s)) := by
        dsimp only [errQ]; ring
      rw [hadd, Real.exp_neg, Real.exp_log (by linarith)]
    have hlog_hasSum : HasSum (fun p : Nat.Primes => (p.1 : ℝ) ^ (-s) + errQ p s)
        (Real.log (∑' n : ℕ, fQ s n)) := by
      have hprod' : HasProd (fun p : Nat.Primes => Real.exp ((p.1 : ℝ) ^ (-s) + errQ p s))
          (∑' n : ℕ, fQ s n) := by simpa [hfac_exp] using hprod
      rw [HasSum]
      have hcont := (Real.continuousAt_log hZ_pos.ne').tendsto.comp hprod'
      refine hcont.congr fun t => ?_
      simp [Function.comp_apply, ← Real.exp_sum, Real.log_exp]
    have hlog_eq : Real.log (∑' n : ℕ, fQ s n) =
        (∑' p : Nat.Primes, (p.1 : ℝ) ^ (-s)) + (∑' p : Nat.Primes, errQ p s) := by
      rw [← hlog_hasSum.tsum_eq, Summable.tsum_add hp_sum herr_sum]
    exact ⟨hfQ_sum, hp_sum, herr_sum, hZ_pos, hlog_eq⟩
  · -- `(s - 1) * ∑_{n ≥ 1} n^(-s) → 1` as `s → 1⁺` via `LSeries_tendsto_sub_mul_nhds_one_of_tendsto_sum_div_and_nonneg`
    have hL : Tendsto (fun s : ℝ => (s - 1 : ℂ) * LSeries (fun _ => (1 : ℂ)) (s : ℂ))
        (𝓝[>] 1) (𝓝 (1 : ℂ)) := by
      refine LSeries_tendsto_sub_mul_nhds_one_of_tendsto_sum_div_and_nonneg (fun _ => (1 : ℝ)) ?_
        (fun _ => zero_le_one)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      simp [Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)]
    have hre := (Complex.continuous_re.tendsto (1 : ℂ)).comp hL
    simp only [Complex.one_re] at hre
    refine hre.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hterm_eq : ∀ n : ℕ, LSeries.term (fun _ => (1 : ℂ)) (s : ℂ) n = ((fQ s n : ℝ) : ℂ) := by
      intro n
      rcases eq_or_ne n 0 with rfl | hn
      · simp [fQ]
      · simp [fQ, hn, Real.rpow_neg (Nat.cast_nonneg n),
          Complex.ofReal_cpow (Nat.cast_nonneg n), div_eq_mul_inv]
    have hL_eq : LSeries (fun _ => (1 : ℂ)) (s : ℂ) = ((∑' n : ℕ, fQ s n : ℝ) : ℂ) := by
      rw [LSeries, Complex.ofReal_tsum]
      exact tsum_congr hterm_eq
    simp only [Function.comp_apply, hL_eq]
    norm_cast
  · refine ⟨∑' p : Nat.Primes, errQ p 1, ?_⟩
    refine tendsto_tsum_of_dominated_convergence (summable_one_div_primes_sq.mul_left 2) ?_ ?_
    · intro p
      have hp_pos : (0 : ℝ) < (p.1 : ℝ) := by exact_mod_cast p.2.pos
      have h1sub : 1 - (p.1 : ℝ) ^ (-1 : ℝ) ≠ 0 := by
        rw [Real.rpow_neg_one]
        have : (p.1 : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast p.2.one_lt)
        linarith
      have hrpow : ContinuousAt (fun s : ℝ => (p.1 : ℝ) ^ (-s)) 1 :=
        (Real.continuousAt_const_rpow hp_pos.ne').comp continuousAt_neg
      have hcont : ContinuousAt (fun s : ℝ => errQ p s) 1 :=
        ((continuousAt_const.sub hrpow).log h1sub).neg.sub hrpow
      exact hcont.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs p
      have hbd := herr_bd p (le_of_lt hs)
      rw [Real.norm_of_nonneg hbd.1]
      exact hbd.2

/-- Dirichlet limit for a number field `K`:
`lim_{σ → 0⁺} ∑'_p ((a_K(p) - 1) / p) * p^(-σ) = L_K`. -/
private theorem tendsto_prime_dirichlet_idealNormCount_sub_one :
    ∃ L_K : ℝ, Tendsto
      (fun σ : ℝ => ∑' p : Nat.Primes,
        (((idealNormCount K p.1 : ℝ) - 1) / (p.1 : ℝ)) * (p.1 : ℝ) ^ (-σ))
      (𝓝[>] 0) (𝓝 L_K) := by
  obtain ⟨errK, hK_all, E_K, hEK⟩ := dedekindZeta_log_decomp K
  obtain ⟨errQ, hQ_all, hZQ_res, E_Q, hEQ⟩ := riemannZeta_log_decomp
  have hZK_res : Tendsto
      (fun s : ℝ => (s - 1) * ∑' n : ℕ,
        (if n = 0 then (0 : ℝ) else (idealNormCount K n : ℝ) * (n : ℝ) ^ (-s)))
      (𝓝[>] 1) (𝓝 (NumberField.dedekindZeta_residue K)) := by
    have hre := (Complex.continuous_re.tendsto _).comp
      (NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT K)
    simp only [Complex.ofReal_re] at hre
    refine hre.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hEq := (hK_all s hs).2.2.2.2.1
    simp only [Function.comp_apply, ← hEq]
    norm_cast
  have hlog_ZK : Tendsto
      (fun s : ℝ => Real.log ((s - 1) * ∑' n : ℕ,
        (if n = 0 then (0 : ℝ) else (idealNormCount K n : ℝ) * (n : ℝ) ^ (-s))))
      (𝓝[>] 1) (𝓝 (Real.log (NumberField.dedekindZeta_residue K))) :=
    (Real.continuousAt_log (NumberField.dedekindZeta_residue_ne_zero K)).tendsto.comp hZK_res
  have hlog_ZQ : Tendsto
      (fun s : ℝ => Real.log ((s - 1) * ∑' n : ℕ,
        (if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-s))))
      (𝓝[>] 1) (𝓝 (Real.log 1)) :=
    (Real.continuousAt_log one_ne_zero).tendsto.comp hZQ_res
  have hcomb : Tendsto
      (fun s : ℝ => ∑' p : Nat.Primes, ((idealNormCount K p.1 : ℝ) - 1) * (p.1 : ℝ) ^ (-s))
      (𝓝[>] 1) (𝓝 (Real.log (NumberField.dedekindZeta_residue K) - Real.log 1 - E_K + E_Q)) := by
    have hlim_rhs := ((hlog_ZK.sub hlog_ZQ).sub hEK).add hEQ
    refine hlim_rhs.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    obtain ⟨_, haK_s, _, hZK_pos, _, hlogK⟩ := hK_all s hs
    obtain ⟨_, hp_s, _, hZQ_pos, hlogQ⟩ := hQ_all s hs
    have hs1 : 0 < s - 1 := sub_pos.mpr hs
    rw [Real.log_mul hs1.ne' hZK_pos.ne', Real.log_mul hs1.ne' hZQ_pos.ne', hlogK, hlogQ]
    have hsub_tsum :
        (∑' p : Nat.Primes, (idealNormCount K p.1 : ℝ) * (p.1 : ℝ) ^ (-s)) -
        (∑' p : Nat.Primes, (p.1 : ℝ) ^ (-s)) =
        ∑' p : Nat.Primes, ((idealNormCount K p.1 : ℝ) - 1) * (p.1 : ℝ) ^ (-s) := by
      rw [← Summable.tsum_sub haK_s hp_s]
      refine tsum_congr fun p => by ring
    linarith [hsub_tsum]
  refine ⟨Real.log (NumberField.dedekindZeta_residue K) - Real.log 1 - E_K + E_Q, ?_⟩
  have hshift : Tendsto (fun σ : ℝ => 1 + σ) (𝓝[>] 0) (𝓝[>] 1) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h0 : Tendsto (fun σ : ℝ => (1 : ℝ) + σ) (𝓝 0) (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_id (x := 𝓝 (0 : ℝ)))
      exact h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with σ hσ
      exact Set.mem_Ioi.mpr (by linarith [Set.mem_Ioi.mp hσ])
  refine (hcomb.comp hshift).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  dsimp only [Function.comp_apply]
  refine tsum_congr fun p => ?_
  have hp_pos : (0 : ℝ) < (p.1 : ℝ) := by exact_mod_cast p.2.pos
  rw [neg_add, Real.rpow_add hp_pos, Real.rpow_neg_one]
  ring

end DedekindZetaComparison

/- ### Stage 3: Kummer–Dedekind root counting for a single polynomial -/

section KummerDedekindSingle

/-- Any polynomial `f : ℤ[X]` satisfying `BunyakovskyCondition f` is primitive. -/
private lemma isPrimitive_of_bunyakovsky {f : ℤ[X]} (hf : BunyakovskyCondition f) :
    f.IsPrimitive := by
  have hf_irr : Irreducible f := hf.2.1
  have hdeg : 1 ≤ f.natDegree := by
    have := hf.1
    exact Polynomial.natDegree_pos_iff_degree_pos.mpr (lt_of_lt_of_le (by norm_num) this)
  have hf_ne0 : f ≠ 0 := hf_irr.ne_zero
  rw [Polynomial.isPrimitive_iff_content_eq_one]
  have hdvd : Polynomial.C f.content ∣ f := Polynomial.C_content_dvd f
  obtain ⟨q, hq⟩ := hdvd
  rcases hf_irr.isUnit_or_isUnit hq with hCu | hqu
  · have hu : IsUnit f.content := Polynomial.isUnit_C.mp hCu
    rcases Int.isUnit_iff.mp hu with h1 | hm1
    · exact h1
    · exfalso
      have hnorm : normalize f.content = f.content := Polynomial.normalize_content (p := f)
      rw [hm1, Int.normalize_of_nonpos (by norm_num : (-1 : ℤ) ≤ 0)] at hnorm
      omega
  · -- `q` is a unit, so `f = C f.content * C u`, contradicting `1 ≤ f.natDegree`
    have hq_deg : q.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hqu
    have hq_ne : q ≠ 0 := hqu.ne_zero
    have hC_ne : Polynomial.C f.content ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hq; exact hf_ne0 hq
    have hf_deg : f.natDegree = 0 := by
      rw [hq, Polynomial.natDegree_mul hC_ne hq_ne, Polynomial.natDegree_C, hq_deg]
    omega

/-- Mapping `f` to `ℚ[X]` preserves irreducibility when `BunyakovskyCondition f` holds. -/
private lemma irreducible_map_rat_of_bunyakovsky {f : ℤ[X]} (hf : BunyakovskyCondition f) :
    Irreducible (f.map (Int.castRingHom ℚ)) :=
  (isPrimitive_of_bunyakovsky hf).irreducible_iff_irreducible_map_fraction_map.mp hf.2.1

/-- Rescaled monic polynomial `g(Y) = a^(d - 1) * f(Y / a)` associated to `f : ℤ[X]`. -/
private noncomputable def monicRescale (f : ℤ[X]) : ℤ[X] :=
  X ^ f.natDegree +
    ∑ k ∈ Finset.range f.natDegree,
      C (f.leadingCoeff ^ (f.natDegree - 1 - k) * f.coeff k) * X ^ k

private lemma monicRescale_monic_and_natDegree {f : ℤ[X]} (_hf : 1 ≤ f.natDegree) :
    (monicRescale f).Monic ∧ (monicRescale f).natDegree = f.natDegree := by
  set d := f.natDegree
  set tail := ∑ k ∈ Finset.range d, C (f.leadingCoeff ^ (d - 1 - k) * f.coeff k) * X ^ k
  have hdeg_sum_lt : ∀ (s : Finset ℕ) (g : ℕ → ℤ[X]),
      (∀ k ∈ s, (g k).degree < (d : WithBot ℕ)) → (∑ k ∈ s, g k).degree < (d : WithBot ℕ) := by
    intro s g hs
    induction s using Finset.induction_on with
    | empty => simp
    | insert k s hks ih =>
      rw [Finset.sum_insert hks]
      exact lt_of_le_of_lt (Polynomial.degree_add_le _ _)
        (max_lt (hs k (Finset.mem_insert_self k s))
          (ih fun j hj => hs j (Finset.mem_insert_of_mem hj)))
  have htail_deg : tail.degree < (X ^ d : ℤ[X]).degree := by
    rw [Polynomial.degree_X_pow]
    refine hdeg_sum_lt (Finset.range d) _ fun k hk => ?_
    have hkd : k < d := Finset.mem_range.mp hk
    calc
      (C (f.leadingCoeff ^ (d - 1 - k) * f.coeff k) * X ^ k).degree
          ≤ (C (f.leadingCoeff ^ (d - 1 - k) * f.coeff k)).degree + (X ^ k).degree :=
            Polynomial.degree_mul_le _ _
      _ ≤ 0 + (k : WithBot ℕ) := by
            rw [Polynomial.degree_X_pow]
            exact add_le_add Polynomial.degree_C_le le_rfl
      _ < (d : WithBot ℕ) := by simp [hkd]
  have hmon : (monicRescale f).Monic := by
    dsimp only [monicRescale]
    exact (Polynomial.monic_X_pow d).add_of_left htail_deg
  have hdeg : (monicRescale f).natDegree = d := by
    dsimp only [monicRescale]
    rw [Polynomial.natDegree_add_eq_left_of_degree_lt htail_deg, Polynomial.natDegree_X_pow]
  exact ⟨hmon, hdeg⟩

/-- Universal evaluation identity in any commutative ring `R`:
`a^(d-1) * f(x) = g(a * x)`. -/
private lemma aeval_monicRescale_mul {R : Type*} [CommRing R] (f : ℤ[X])
    (hd : 1 ≤ f.natDegree) (x : R) :
    ((f.leadingCoeff : R) ^ (f.natDegree - 1)) * Polynomial.aeval x f =
      Polynomial.aeval ((f.leadingCoeff : R) * x) (monicRescale f) := by
  set d := f.natDegree
  set a : ℤ := f.leadingCoeff
  have hf_eq : f = ∑ k ∈ Finset.range d, C (f.coeff k) * X ^ k + C a * X ^ d := by
    conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow f, Finset.sum_range_succ]
    simp only [d, a, Polynomial.coeff_natDegree]
  have h1 : Polynomial.aeval ((a : R) * x) (monicRescale f) =
      ((a : R) * x) ^ d +
        ∑ k ∈ Finset.range d, ((a : R) ^ (d - 1 - k) * (f.coeff k : R)) * ((a : R) * x) ^ k := by
    simp [monicRescale, d, a, map_add, map_sum, map_mul, map_pow]
  have h2 : ((a : R) ^ (d - 1)) * Polynomial.aeval x f =
      ((a : R) ^ (d - 1)) * ((∑ k ∈ Finset.range d, (f.coeff k : R) * x ^ k) + (a : R) * x ^ d) := by
    conv_lhs => rw [hf_eq]
    simp [map_add, map_sum, map_mul, map_pow]
  rw [h1, h2, mul_add, Finset.mul_sum, add_comm]
  congr 1
  · rw [mul_pow, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel hd]
  · refine Finset.sum_congr rfl fun k hk => ?_
    have hkd : k ≤ d - 1 := by
      have := Finset.mem_range.mp hk
      omega
    rw [mul_pow]
    have hpow : (a : R) ^ (d - 1 - k) * (a : R) ^ k = (a : R) ^ (d - 1) := by
      rw [← pow_add, Nat.sub_add_cancel hkd]
    calc
      (a : R) ^ (d - 1) * ((f.coeff k : R) * x ^ k)
          = ((a : R) ^ (d - 1 - k) * (a : R) ^ k) * ((f.coeff k : R) * x ^ k) := by rw [hpow]
      _ = (a : R) ^ (d - 1 - k) * (f.coeff k : R) * ((a : R) ^ k * x ^ k) := by ring

/-- The monic rescale `g` is also irreducible over `ℚ`. -/
private lemma irreducible_monicRescale_map_rat {f : ℤ[X]} (hf : BunyakovskyCondition f) :
    Irreducible ((monicRescale f).map (Int.castRingHom ℚ)) := by
  have hd : 1 ≤ f.natDegree :=
    Polynomial.natDegree_pos_iff_degree_pos.mpr (lt_of_lt_of_le (by norm_num) hf.1)
  have ha_ne : (f.leadingCoeff : ℚ) ≠ 0 := by exact_mod_cast hf.2.2.ne'
  set aQ : ℚ := (f.leadingCoeff : ℚ)
  set fQ : ℚ[X] := f.map (Int.castRingHom ℚ)
  set gQ : ℚ[X] := (monicRescale f).map (Int.castRingHom ℚ)
  have hfQ_irr : Irreducible fQ := irreducible_map_rat_of_bunyakovsky hf
  -- Define the `ℚ`-algebra automorphism `Φ : ℚ[X] ≃ₐ[ℚ] ℚ[X]` sending `X ↦ C aQ * X`
  let Φ : ℚ[X] ≃ₐ[ℚ] ℚ[X] :=
    AlgEquiv.ofAlgHom
      (Polynomial.aeval (C aQ * X))
      (Polynomial.aeval (C aQ⁻¹ * X))
      (by
        apply Polynomial.algHom_ext
        simp only [AlgHom.comp_apply, AlgHom.id_apply, Polynomial.aeval_X, map_mul,
          Polynomial.aeval_C, Polynomial.algebraMap_eq]
        rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ ha_ne, map_one, one_mul])
      (by
        apply Polynomial.algHom_ext
        simp only [AlgHom.comp_apply, AlgHom.id_apply, Polynomial.aeval_X, map_mul,
          Polynomial.aeval_C, Polynomial.algebraMap_eq]
        rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ ha_ne, map_one, one_mul])
  have hrel : Φ gQ = C (aQ ^ (f.natDegree - 1)) * fQ := by
    have h := aeval_monicRescale_mul (R := ℚ[X]) f hd X
    have hL : ((f.leadingCoeff : ℚ[X]) ^ (f.natDegree - 1)) * Polynomial.aeval X f =
        C (aQ ^ (f.natDegree - 1)) * fQ := by
      have hcast : (f.leadingCoeff : ℚ[X]) = C aQ := by simp [aQ]
      rw [hcast, ← map_pow]
      congr 1
    have hR : Polynomial.aeval ((f.leadingCoeff : ℚ[X]) * X) (monicRescale f) = Φ gQ := by
      have hcast : (f.leadingCoeff : ℚ[X]) = C aQ := by simp [aQ]
      have hPhi : Φ gQ = Polynomial.aeval (C aQ * X) gQ := rfl
      rw [hcast, hPhi, Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_map]
      congr 1
    exact hR.symm.trans (h.symm.trans hL)
  have hu : IsUnit (C (aQ ^ (f.natDegree - 1))) :=
    Polynomial.isUnit_C.mpr (pow_ne_zero _ ha_ne).isUnit
  have hΦg_irr : Irreducible (Φ gQ) := by
    rw [hrel]
    exact (associated_unit_mul_left fQ (C (aQ ^ (f.natDegree - 1))) hu).symm.irreducible hfQ_irr
  exact (MulEquiv.irreducible_iff Φ.toRingEquiv.toMulEquiv).mp hΦg_irr

/-- For `p ∤ f.leadingCoeff.natAbs`, `OmegaP {f} p = OmegaP {monicRescale f} p`. -/
private lemma omegaP_eq_omegaP_monicRescale {f : ℤ[X]} (hf : BunyakovskyCondition f)
    {p : ℕ} (hp : p.Prime) (hpa : ¬ p ∣ f.leadingCoeff.natAbs) :
    OmegaP {f} p = OmegaP {monicRescale f} p := by
  have hd : 1 ≤ f.natDegree :=
    Polynomial.natDegree_pos_iff_degree_pos.mpr (lt_of_lt_of_le (by norm_num) hf.1)
  have : Fact p.Prime := ⟨hp⟩
  have ha_ne : (f.leadingCoeff : ZMod p) ≠ 0 := by
    intro h0
    have hdvdZ : (p : ℤ) ∣ f.leadingCoeff := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0
    exact hpa (Int.natCast_dvd.mp hdvdZ)
  let mulA : ZMod p ≃ ZMod p := Equiv.mulLeft₀ (f.leadingCoeff : ZMod p) ha_ne
  dsimp only [OmegaP]
  simp only [Finset.mem_singleton, exists_eq_left]
  rw [Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card']
  refine Finset.card_bij (fun x _ => mulA x) ?_ ?_ ?_
  · intro x hx
    rw [Set.mem_toFinset, Set.mem_ofPred_eq] at hx ⊢
    have h := aeval_monicRescale_mul (R := ZMod p) f hd x
    have hL : Polynomial.aeval x f = (f.map (Int.castRingHom (ZMod p))).eval x := by
      rw [Polynomial.aeval_def, Polynomial.eval_map]; rfl
    have hR : Polynomial.aeval ((f.leadingCoeff : ZMod p) * x) (monicRescale f) =
        ((monicRescale f).map (Int.castRingHom (ZMod p))).eval (mulA x) := by
      rw [Polynomial.aeval_def, Polynomial.eval_map]; rfl
    rw [hL, hR, hx, mul_zero] at h
    exact h.symm
  · intro x₁ _ x₂ _ h; exact mulA.injective h
  · intro y hy
    rw [Set.mem_toFinset, Set.mem_ofPred_eq] at hy
    refine ⟨mulA.symm y, ?_, mulA.apply_symm_apply y⟩
    rw [Set.mem_toFinset, Set.mem_ofPred_eq]
    have h := aeval_monicRescale_mul (R := ZMod p) f hd (mulA.symm y)
    have hL : Polynomial.aeval (mulA.symm y) f =
        (f.map (Int.castRingHom (ZMod p))).eval (mulA.symm y) := by
      rw [Polynomial.aeval_def, Polynomial.eval_map]; rfl
    have hR : Polynomial.aeval ((f.leadingCoeff : ZMod p) * mulA.symm y) (monicRescale f) =
        ((monicRescale f).map (Int.castRingHom (ZMod p))).eval y := by
      have : (f.leadingCoeff : ZMod p) * mulA.symm y = y := mulA.apply_symm_apply y
      rw [this, Polynomial.aeval_def, Polynomial.eval_map]; rfl
    rw [hL, hR, hy] at h
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ ha_ne)

/-- Single-polynomial prime sum convergence:
for every `f : ℤ[X]` with `BunyakovskyCondition f`,
`∑_{p < N} (OmegaP {f} p - 1) / p` converges to a finite real limit as `N → ∞`. -/
private theorem tendsto_single_poly_prime_sum {f : ℤ[X]} (hf : BunyakovskyCondition f) :
    ∃ L_f : ℝ, Tendsto
      (fun N : ℕ => ∑ p ∈ Nat.primesBelow N, ((OmegaP {f} p : ℝ) - 1) / (p : ℝ))
      atTop (𝓝 L_f) := by
  have hd : 1 ≤ f.natDegree :=
    Polynomial.natDegree_pos_iff_degree_pos.mpr (lt_of_lt_of_le (by norm_num) hf.1)
  set g : ℤ[X] := monicRescale f
  have hg_mon : g.Monic := (monicRescale_monic_and_natDegree hd).1
  set gQ : ℚ[X] := g.map (Int.castRingHom ℚ)
  have hgQ_irr : Irreducible gQ := irreducible_monicRescale_map_rat hf
  have : Fact (Irreducible gQ) := ⟨hgQ_irr⟩
  -- Mathlib already provides `Field (AdjoinRoot gQ)` and `NumberField (AdjoinRoot gQ)`!
  have hof : algebraMap ℚ (AdjoinRoot gQ) = AdjoinRoot.of gQ := RingHom.ext_rat _ _
  have haeval_mk : ∀ P : ℚ[X], Polynomial.aeval (AdjoinRoot.root gQ) P = AdjoinRoot.mk gQ P := by
    intro P
    rw [Polynomial.aeval_def, hof]
    induction P using Polynomial.induction_on' with
    | add p q hp hq => rw [Polynomial.eval₂_add, map_add, hp, hq]
    | monomial k c =>
      rw [Polynomial.eval₂_monomial, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
        AdjoinRoot.mk_C, AdjoinRoot.mk_X]
  have hα_rootQ : Polynomial.aeval (AdjoinRoot.root gQ) gQ = 0 := by
    rw [haeval_mk, AdjoinRoot.mk_self]
  have hα_root : Polynomial.aeval (AdjoinRoot.root gQ) g = 0 := by
    have hmap : Polynomial.aeval (AdjoinRoot.root gQ) g =
        Polynomial.aeval (AdjoinRoot.root gQ) gQ := by
      rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_map]
      congr 1
    rw [hmap, hα_rootQ]
  have hα_int : IsIntegral ℤ (AdjoinRoot.root gQ) :=
    ⟨g, hg_mon, by simpa [Polynomial.aeval_def] using hα_root⟩
  let θ : 𝓞 (AdjoinRoot gQ) := ⟨AdjoinRoot.root gQ, hα_int⟩
  have hminpoly_Q : minpoly ℚ (AdjoinRoot.root gQ) = gQ :=
    (minpoly.eq_of_irreducible_of_monic hgQ_irr hα_rootQ (hg_mon.map _)).symm
  have hminpoly_Z : minpoly ℤ θ = g := by
    have h1 := minpoly.isIntegrallyClosed_eq_field_fractions ℚ (AdjoinRoot gQ) θ.isIntegral
    have h2 : (minpoly ℤ θ).map (Int.castRingHom ℚ) = minpoly ℚ (AdjoinRoot.root gQ) := by
      have hcoe : (algebraMap (𝓞 (AdjoinRoot gQ)) (AdjoinRoot gQ)) θ = AdjoinRoot.root gQ := rfl
      have hmap : algebraMap ℤ ℚ = Int.castRingHom ℚ := rfl
      rw [← hcoe, ← hmap, ← h1]
    rw [hminpoly_Q] at h2
    exact Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective h2
  -- Show `RingOfIntegers.exponent θ ≠ 0`
  have hexp_ne0 : RingOfIntegers.exponent θ ≠ 0 := by
    have hscale_K : ∀ y : AdjoinRoot gQ,
        ∃ m : ℕ, 0 < m ∧ ((m : AdjoinRoot gQ) * y) ∈
          Algebra.adjoin ℤ ({AdjoinRoot.root gQ} : Set (AdjoinRoot gQ)) := by
      intro y
      obtain ⟨P, rfl⟩ := AdjoinRoot.mk_surjective y
      set m : ℕ := ∏ i ∈ P.support, (P.coeff i).den
      have hm_pos : 0 < m := Finset.prod_pos fun i _ => (P.coeff i).pos
      refine ⟨m, hm_pos, ?_⟩
      rw [← haeval_mk P, Polynomial.as_sum_support_C_mul_X_pow P, map_sum, Finset.mul_sum]
      refine Subalgebra.sum_mem _ fun i hi => ?_
      simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
      have hden_dvd : (P.coeff i).den ∣ m := Finset.dvd_prod_of_mem _ hi
      obtain ⟨q, hq⟩ := hden_dvd
      have hrat : (m : ℚ) * P.coeff i = ((q : ℤ) * (P.coeff i).num : ℤ) := by
        have hq' : (m : ℚ) = ((P.coeff i).den : ℚ) * (q : ℚ) := by exact_mod_cast hq
        rw [hq', mul_comm ((P.coeff i).den : ℚ) (q : ℚ), mul_assoc,
          mul_comm ((P.coeff i).den : ℚ) (P.coeff i), Rat.mul_den_eq_num]
        push_cast; ring
      have hK : (m : AdjoinRoot gQ) * (algebraMap ℚ (AdjoinRoot gQ) (P.coeff i) *
          (AdjoinRoot.root gQ) ^ i) =
          (((q : ℤ) * (P.coeff i).num : ℤ) : AdjoinRoot gQ) * (AdjoinRoot.root gQ) ^ i := by
        rw [← mul_assoc]
        congr 1
        have : (m : AdjoinRoot gQ) = algebraMap ℚ (AdjoinRoot gQ) (m : ℚ) := by simp
        rw [this, ← map_mul, hrat]
        simp
      rw [hK]
      refine Subalgebra.mul_mem _ (Subalgebra.intCast_mem _ _)
        (Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_singleton _)) i)
    obtain ⟨n, v, hv⟩ := Module.Finite.exists_fin (R := ℤ) (M := 𝓞 (AdjoinRoot gQ))
    have hgen_mul : ∀ i : Fin n, ∃ m : ℕ, 0 < m ∧
        ((m : 𝓞 (AdjoinRoot gQ)) * v i) ∈ Algebra.adjoin ℤ ({θ} : Set (𝓞 (AdjoinRoot gQ))) := by
      intro i
      obtain ⟨m, hm_pos, hmem⟩ := hscale_K ((v i : 𝓞 (AdjoinRoot gQ)) : AdjoinRoot gQ)
      refine ⟨m, hm_pos, ?_⟩
      rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem ⊢
      obtain ⟨Q, hQ⟩ := hmem
      refine ⟨Q, ?_⟩
      apply Subtype.ext
      have hcoe : ((Polynomial.aeval θ Q : 𝓞 (AdjoinRoot gQ)) : AdjoinRoot gQ) =
          Polynomial.aeval (AdjoinRoot.root gQ) Q := by
        change algebraMap (𝓞 (AdjoinRoot gQ)) (AdjoinRoot gQ) (Polynomial.aeval θ Q) =
          Polynomial.aeval (AdjoinRoot.root gQ) Q
        rw [← Polynomial.aeval_algebraMap_apply]; rfl
      change ((Polynomial.aeval θ Q : 𝓞 (AdjoinRoot gQ)) : AdjoinRoot gQ) =
        ((m : 𝓞 (AdjoinRoot gQ)) * v i : 𝓞 (AdjoinRoot gQ))
      rw [hcoe]
      push_cast
      exact hQ
    choose m_i hm_pos hm_mem using hgen_mul
    set M : ℕ := ∏ i : Fin n, m_i i
    have hM_pos : 0 < M := Finset.prod_pos fun i _ => hm_pos i
    have hM_cond : (M : 𝓞 (AdjoinRoot gQ)) ∈ conductor ℤ θ := by
      rw [mem_conductor_iff]
      intro y
      have hy_mem : y ∈ Submodule.span ℤ (Set.range v) := hv.symm ▸ Submodule.mem_top
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hy_mem
      · rintro _ ⟨i, rfl⟩
        have hdvd : m_i i ∣ M := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
        obtain ⟨r, hr⟩ := hdvd
        have hterm : (M : 𝓞 (AdjoinRoot gQ)) * v i =
            ((r : ℤ) : 𝓞 (AdjoinRoot gQ)) * ((m_i i : 𝓞 (AdjoinRoot gQ)) * v i) := by
          rw [hr, Nat.cast_mul]; push_cast; ring
        rw [hterm]
        exact Subalgebra.mul_mem _ (Subalgebra.intCast_mem _ _) (hm_mem i)
      · rw [mul_zero]; exact Subalgebra.zero_mem _
      · intro x z _ _ hx hz
        rw [mul_add]; exact Subalgebra.add_mem _ hx hz
      · intro a x _ hx
        have hsmul : (M : 𝓞 (AdjoinRoot gQ)) * (a • x) =
            (a : 𝓞 (AdjoinRoot gQ)) * ((M : 𝓞 (AdjoinRoot gQ)) * x) := by
          rw [zsmul_eq_mul]; ring
        rw [hsmul]
        exact Subalgebra.mul_mem _ (Subalgebra.intCast_mem _ _) hx
    have hM_under : (M : ℤ) ∈ Ideal.under ℤ (conductor ℤ θ) := by
      rw [Ideal.mem_under]
      simpa using hM_cond
    have hunder_ne : Ideal.under ℤ (conductor ℤ θ) ≠ ⊥ := by
      intro hbot
      rw [hbot, Ideal.mem_bot] at hM_under
      exact hM_pos.ne' (Int.natCast_eq_zero.mp hM_under)
    rw [RingOfIntegers.exponent, ne_eq, Ideal.absNorm_eq_zero_iff]
    exact hunder_ne
  set P₁ : ℕ := max f.leadingCoeff.natAbs (RingOfIntegers.exponent θ)
  have hmatch : ∀ p : ℕ, p.Prime → P₁ < p → OmegaP {f} p = idealNormCount (AdjoinRoot gQ) p := by
    intro p hp hpP₁
    have hpa : ¬ p ∣ f.leadingCoeff.natAbs := by
      have ha_pos : 0 < f.leadingCoeff.natAbs := Int.natAbs_pos.mpr hf.2.2.ne'
      have ha_lt : f.leadingCoeff.natAbs < p := lt_of_le_of_lt (le_max_left _ _) hpP₁
      exact Nat.not_dvd_of_pos_of_lt ha_pos ha_lt
    have hpe : ¬ p ∣ RingOfIntegers.exponent θ := by
      have he_pos : 0 < RingOfIntegers.exponent θ := Nat.pos_of_ne_zero hexp_ne0
      have he_lt : RingOfIntegers.exponent θ < p := lt_of_le_of_lt (le_max_right _ _) hpP₁
      exact Nat.not_dvd_of_pos_of_lt he_pos he_lt
    rw [omegaP_eq_omegaP_monicRescale hf hp hpa]
    have : Fact p.Prime := ⟨hp⟩
    let : Fintype ((Ideal.span {(p : ℤ)}).primesOver (𝓞 (AdjoinRoot gQ))) :=
      (Algebra.QuasiFinite.finite_primesOver (Ideal.span {(p : ℤ)})).fintype
    rw [idealNormCount_prime_eq_card_filter (AdjoinRoot gQ) hp]
    let eKD := NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hpe
    have hcard_KD :
        (Finset.univ.filter (fun 𝔭 : (Ideal.span {(p : ℤ)}).primesOver (𝓞 (AdjoinRoot gQ)) =>
          Ideal.absNorm 𝔭.1 = p)).card =
        ((RingOfIntegers.monicFactorsMod θ p).filter (fun Q => Q.natDegree = 1)).card := by
      refine Finset.card_bij (fun 𝔭 _ => (eKD 𝔭).1) ?_ ?_ ?_
      · intro 𝔭 h𝔭
        have hnorm_p : Ideal.absNorm 𝔭.1 = p := (Finset.mem_filter.mp h𝔭).2
        have : 𝔭.1.IsPrime := 𝔭.2.1
        have : 𝔭.1.LiesOver (Ideal.span {(p : ℤ)}) := 𝔭.2.2
        have hf1 : 𝔭.1.inertiaDeg ℤ = 1 := by
          have hpow := Ideal.pow_inertiaDeg p 𝔭.1
          rw [hnorm_p] at hpow
          exact Nat.pow_right_injective hp.two_le (by simpa using hpow)
        have hdeg : (eKD 𝔭).1.natDegree = 1 := by
          have hin := NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
            hpe (eKD 𝔭).2
          rw [Equiv.symm_apply_apply] at hin
          exact hin.symm.trans hf1
        exact Finset.mem_filter.mpr ⟨(eKD 𝔭).2, hdeg⟩
      · intro 𝔭₁ _ 𝔭₂ _ h
        exact eKD.injective (Subtype.ext h)
      · intro Q hQ
        obtain ⟨hQm, hQdeg⟩ := Finset.mem_filter.mp hQ
        refine ⟨eKD.symm ⟨Q, hQm⟩, ?_, by simp⟩
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        set 𝔭 := eKD.symm ⟨Q, hQm⟩
        have : 𝔭.1.IsPrime := 𝔭.2.1
        have : 𝔭.1.LiesOver (Ideal.span {(p : ℤ)}) := 𝔭.2.2
        have hin := NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
          hpe hQm
        have hpow := Ideal.pow_inertiaDeg p 𝔭.1
        rw [← hpow, hin, hQdeg, pow_one]
    rw [hcard_KD]
    set gp : (ZMod p)[X] := g.map (Int.castRingHom (ZMod p))
    have hgp_mon : gp.Monic := hg_mon.map _
    have hgp_ne0 : gp ≠ 0 := hgp_mon.ne_zero
    have hmf_eq : RingOfIntegers.monicFactorsMod θ p =
        (UniqueFactorizationMonoid.normalizedFactors gp).toFinset := by
      simp [RingOfIntegers.monicFactorsMod, hminpoly_Z, gp]
    rw [hmf_eq]
    dsimp only [OmegaP]
    simp only [Finset.mem_singleton, exists_eq_left]
    rw [Set.ncard_eq_toFinset_card']
    refine Finset.card_bij (fun r _ => X - C r) ?_ ?_ ?_
    · intro r hr
      rw [Set.mem_toFinset, Set.mem_ofPred_eq] at hr
      rw [Finset.mem_filter, Multiset.mem_toFinset, Polynomial.mem_normalizedFactors_iff hgp_ne0]
      refine ⟨⟨Polynomial.irreducible_X_sub_C r, Polynomial.monic_X_sub_C r,
        Polynomial.dvd_iff_isRoot.mpr hr⟩, Polynomial.natDegree_X_sub_C r⟩
    · intro r₁ _ r₂ _ h
      have := congrArg (fun P : (ZMod p)[X] => P.eval 0) h
      simpa using this
    · intro Q hQ
      rw [Finset.mem_filter, Multiset.mem_toFinset, Polynomial.mem_normalizedFactors_iff hgp_ne0] at hQ
      obtain ⟨⟨_, hQmon, hQdvd⟩, hQdeg⟩ := hQ
      have hQ_eq : Q = X - C (-Q.coeff 0) := by
        rw [Polynomial.eq_X_add_C_of_degree_le_one (Polynomial.degree_le_of_natDegree_le hQdeg.le)]
        have h1 : Q.coeff 1 = 1 := by rw [← hQdeg]; exact hQmon.leadingCoeff
        simp [h1, sub_eq_add_neg]
      refine ⟨-Q.coeff 0, ?_, hQ_eq.symm⟩
      rw [Set.mem_toFinset, Set.mem_ofPred_eq]
      change gp.IsRoot (-Q.coeff 0)
      rw [← Polynomial.dvd_iff_isRoot, ← hQ_eq]
      exact hQdvd
  obtain ⟨L_K, hLK⟩ := tendsto_prime_dirichlet_idealNormCount_sub_one (AdjoinRoot gQ)
  let c : ℕ → ℝ := fun p => ((OmegaP {f} p : ℝ) - 1) / (p : ℝ)
  let cK : ℕ → ℝ := fun p => ((idealNormCount (AdjoinRoot gQ) p : ℝ) - 1) / (p : ℝ)
  let badPrimes : Finset Nat.Primes :=
    (Nat.primesBelow (P₁ + 1)).attach.map
      ⟨fun (q : ↥(Nat.primesBelow (P₁ + 1))) => (⟨q.1, (Nat.mem_primesBelow.mp q.2).2⟩ : Nat.Primes),
        fun _ _ h => Subtype.ext (congrArg (fun x : Nat.Primes => x.1) h)⟩
  have hdiff_eq : ∀ σ : ℝ, 0 < σ →
      (∑' p : Nat.Primes, c p.1 * (p.1 : ℝ) ^ (-σ)) =
      (∑' p : Nat.Primes, cK p.1 * (p.1 : ℝ) ^ (-σ)) +
      ∑ p ∈ badPrimes, (c p.1 - cK p.1) * (p.1 : ℝ) ^ (-σ) := by
    intro σ hσ
    have hD_K : ∀ p : ℕ, p.Prime →
        |cK p| ≤ (Module.finrank ℤ (𝓞 (AdjoinRoot gQ)) + 1 : ℝ) / (p : ℝ) := by
      intro p hp
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
      have hle : idealNormCount (AdjoinRoot gQ) p ≤ Module.finrank ℤ (𝓞 (AdjoinRoot gQ)) := by
        let : Fintype ((Ideal.span {(p : ℤ)}).primesOver (𝓞 (AdjoinRoot gQ))) :=
          (Algebra.QuasiFinite.finite_primesOver (Ideal.span {(p : ℤ)})).fintype
        rw [idealNormCount_prime_eq_card_filter (AdjoinRoot gQ) hp]
        exact (Finset.card_filter_le _ _).trans (card_primesOver_le_finrank (AdjoinRoot gQ) hp)
      dsimp only [cK]
      rw [abs_div, abs_of_pos hp_pos]
      gcongr
      rw [abs_le]
      constructor
      · linarith [Nat.cast_nonneg (α := ℝ) (idealNormCount (AdjoinRoot gQ) p),
          Nat.cast_nonneg (α := ℝ) (Module.finrank ℤ (𝓞 (AdjoinRoot gQ)))]
      · have : (idealNormCount (AdjoinRoot gQ) p : ℝ) ≤
            (Module.finrank ℤ (𝓞 (AdjoinRoot gQ)) : ℝ) := by exact_mod_cast hle
        linarith
    have hsum_K : Summable (fun p : Nat.Primes => cK p.1 * (p.1 : ℝ) ^ (-σ)) := by
      have hdom := (summable_primes_rpow_neg (by linarith : 1 < 1 + σ)).mul_left
        (Module.finrank ℤ (𝓞 (AdjoinRoot gQ)) + 1 : ℝ)
      refine hdom.of_norm_bounded fun p => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (by exact_mod_cast p.2.pos) _)]
      have hp_pos : (0 : ℝ) < (p.1 : ℝ) := by exact_mod_cast p.2.pos
      have hrpow : (p.1 : ℝ) ^ (-(1 + σ)) = (p.1 : ℝ)⁻¹ * (p.1 : ℝ) ^ (-σ) := by
        rw [neg_add, Real.rpow_add hp_pos, Real.rpow_neg_one]
      rw [hrpow]
      calc
        |cK p.1| * (p.1 : ℝ) ^ (-σ)
            ≤ ((Module.finrank ℤ (𝓞 (AdjoinRoot gQ)) + 1 : ℝ) / (p.1 : ℝ)) * (p.1 : ℝ) ^ (-σ) := by
              gcongr; exact hD_K p.1 p.2
        _ = (Module.finrank ℤ (𝓞 (AdjoinRoot gQ)) + 1 : ℝ) * ((p.1 : ℝ)⁻¹ * (p.1 : ℝ) ^ (-σ)) := by
              ring
    have hsum_diff : Summable (fun p : Nat.Primes => (c p.1 - cK p.1) * (p.1 : ℝ) ^ (-σ)) := by
      refine summable_of_ne_finset_zero (s := badPrimes) fun p hp => ?_
      have hgt : P₁ < p.1 := by
        by_contra hle
        apply hp
        have hmem : p.1 ∈ Nat.primesBelow (P₁ + 1) :=
          Nat.mem_primesBelow.mpr ⟨Nat.lt_succ_of_le (not_lt.mp hle), p.2⟩
        exact Finset.mem_map.mpr ⟨⟨p.1, hmem⟩, Finset.mem_attach _ _, rfl⟩
      simp [c, cK, hmatch p.1 p.2 hgt]
    have htsum_diff :
        ∑' p : Nat.Primes, (c p.1 - cK p.1) * (p.1 : ℝ) ^ (-σ) =
        ∑ p ∈ badPrimes, (c p.1 - cK p.1) * (p.1 : ℝ) ^ (-σ) := by
      refine tsum_eq_sum fun p hp => ?_
      have hgt : P₁ < p.1 := by
        by_contra hle
        apply hp
        have hmem : p.1 ∈ Nat.primesBelow (P₁ + 1) :=
          Nat.mem_primesBelow.mpr ⟨Nat.lt_succ_of_le (not_lt.mp hle), p.2⟩
        exact Finset.mem_map.mpr ⟨⟨p.1, hmem⟩, Finset.mem_attach _ _, rfl⟩
      simp [c, cK, hmatch p.1 p.2 hgt]
    rw [← htsum_diff, ← Summable.tsum_add hsum_K hsum_diff]
    refine tsum_congr fun p => by ring
  have hfin_lim : Tendsto
      (fun σ : ℝ => ∑ p ∈ badPrimes, (c p.1 - cK p.1) * (p.1 : ℝ) ^ (-σ))
      (𝓝[>] 0) (𝓝 (∑ p ∈ badPrimes, (c p.1 - cK p.1))) := by
    have hcont : ContinuousAt
        (fun σ : ℝ => ∑ p ∈ badPrimes, (c p.1 - cK p.1) * (p.1 : ℝ) ^ (-σ)) 0 := by
      refine tendsto_finsetSum _ fun p _ => ?_
      have hp_pos : (0 : ℝ) < (p.1 : ℝ) := by exact_mod_cast p.2.pos
      exact (continuousAt_const.mul
        ((Real.continuousAt_const_rpow hp_pos.ne').comp continuousAt_neg)).tendsto
    simpa using hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have hc_lim : Tendsto (fun σ : ℝ => ∑' p : Nat.Primes, c p.1 * (p.1 : ℝ) ^ (-σ))
      (𝓝[>] 0) (𝓝 (L_K + ∑ p ∈ badPrimes, (c p.1 - cK p.1))) := by
    refine (hLK.add hfin_lim).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    exact (hdiff_eq σ hσ).symm
  -- Apply Stage 1 (Karamata's Tauberian theorem)
  refine ⟨L_K + ∑ p ∈ badPrimes, (c p.1 - cK p.1), ?_⟩
  refine karamata_prime_tauberian c (max P₁ f.natDegree + 1 : ℝ) (by positivity) ?_ _ hc_lim
  intro p hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hom_le : OmegaP {f} p ≤ max P₁ f.natDegree := by
    by_cases hgt : P₁ < p
    · have hpa : ¬ p ∣ f.leadingCoeff.natAbs :=
        Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr hf.2.2.ne')
          (lt_of_le_of_lt (le_max_left _ _) hgt)
      have : Fact p.Prime := ⟨hp⟩
      have hfp_ne : f.map (Int.castRingHom (ZMod p)) ≠ 0 := by
        intro h0
        have hc := congrArg (fun P => P.coeff f.natDegree) h0
        simp only [Polynomial.coeff_map, Polynomial.coeff_zero, Polynomial.coeff_natDegree] at hc
        exact hpa (Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hc))
      have hle_deg : OmegaP {f} p ≤ f.natDegree := by
        dsimp only [OmegaP]
        simp only [Finset.mem_singleton, exists_eq_left]
        rw [Set.ncard_eq_toFinset_card']
        have hsub : {n : ZMod p | (f.map (Int.castRingHom (ZMod p))).eval n = 0}.toFinset ⊆
            (f.map (Int.castRingHom (ZMod p))).roots.toFinset := by
          intro r hr
          rw [Set.mem_toFinset, Set.mem_ofPred_eq] at hr
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hfp_ne]
          exact hr
        calc
          _ ≤ (f.map (Int.castRingHom (ZMod p))).roots.toFinset.card := Finset.card_le_card hsub
          _ ≤ (f.map (Int.castRingHom (ZMod p))).roots.card := Multiset.toFinset_card_le _
          _ ≤ (f.map (Int.castRingHom (ZMod p))).natDegree := Polynomial.card_roots' _
          _ ≤ f.natDegree := Polynomial.natDegree_map_le
      exact hle_deg.trans (le_max_right _ _)
    · have : NeZero p := ⟨hp.ne_zero⟩
      have hle_p : OmegaP {f} p ≤ p := by
        dsimp only [OmegaP]
        calc
          _ ≤ (Set.univ : Set (ZMod p)).ncard := Set.ncard_le_ncard (Set.subset_univ _)
          _ = p := by rw [Set.ncard_univ, Nat.card_zmod]
      exact hle_p.trans (le_trans (not_lt.mp hgt) (le_max_left _ _))
  dsimp only [c]
  rw [abs_div, abs_of_pos hp_pos]
  gcongr
  rw [abs_le]
  constructor
  · linarith [Nat.cast_nonneg (α := ℝ) (OmegaP {f} p),
      Nat.cast_nonneg (α := ℝ) (max P₁ f.natDegree)]
  · have : (OmegaP {f} p : ℝ) ≤ ((max P₁ f.natDegree : ℕ) : ℝ) := Nat.cast_le.mpr hom_le
    linarith

end KummerDedekindSingle

/- ### Stage 4: Euler product reduction and main theorem -/

section EulerProductReduction

/-- Two distinct polynomials satisfying `BunyakovskyCondition` have a nonzero integer
resultant witness `U * f + V * g = C m` (`m > 0`). -/
private lemma exists_bezout_int_of_ne {f g : ℤ[X]}
    (hf : BunyakovskyCondition f) (hg : BunyakovskyCondition g) (hne : f ≠ g) :
    ∃ (m : ℕ) (U V : ℤ[X]), 0 < m ∧ U * f + V * g = C (m : ℤ) := by
  set fQ : ℚ[X] := f.map (Int.castRingHom ℚ)
  set gQ : ℚ[X] := g.map (Int.castRingHom ℚ)
  have hfQ_irr : Irreducible fQ := irreducible_map_rat_of_bunyakovsky hf
  have hgQ_irr : Irreducible gQ := irreducible_map_rat_of_bunyakovsky hg
  have hnot_assoc : ¬ Associated fQ gQ := by
    rintro ⟨u, hu⟩
    obtain ⟨q, hq_ne, hqu⟩ : ∃ q : ℚ, q ≠ 0 ∧ (u : ℚ[X]) = C q := by
      have hu' : IsUnit (u : ℚ[X]) := u.isUnit
      rw [Polynomial.isUnit_iff] at hu'
      obtain ⟨q, hqu, hqeq⟩ := hu'
      exact ⟨q, hqu.ne_zero, hqeq.symm⟩
    rw [hqu] at hu
    have hmul : C (q.den : ℤ) * g = C q.num * f := by
      apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
      rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C]
      change C (q.den : ℚ) * gQ = C (q.num : ℚ) * fQ
      rw [← hu, ← mul_assoc, mul_comm (C (q.den : ℚ)), mul_assoc, ← map_mul,
        mul_comm (q.den : ℚ) q, Rat.mul_den_eq_num, mul_comm]
    have hnum_pos : 0 < q.num := by
      have hlc := congrArg Polynomial.leadingCoeff hmul
      rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_mul,
        Polynomial.leadingCoeff_C, Polynomial.leadingCoeff_C] at hlc
      have hden_pos : (0 : ℤ) < (q.den : ℤ) := by exact_mod_cast q.pos
      nlinarith [hf.2.2, hg.2.2]
    have hprim_f : f.IsPrimitive := isPrimitive_of_bunyakovsky hf
    have hprim_g : g.IsPrimitive := isPrimitive_of_bunyakovsky hg
    have hcf : (C q.num * f).content = q.num := by
      rw [Polynomial.content_C_mul, hprim_f.content_eq_one, mul_one,
        Int.normalize_of_nonneg hnum_pos.le]
    have hcg : (C (q.den : ℤ) * g).content = q.den := by
      rw [Polynomial.content_C_mul, hprim_g.content_eq_one, mul_one,
        Int.normalize_of_nonneg (Int.natCast_nonneg q.den)]
    have hnum_eq_den : q.num = (q.den : ℤ) := by
      rw [← hcf, ← hmul, hcg]
    rw [hnum_eq_den] at hmul
    have hC_ne : (C (q.den : ℤ) : ℤ[X]) ≠ 0 := by
      simp [q.pos.ne']
    exact hne (mul_left_cancel₀ hC_ne hmul).symm
  have hcop : IsCoprime fQ gQ := by
    refine EuclideanDomain.gcd_isUnit_iff.mp ?_
    have hd1 : EuclideanDomain.gcd fQ gQ ∣ fQ := EuclideanDomain.gcd_dvd_left fQ gQ
    have hd2 : EuclideanDomain.gcd fQ gQ ∣ gQ := EuclideanDomain.gcd_dvd_right fQ gQ
    rcases hfQ_irr.dvd_iff.mp hd1 with hu | hassoc1
    · exact hu
    · exfalso
      have hf_dvd_g : fQ ∣ gQ := hassoc1.dvd.trans hd2
      rcases hgQ_irr.dvd_iff.mp hf_dvd_g with hfu | hassoc2
      · exact hfQ_irr.not_isUnit hfu
      · exact hnot_assoc hassoc2.symm
  obtain ⟨u, v, huv⟩ := hcop
  set m : ℕ := (∏ i ∈ u.support, (u.coeff i).den) * (∏ i ∈ v.support, (v.coeff i).den)
  have hm_pos : 0 < m :=
    mul_pos (Finset.prod_pos fun i _ => (u.coeff i).pos)
      (Finset.prod_pos fun i _ => (v.coeff i).pos)
  have hclear : ∀ (P : ℚ[X]), (∀ i ∈ P.support, (P.coeff i).den ∣ m) →
      ∃ Q : ℤ[X], Q.map (Int.castRingHom ℚ) = C (m : ℚ) * P := by
    intro P hP
    refine ⟨∑ i ∈ P.support, C (((m : ℚ) * P.coeff i).num) * X ^ i, ?_⟩
    rw [Polynomial.map_sum]
    conv_rhs => rw [Polynomial.as_sum_support_C_mul_X_pow P, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
      ← mul_assoc, ← map_mul]
    congr 2
    obtain ⟨q, hq⟩ := hP i hi
    have hq' : (m : ℚ) * P.coeff i = ((q : ℤ) * (P.coeff i).num : ℤ) := by
      have h1 : (m : ℚ) = ((P.coeff i).den : ℚ) * (q : ℚ) := by exact_mod_cast hq
      rw [h1, mul_comm ((P.coeff i).den : ℚ) (q : ℚ), mul_assoc,
        mul_comm ((P.coeff i).den : ℚ) (P.coeff i), Rat.mul_den_eq_num]
      push_cast; ring
    rw [hq', Rat.num_intCast]
    simp
  obtain ⟨U, hU⟩ := hclear u (fun i hi => dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ hi) _)
  obtain ⟨V, hV⟩ := hclear v (fun i hi => dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hi) _)
  refine ⟨m, U, V, hm_pos, ?_⟩
  apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
  rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, hU, hV]
  change C (m : ℚ) * u * fQ + C (m : ℚ) * v * gQ = C (m : ℚ)
  calc
    C (m : ℚ) * u * fQ + C (m : ℚ) * v * gQ
        = C (m : ℚ) * (u * fQ + v * gQ) := by ring
    _ = C (m : ℚ) * 1 := by rw [huv]
    _ = C (m : ℚ) := mul_one _

/-- Schinzel's condition guarantees `OmegaP S p < p` for every prime `p`. -/
private lemma omegaP_lt_prime {S : Finset ℤ[X]} (hSch : SchinzelCondition S)
    {p : ℕ} (hp : p.Prime) : OmegaP S p < p := by
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨n, hn⟩ := hSch p hp
  dsimp only [OmegaP]
  have hnot_mem : (n : ZMod p) ∉
      {x : ZMod p | ∃ f ∈ S, (f.map (Int.castRingHom (ZMod p))).eval x = 0} := by
    rintro ⟨f, hfS, hfeval⟩
    have h1 : (f.map (Int.castRingHom (ZMod p))).eval (n : ZMod p) =
        ((f.eval (n : ℤ) : ℤ) : ZMod p) := by
      rw [Polynomial.eval_map]
      have hcast : (n : ZMod p) = Int.castRingHom (ZMod p) (n : ℤ) := by simp
      rw [hcast]
      exact (Polynomial.hom_eval₂ f (RingHom.id ℤ) (Int.castRingHom (ZMod p)) (n : ℤ)).symm
    rw [h1] at hfeval
    exact hn f hfS ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hfeval)
  have hssub : {x : ZMod p | ∃ f ∈ S, (f.map (Int.castRingHom (ZMod p))).eval x = 0} ⊂
      (Set.univ : Set (ZMod p)) :=
    Set.ssubset_univ_iff.mpr fun h => hnot_mem (h ▸ Set.mem_univ _)
  calc
    {x : ZMod p | ∃ f ∈ S, (f.map (Int.castRingHom (ZMod p))).eval x = 0}.ncard
        < (Set.univ : Set (ZMod p)).ncard := Set.ncard_lt_ncard hssub Set.finite_univ
    _ = p := by rw [Set.ncard_univ, Nat.card_zmod]

end EulerProductReduction

end OMA.P_BatemanHornConjecture_bateman_horn_conjecture_R2_H1

open Polynomial Filter Topology BatemanHornConjecture
  OMA.P_BatemanHornConjecture_bateman_horn_conjecture_R2_H1 in
open scoped Classical in
theorem OMA.solution : OMA.R_BatemanHornConjecture_bateman_horn_conjecture_R2.H1 := by
  intro S _hS hf hSch
  let factor : ℕ → ℝ := fun p =>
    (1 - (1 : ℝ) / p) ^ (-S.card : ℤ) * (1 - (OmegaP S p : ℝ) / p)
  -- Every Euler factor is strictly positive
  have hfac_pos : ∀ p : ℕ, p.Prime → 0 < factor p := by
    intro p hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    have h1 : 0 < 1 - (1 : ℝ) / p := by
      have : (1 : ℝ) / p < 1 := by
        rw [div_lt_one hp_pos]; exact_mod_cast hp.one_lt
      linarith
    have h2 : 0 < 1 - (OmegaP S p : ℝ) / p := by
      have hlt : (OmegaP S p : ℝ) < (p : ℝ) := by exact_mod_cast omegaP_lt_prime hSch hp
      have : (OmegaP S p : ℝ) / p < 1 := (div_lt_one hp_pos).mpr hlt
      linarith
    exact mul_pos (zpow_pos h1 _) h2
  -- Pairwise Bezout witnesses for distinct polynomials in `S`
  have hpair : ∀ f ∈ S, ∀ g ∈ S, f ≠ g →
      ∃ (m : ℕ) (U V : ℤ[X]), 0 < m ∧ U * f + V * g = C (m : ℤ) :=
    fun f hfS g hgS hne => exists_bezout_int_of_ne (hf f hfS) (hf g hgS) hne
  let pairs : Finset (ℤ[X] × ℤ[X]) := (S ×ˢ S).filter (fun fg => fg.1 ≠ fg.2)
  have hpair_m : ∀ fg ∈ pairs, ∃ m : ℕ, 0 < m ∧
      ∃ U V : ℤ[X], U * fg.1 + V * fg.2 = C (m : ℤ) := by
    intro fg hfg
    obtain ⟨hmem, hne⟩ := Finset.mem_filter.mp hfg
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hmem
    obtain ⟨m, U, V, hm, huv⟩ := hpair fg.1 h1 fg.2 h2 hne
    exact ⟨m, hm, U, V, huv⟩
  choose m_pair hm_pair_pos hm_pair_bez using fun fg : pairs => hpair_m fg.1 fg.2
  set D : ℕ := ∑ f ∈ S, f.natDegree + 1
  set P₀ : ℕ := max (max (2 * D) (S.sup fun f => f.leadingCoeff.natAbs))
    (Finset.univ.sup fun fg : pairs => m_pair fg)
  -- For primes `p > P₀`, root sets of distinct polynomials in `S` are pairwise disjoint
  have homega_add : ∀ p : ℕ, p.Prime → P₀ < p →
      OmegaP S p = ∑ f ∈ S, OmegaP {f} p ∧ OmegaP S p ≤ D := by
    intro p hp hpP₀
    have : Fact p.Prime := ⟨hp⟩
    have hdisj : Set.Pairwise (S : Set ℤ[X])
        (fun f g => Disjoint
          ({x : ZMod p | (f.map (Int.castRingHom (ZMod p))).eval x = 0}.toFinset)
          ({x : ZMod p | (g.map (Int.castRingHom (ZMod p))).eval x = 0}.toFinset)) := by
      intro f hfS g hgS hne
      rw [Finset.disjoint_left]
      intro r hrf hrg
      rw [Set.mem_toFinset, Set.mem_ofPred_eq] at hrf hrg
      have hfg_mem : (f, g) ∈ pairs :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hfS, hgS⟩, hne⟩
      obtain ⟨U, V, hUV⟩ := hm_pair_bez ⟨(f, g), hfg_mem⟩
      have hm_lt : m_pair ⟨(f, g), hfg_mem⟩ < p :=
        lt_of_le_of_lt (le_trans (Finset.le_sup (Finset.mem_univ _)) (le_max_right _ _)) hpP₀
      have hm_pos : 0 < m_pair ⟨(f, g), hfg_mem⟩ := hm_pair_pos ⟨(f, g), hfg_mem⟩
      have hnot_dvd : ¬ p ∣ m_pair ⟨(f, g), hfg_mem⟩ := Nat.not_dvd_of_pos_of_lt hm_pos hm_lt
      have heval := congrArg (fun P : ℤ[X] => (P.map (Int.castRingHom (ZMod p))).eval r) hUV
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, hrf, hrg,
        mul_zero, add_zero] at heval
      have hdvdZ : (p : ℤ) ∣ (m_pair ⟨(f, g), hfg_mem⟩ : ℤ) :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp heval.symm
      exact hnot_dvd (Int.natCast_dvd_natCast.mp hdvdZ)
    have hunion : {x : ZMod p | ∃ f ∈ S, (f.map (Int.castRingHom (ZMod p))).eval x = 0}.toFinset =
        S.biUnion (fun f => {x : ZMod p | (f.map (Int.castRingHom (ZMod p))).eval x = 0}.toFinset) := by
      ext r
      simp
    have hsum_eq : OmegaP S p = ∑ f ∈ S, OmegaP {f} p := by
      dsimp only [OmegaP]
      rw [Set.ncard_eq_toFinset_card', hunion, Finset.card_biUnion hdisj]
      refine Finset.sum_congr rfl fun f _ => ?_
      simp [Set.ncard_eq_toFinset_card']
    have hle_D : OmegaP S p ≤ D := by
      rw [hsum_eq]
      have hdeg_le : ∀ f ∈ S, OmegaP {f} p ≤ f.natDegree := by
        intro f hfS
        have ha_lt : f.leadingCoeff.natAbs < p :=
          lt_of_le_of_lt
            (le_trans
              (le_trans (Finset.le_sup (f := fun f : ℤ[X] => f.leadingCoeff.natAbs) hfS)
                (le_max_right _ _))
              (le_max_left _ _))
            hpP₀
        have hpa : ¬ p ∣ f.leadingCoeff.natAbs :=
          Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr (hf f hfS).2.2.ne') ha_lt
        have hfp_ne : f.map (Int.castRingHom (ZMod p)) ≠ 0 := by
          intro h0
          have hc := congrArg (fun P => P.coeff f.natDegree) h0
          simp only [Polynomial.coeff_map, Polynomial.coeff_zero, Polynomial.coeff_natDegree] at hc
          exact hpa (Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hc))
        dsimp only [OmegaP]
        simp only [Finset.mem_singleton, exists_eq_left]
        rw [Set.ncard_eq_toFinset_card']
        have hsub : {n : ZMod p | (f.map (Int.castRingHom (ZMod p))).eval n = 0}.toFinset ⊆
            (f.map (Int.castRingHom (ZMod p))).roots.toFinset := by
          intro r hr
          rw [Set.mem_toFinset, Set.mem_ofPred_eq] at hr
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hfp_ne]
          exact hr
        calc
          _ ≤ (f.map (Int.castRingHom (ZMod p))).roots.toFinset.card := Finset.card_le_card hsub
          _ ≤ (f.map (Int.castRingHom (ZMod p))).roots.card := Multiset.toFinset_card_le _
          _ ≤ (f.map (Int.castRingHom (ZMod p))).natDegree := Polynomial.card_roots' _
          _ ≤ f.natDegree := Polynomial.natDegree_map_le
      exact (Finset.sum_le_sum hdeg_le).trans (Nat.le_succ _)
    exact ⟨hsum_eq, hle_D⟩
  -- Error term `e p := log (factor p) + ∑ f ∈ S, (OmegaP {f} p - 1) / p` is `O(1/p^2)` for `p > P₀`
  let e : ℕ → ℝ := fun p =>
    if p.Prime then
      Real.log (factor p) + ∑ f ∈ S, ((OmegaP {f} p : ℝ) - 1) / (p : ℝ)
    else 0
  have he_summ : Summable e := by
    have hbd : ∀ p : ℕ, P₀ < p → |e p| ≤ (2 * (S.card : ℝ) + 2 * (D : ℝ) ^ 2) * ((1 : ℝ) / (p : ℝ) ^ 2) := by
      intro p hpP₀
      dsimp only [e]
      split_ifs with hp
      · have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
        have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
        have h1_half : (1 : ℝ) / p ≤ 1 / 2 := by
          rw [one_div, one_div]; exact inv_anti₀ (by norm_num) hp_ge2
        obtain ⟨hsum_eq, hle_D⟩ := homega_add p hp hpP₀
        have h2D_lt : 2 * D < p :=
          lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hpP₀
        have hom_half : (OmegaP S p : ℝ) / p ≤ 1 / 2 := by
          rw [div_le_div_iff₀ hp_pos (by norm_num)]
          have h1 : (OmegaP S p : ℝ) ≤ (D : ℝ) := by exact_mod_cast hle_D
          have h2 : 2 * (D : ℝ) < (p : ℝ) := by exact_mod_cast h2D_lt
          linarith
        have h1pos : 0 < 1 - (1 : ℝ) / p := by linarith
        have h2pos : 0 < 1 - (OmegaP S p : ℝ) / p := by linarith
        have hlog_fac : Real.log (factor p) =
            -(S.card : ℝ) * Real.log (1 - (1 : ℝ) / p) + Real.log (1 - (OmegaP S p : ℝ) / p) := by
          dsimp only [factor]
          rw [Real.log_mul (zpow_pos h1pos _).ne' h2pos.ne', Real.log_zpow]
          simp
        have hsum_single : ∑ f ∈ S, ((OmegaP {f} p : ℝ) - 1) / (p : ℝ) =
            (OmegaP S p : ℝ) / p - (S.card : ℝ) * ((1 : ℝ) / p) := by
          rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
            hsum_eq, Nat.cast_sum]
          ring
        rw [hlog_fac, hsum_single]
        have hrearr :
            -(S.card : ℝ) * Real.log (1 - (1 : ℝ) / p) + Real.log (1 - (OmegaP S p : ℝ) / p) +
              ((OmegaP S p : ℝ) / p - (S.card : ℝ) * ((1 : ℝ) / p)) =
            -(S.card : ℝ) * (Real.log (1 - (1 : ℝ) / p) + (1 : ℝ) / p) +
              (Real.log (1 - (OmegaP S p : ℝ) / p) + (OmegaP S p : ℝ) / p) := by ring
        rw [hrearr]
        have hb1 := abs_log_one_sub_add_le (by positivity) h1_half
        have hb2 := abs_log_one_sub_add_le (by positivity) hom_half
        have hom_le_D : ((OmegaP S p : ℝ) / p) ^ 2 ≤ (D : ℝ) ^ 2 * ((1 : ℝ) / (p : ℝ) ^ 2) := by
          rw [div_pow]
          have : (OmegaP S p : ℝ) ≤ (D : ℝ) := by exact_mod_cast hle_D
          have hsq : (OmegaP S p : ℝ) ^ 2 ≤ (D : ℝ) ^ 2 := by gcongr
          calc (OmegaP S p : ℝ) ^ 2 / (p : ℝ) ^ 2 ≤ (D : ℝ) ^ 2 / (p : ℝ) ^ 2 := by gcongr
            _ = (D : ℝ) ^ 2 * ((1 : ℝ) / (p : ℝ) ^ 2) := by ring
        calc
          |-(S.card : ℝ) * (Real.log (1 - (1 : ℝ) / p) + (1 : ℝ) / p) +
              (Real.log (1 - (OmegaP S p : ℝ) / p) + (OmegaP S p : ℝ) / p)|
              ≤ |-(S.card : ℝ) * (Real.log (1 - (1 : ℝ) / p) + (1 : ℝ) / p)| +
                |Real.log (1 - (OmegaP S p : ℝ) / p) + (OmegaP S p : ℝ) / p| := abs_add_le _ _
          _ = (S.card : ℝ) * |Real.log (1 - (1 : ℝ) / p) + (1 : ℝ) / p| +
                |Real.log (1 - (OmegaP S p : ℝ) / p) + (OmegaP S p : ℝ) / p| := by
                rw [abs_mul, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
          _ ≤ (S.card : ℝ) * (2 * ((1 : ℝ) / p) ^ 2) + 2 * ((OmegaP S p : ℝ) / p) ^ 2 := by
                gcongr
          _ ≤ (S.card : ℝ) * (2 * ((1 : ℝ) / (p : ℝ) ^ 2)) +
                2 * ((D : ℝ) ^ 2 * ((1 : ℝ) / (p : ℝ) ^ 2)) := by
                have : ((1 : ℝ) / p) ^ 2 = (1 : ℝ) / (p : ℝ) ^ 2 := by ring
                rw [this]; gcongr
          _ = (2 * (S.card : ℝ) + 2 * (D : ℝ) ^ 2) * ((1 : ℝ) / (p : ℝ) ^ 2) := by ring
      · rw [abs_zero]; positivity
    have hdom : Summable (fun p : ℕ =>
        (2 * (S.card : ℝ) + 2 * (D : ℝ) ^ 2) * ((1 : ℝ) / (p : ℝ) ^ 2)) := by
      have h1 : Summable (fun p : ℕ => (1 : ℝ) / (p : ℝ) ^ 2) :=
        Real.summable_one_div_nat_pow.mpr one_lt_two
      exact h1.mul_left _
    exact hdom.of_norm_bounded_eventually_nat (by
      filter_upwards [eventually_gt_atTop P₀] with p hp
      exact hbd p hp)
  have he_lim : Tendsto (fun N : ℕ => ∑ p ∈ Nat.primesBelow N, e p) atTop (𝓝 (∑' p : ℕ, e p)) := by
    have h1 := he_summ.hasSum.tendsto_sum_nat
    refine h1.congr fun N => ?_
    rw [← Finset.sum_filter_of_ne (p := Nat.Prime)]
    · rfl
    · intro p _ hpne
      by_contra hnp
      exact hpne (by simp [e, hnp])
  -- Each single polynomial `f ∈ S` has convergent prime sum (Stage 3)
  choose L_f hLf using fun f : S => tendsto_single_poly_prime_sum (hf f.1 f.2)
  have hsingle_sum : Tendsto
      (fun N : ℕ => ∑ f ∈ S, ∑ p ∈ Nat.primesBelow N, ((OmegaP {f} p : ℝ) - 1) / (p : ℝ))
      atTop (𝓝 (∑ f : S, L_f f)) := by
    have h := tendsto_finsetSum (Finset.univ : Finset S) fun f _ => hLf f
    refine h.congr fun N => ?_
    exact Finset.sum_coe_sort S
      (fun f => ∑ p ∈ Nat.primesBelow N, ((OmegaP {f} p : ℝ) - 1) / (p : ℝ))
  -- Combine to get convergence of `∑_{p < N} log (factor p)`
  set L_tot : ℝ := (∑' p : ℕ, e p) - ∑ f : S, L_f f
  have hlog_lim : Tendsto
      (fun N : ℕ => ∑ p ∈ Nat.primesBelow N, Real.log (factor p)) atTop (𝓝 L_tot) := by
    refine (he_lim.sub hsingle_sum).congr fun N => ?_
    rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    simp [e, (Nat.mem_primesBelow.mp hp).2]
  -- Exponentiate to obtain `BatemanHornPartialProduct S N → Real.exp L_tot > 0`
  refine ⟨Real.exp L_tot, Real.exp_pos L_tot, ?_⟩
  refine ((Real.continuous_exp.tendsto L_tot).comp hlog_lim).congr fun N => ?_
  dsimp only [Function.comp_apply, BatemanHornPartialProduct]
  rw [Real.exp_sum]
  refine Finset.prod_congr rfl fun p hp => ?_
  exact Real.exp_log (hfac_pos p (Nat.mem_primesBelow.mp hp).2)

