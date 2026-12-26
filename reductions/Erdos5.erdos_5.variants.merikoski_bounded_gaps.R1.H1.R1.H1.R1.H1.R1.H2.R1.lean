import OMAReductions.R_Erdos5_erdos_5_variants_merikoski_bounded_gaps_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Reduction Erdos5.erdos_5.variants.merikoski_bounded_gaps.R1.H1.R1.H1.R1.H1.R1.H2.R1
-- of step Erdos5.erdos_5.variants.merikoski_bounded_gaps.R1.H1.R1.H1.R1.H1.R1.H2
-- Credit: @bigdegenenergy

/-!
# Reduction of the Log-Free Zero-Density Estimate (Gallagher 1970 / Selberg / Jutila 1977)

Reduces `Erdos5.erdos_5.variants.merikoski_bounded_gaps.R1.H1.R1.H1.R1.H1.R1.H2`
(`N*(sigma, T, Q) <= C * (Q^2 * T)^(12 * (1 - sigma))` uniformly for `1 <= Q`, `1/2 <= sigma <= 1`,
`1 <= T`) to four independent, unconditionally known analytic number theory components:

- `H1`: Local zero-counting bound for a single primitive nonprincipal Dirichlet L-function
  in `[1 - delta, 1] x [t0 - delta, t0 + delta]`: `O(1 + delta * log (q * (|t0| + 2)))`.
- `H2`: Barban-Vehov / Graham uniform mean-square bound for smoothed Selberg mollifier
  coefficients `a(n) = sum_{d | n} lambda_d`: `sum_{z1 < n <= N} a(n)^2 <= C * N / log (z / z1)`.
- `H3`: Zero detection via the smoothed Selberg mollifier twisted by Selberg's pseudo-character
  `f_r(n) = mu((r, n)) * phi((r, n))` (Mellin contour shift to `Re(s) = 1/2` plus tail truncation).
- `H4`: Hybrid Selberg-Bombieri large sieve inequality combining Gallagher's mean-value lemma
  with the multiplicative and Ramanujan-sum large sieve.
-/

namespace OMA.R_Erdos5_erdos_5_variants_merikoski_bounded_gaps_R1_H1_R1_H1_R1_H1_R1_H2_R1

open Filter Real Finset MeasureTheory
open scoped BigOperators Classical

/-- Local zero-counting bound for a primitive nonprincipal Dirichlet L-function:
the number of zeros (counted with multiplicity) in `[1 - delta, 1] x [t0 - delta, t0 + delta]`
is `O(1 + delta * log (q * (|t0| + 2)))` uniformly for `0 < delta <= 1/2`, `q >= 2`, `t0 : R`. -/
def H1 : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (q : ℕ) [NeZero q], 2 ≤ q →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → χ ≠ 1 →
        ∀ (t₀ δ : ℝ), 0 < δ → δ ≤ (1 / 2 : ℝ) →
          ∀ Z : Finset ℂ,
            (∀ ρ ∈ Z, DirichletCharacter.LFunction χ ρ = 0 ∧
              1 - δ ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im - t₀| ≤ δ) →
            ∑ ρ ∈ Z, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) ≤
              C * (1 + δ * Real.log ((q : ℝ) * (|t₀| + 2)))

/-- Barban-Vehov / Graham uniform mean-square bound for the smoothed Selberg mollifier
coefficients `a(n)`: for `2 <= z1`, `2 * z1 <= z`, and every `N : N`,
`sum_{floor(z1) < n <= N} a(n)^2 <= C * N / log (z / z1)`. -/
def H2 : Prop :=
  let bvWeight (z₁ z : ℝ) (d : ℕ) : ℝ :=
    if (d : ℝ) ≤ z₁ then (ArithmeticFunction.moebius d : ℝ)
    else if (d : ℝ) ≤ z then
      (ArithmeticFunction.moebius d : ℝ) * (Real.log (z / (d : ℝ)) / Real.log (z / z₁))
    else 0
  let bvCoeff (z₁ z : ℝ) (n : ℕ) : ℝ := ∑ d ∈ n.divisors, bvWeight z₁ z d
  ∃ C : ℝ, 0 < C ∧
    ∀ (z₁ z : ℝ), 2 ≤ z₁ → 2 * z₁ ≤ z →
      ∀ N : ℕ,
        ∑ n ∈ Finset.Ioc ⌊z₁⌋₊ N, (bvCoeff z₁ z n) ^ 2 ≤
          C * (N : ℝ) / Real.log (z / z₁)

/-- Zero detection via the smoothed Selberg mollifier twisted by Selberg's pseudo-character
`f_r(n) = mu((r, n)) * phi((r, n))` (Mellin contour shift of `L(s, chi) * K_r(s, chi)` to
`Re(s) = 1/2` plus exponential tail truncation at `N = floor(Y * (log Y)^2)`). -/
def H3 : Prop :=
  let bvWeight (z₁ z : ℝ) (d : ℕ) : ℝ :=
    if (d : ℝ) ≤ z₁ then (ArithmeticFunction.moebius d : ℝ)
    else if (d : ℝ) ≤ z then
      (ArithmeticFunction.moebius d : ℝ) * (Real.log (z / (d : ℝ)) / Real.log (z / z₁))
    else 0
  let bvCoeff (z₁ z : ℝ) (n : ℕ) : ℝ := ∑ d ∈ n.divisors, bvWeight z₁ z d
  let pseudoChar (r n : ℕ) : ℤ :=
    ArithmeticFunction.moebius (Nat.gcd r n) * ((Nat.gcd r n).totient : ℤ)
  ∃ Y₀ : ℝ, 2 ≤ Y₀ ∧
    ∀ (q r : ℕ) [NeZero q], 2 ≤ q → 1 ≤ r → Squarefree r → Nat.Coprime r q →
      ∀ (χ : DirichletCharacter ℂ q), χ.IsPrimitive → χ ≠ 1 →
        ∀ (ρ : ℂ), DirichletCharacter.LFunction χ ρ = 0 →
          (9 / 10 : ℝ) ≤ ρ.re → ρ.re ≤ 1 →
          ∀ (z₁ z Y : ℝ), 2 ≤ z₁ → 2 * z₁ ≤ z → Y₀ ≤ Y →
            ((q : ℝ) * (|ρ.im| + 2)) ^ (3 / 10 : ℝ) * (r : ℝ) ^ (3 / 5 : ℝ) *
              z ^ (1 / 2 : ℝ) ≤ Y ^ (7 / 20 : ℝ) →
            (1 / 2 : ℝ) ≤
              ‖∑ n ∈ Finset.Ioc ⌊z₁⌋₊ ⌊Y * (Real.log Y) ^ 2⌋₊,
                (bvCoeff z₁ z n : ℂ) * (pseudoChar r n : ℂ) * χ (n : ZMod q) *
                  ((n : ℂ) ^ (-ρ)) * (Real.exp (-(n : ℝ) / Y) : ℂ)‖

/-- Hybrid Selberg-Bombieri large sieve inequality for Dirichlet polynomials twisted by
primitive characters `chi mod q` (`q <= Q`) and Selberg pseudo-characters `f_r` (`r <= R0`
squarefree, `(r, q) = 1`). -/
def H4 : Prop :=
  let pseudoChar (r n : ℕ) : ℤ :=
    ArithmeticFunction.moebius (Nat.gcd r n) * ((Nat.gcd r n).totient : ℤ)
  ∃ C : ℝ, 0 < C ∧
    ∀ (Q R₀ : ℕ) (U : ℝ), 1 ≤ Q → 1 ≤ R₀ → 1 ≤ U →
      ∀ (M N : ℕ) (c : ℕ → ℂ), 1 ≤ M →
        ∑ q ∈ Finset.range Q,
          ((q + 1 : ℝ) / ((q + 1).totient : ℝ)) *
            ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ (q + 1) => χ.IsPrimitive),
              ∑ r ∈ (Finset.Icc 1 R₀).filter (fun r => Squarefree r ∧ Nat.Coprime r (q + 1)),
                (1 / (r.totient : ℝ)) *
                  ∫ t in (-U)..U,
                    ‖∑ n ∈ Finset.Icc M N,
                      c n * (pseudoChar r n : ℂ) * χ (n : ZMod (q + 1)) *
                        ((n : ℂ) ^ (-(Complex.I * (t : ℂ))))‖ ^ 2 ≤
        C * ∑ n ∈ Finset.Icc M N,
          (((Q : ℝ) ^ 2 * (R₀ : ℝ) ^ 2 * U + (n : ℝ)) * ‖c n‖ ^ 2)

section Helpers

private noncomputable def bvWeight (z₁ z : ℝ) (d : ℕ) : ℝ :=
  if (d : ℝ) ≤ z₁ then (ArithmeticFunction.moebius d : ℝ)
  else if (d : ℝ) ≤ z then
    (ArithmeticFunction.moebius d : ℝ) * (Real.log (z / (d : ℝ)) / Real.log (z / z₁))
  else 0

private noncomputable def bvCoeff (z₁ z : ℝ) (n : ℕ) : ℝ :=
  ∑ d ∈ n.divisors, bvWeight z₁ z d

private def pseudoChar (r n : ℕ) : ℤ :=
  ArithmeticFunction.moebius (Nat.gcd r n) * ((Nat.gcd r n).totient : ℤ)

private lemma sum_union_le' {α : Type*} [DecidableEq α] {s t : Finset α} {f : α → ℝ}
    (hf : ∀ x ∈ s ∪ t, 0 ≤ f x) :
    ∑ x ∈ s ∪ t, f x ≤ (∑ x ∈ s, f x) + ∑ x ∈ t, f x := by
  have h1 := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have h2 : 0 ≤ ∑ x ∈ s ∩ t, f x :=
    Finset.sum_nonneg (fun x hx => hf x (Finset.mem_union_left t (Finset.mem_inter.mp hx).1))
  linarith

private lemma sum_image_le_of_nonneg' {α β : Type*} [DecidableEq β] {s : Finset α} {g : α → β}
    {f : β → ℝ} (hf : ∀ x ∈ s, 0 ≤ f (g x)) :
    ∑ y ∈ s.image g, f y ≤ ∑ x ∈ s, f (g x) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.image_insert, Finset.sum_insert ha]
    have hft : ∀ x ∈ t, 0 ≤ f (g x) := fun x hx => hf x (Finset.mem_insert_of_mem hx)
    have hfa : 0 ≤ f (g a) := hf a (Finset.mem_insert_self a t)
    by_cases hmem : g a ∈ t.image g
    · rw [Finset.insert_eq_of_mem hmem]
      linarith [ih hft]
    · rw [Finset.sum_insert hmem]
      linarith [ih hft]

private lemma sum_biUnion_le_of_nonneg' {α β : Type*} [DecidableEq β] {s : Finset α}
    {t : α → Finset β} {f : β → ℝ} (hf : ∀ a ∈ s, ∀ b ∈ t a, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a u ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hfu : ∀ x ∈ u, ∀ b ∈ t x, 0 ≤ f b := fun x hx => hf x (Finset.mem_insert_of_mem hx)
    have h1 : ∑ b ∈ t a ∪ u.biUnion t, f b ≤ (∑ b ∈ t a, f b) + ∑ b ∈ u.biUnion t, f b := by
      apply sum_union_le'
      intro b hb
      rcases Finset.mem_union.mp hb with hba | hbu
      · exact hf a (Finset.mem_insert_self a u) b hba
      · obtain ⟨x, hx, hbx⟩ := Finset.mem_biUnion.mp hbu
        exact hfu x hx b hbx
    linarith [ih hfu]

private noncomputable def primNonprinc (d : ℕ) : Finset (DirichletCharacter ℂ d) :=
  (Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ.IsPrimitive)).erase 1

private lemma primNonprinc_eq_any {d : ℕ} (inst : DecidableEq (DirichletCharacter ℂ d))
    (pinst : DecidablePred (fun χ : DirichletCharacter ℂ d => χ.IsPrimitive)) :
    @Finset.erase _ inst (@Finset.filter _ (fun χ : DirichletCharacter ℂ d => χ.IsPrimitive) pinst
      Finset.univ) 1 = primNonprinc d := by
  ext χ
  simp [primNonprinc]

private lemma mem_primNonprinc {d : ℕ} {χ : DirichletCharacter ℂ d} :
    χ ∈ primNonprinc d ↔ χ ≠ 1 ∧ χ.IsPrimitive := by
  simp [primNonprinc]

private lemma primNonprinc_subset_prim (d : ℕ)
    (pinst : DecidablePred (fun χ : DirichletCharacter ℂ d => χ.IsPrimitive)) :
    primNonprinc d ⊆ @Finset.filter _ (fun χ : DirichletCharacter ℂ d => χ.IsPrimitive) pinst Finset.univ := by
  intro χ hχ
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mem_primNonprinc.mp hχ).2⟩

private lemma primNonprinc_one : primNonprinc 1 = ∅ := by
  ext χ
  simp only [primNonprinc, Finset.notMem_empty, iff_false, Finset.mem_erase]
  intro h
  exact h.1 (DirichletCharacter.level_one χ)

private lemma card_primNonprinc_le (q : ℕ) [NeZero q] : (primNonprinc q).card ≤ q := by
  have h1 : (primNonprinc q).card ≤ Fintype.card (DirichletCharacter ℂ q) :=
    Finset.card_le_univ _
  have h2 : Fintype.card (DirichletCharacter ℂ q) = Nat.card (DirichletCharacter ℂ q) :=
    Nat.card_eq_fintype_card.symm
  have h3 : Nat.card (DirichletCharacter ℂ q) = q.totient :=
    DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
  exact h1.trans (by rw [h2, h3]; exact Nat.totient_le q)

/- ### Part 1: Harmonic-totient Euler-product lower bound -/

private lemma log_le_harmonic_Ico {R₀ : ℕ} (hR : 1 ≤ R₀) :
    Real.log (R₀ : ℝ) ≤ ∑ n ∈ Finset.Ico 1 R₀, (1 / (n : ℝ)) := by
  induction R₀, hR using Nat.le_induction with
  | base =>
    simp
  | succ k hk ih =>
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hstep : Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) ≤ 1 / (k : ℝ) := by
      rw [← Real.log_div hk1_pos.ne' hk_pos.ne']
      have h1 : Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)) ≤ (((k + 1 : ℕ) : ℝ) / (k : ℝ)) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hk1_pos hk_pos)
      have h2 : (((k + 1 : ℕ) : ℝ) / (k : ℝ)) - 1 = 1 / (k : ℝ) := by
        push_cast; field_simp [hk_pos.ne']; ring
      linarith
    have hIco : Finset.Ico 1 (k + 1) = insert k (Finset.Ico 1 k) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hnotmem : k ∉ Finset.Ico 1 k := by simp
    rw [hIco, Finset.sum_insert hnotmem]
    linarith

private lemma log_le_harmonic_sum {R₀ : ℕ} (hR : 1 ≤ R₀) :
    Real.log (R₀ : ℝ) ≤ ∑ n ∈ Finset.Icc 1 R₀, (1 / (n : ℝ)) := by
  refine (log_le_harmonic_Ico hR).trans ?_
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
  intro x hx
  simp only [Finset.mem_Ico, Finset.mem_Icc] at hx ⊢
  omega

private lemma sum_smooth_inv_le_prod (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (N : ℕ) :
    ∑ m ∈ (Finset.Icc 1 N).filter (fun m => m.primeFactors ⊆ P), (1 / (m : ℝ)) ≤
      ∏ p ∈ P, ((p : ℝ) / ((p : ℝ) - 1)) := by
  induction P using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    have hsub : (Finset.Icc 1 N).filter (fun m => m.primeFactors ⊆ ∅) ⊆ {1} := by
      intro m hm
      rw [Finset.mem_filter, Finset.mem_Icc] at hm
      rw [Finset.mem_singleton]
      have hemp : m.primeFactors = ∅ := Finset.subset_empty.mp hm.2
      have hfac := Nat.prod_primeFactors_pow_factorization (by omega : m ≠ 0)
      rw [hemp, Finset.prod_empty] at hfac
      exact hfac
    calc ∑ m ∈ (Finset.Icc 1 N).filter (fun m => m.primeFactors ⊆ ∅), (1 / (m : ℝ))
        ≤ ∑ m ∈ ({1} : Finset ℕ), (1 / (m : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = 1 := by simp
  | @insert p s hp_notin ih =>
    have hp : p.Prime := hP p (Finset.mem_insert_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq => hP q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert hp_notin]
    set S_s := (Finset.Icc 1 N).filter (fun m => m.primeFactors ⊆ s)
    set S_ps := (Finset.Icc 1 N).filter (fun m => m.primeFactors ⊆ insert p s)
    set f : ℕ × ℕ → ℕ := fun x => p ^ x.1 * x.2
    have hcover : S_ps ⊆ (Finset.range (N + 1) ×ˢ S_s).image f := by
      intro m hm
      rw [Finset.mem_filter, Finset.mem_Icc] at hm
      set k := m.factorization p
      have hpk_dvd : p ^ k ∣ m := Nat.ordProj_dvd m p
      set m' := m / p ^ k
      have hm_eq : p ^ k * m' = m := Nat.mul_div_cancel' hpk_dvd
      have hpk_pos : 0 < p ^ k := pow_pos hp.pos k
      have hm'_pos : 0 < m' := by
        by_contra h0
        have hm'0 : m' = 0 := Nat.eq_zero_of_not_pos h0
        rw [hm'0, mul_zero] at hm_eq
        omega
      have hm'_le : m' ≤ N := by
        have h1 : m' ≤ p ^ k * m' := Nat.le_mul_of_pos_left m' hpk_pos
        omega
      have hk_le : k ≤ N := by
        have h1 : 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp.two_le k
        have h2 : k < 2 ^ k := Nat.lt_two_pow_self
        have h3 : p ^ k ≤ m := Nat.le_of_dvd (by omega) hpk_dvd
        omega
      have hp_ndvd : ¬ p ∣ m' := Nat.not_dvd_ordCompl hp (by omega)
      have hm'_pf : m'.primeFactors ⊆ s := by
        intro q hq
        have hq_mem : q ∈ m.primeFactors := by
          rw [Nat.mem_primeFactors] at hq ⊢
          exact ⟨hq.1, hq.2.1.trans (hm_eq ▸ dvd_mul_left m' (p ^ k)), by omega⟩
        have hq_ins := hm.2 hq_mem
        rcases Finset.mem_insert.mp hq_ins with rfl | hqs
        · exfalso; exact hp_ndvd (Nat.dvd_of_mem_primeFactors hq)
        · exact hqs
      rw [Finset.mem_image]
      refine ⟨(k, m'), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm'_pos, hm'_le⟩, hm'_pf⟩⟩, hm_eq⟩
    have hsum_le : ∑ m ∈ S_ps, (1 / (m : ℝ)) ≤
        ∑ x ∈ Finset.range (N + 1) ×ˢ S_s, (1 / (f x : ℝ)) := by
      calc ∑ m ∈ S_ps, (1 / (m : ℝ))
          ≤ ∑ m ∈ (Finset.range (N + 1) ×ˢ S_s).image f, (1 / (m : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hcover (fun _ _ _ => by positivity)
        _ ≤ ∑ x ∈ Finset.range (N + 1) ×ˢ S_s, (1 / (f x : ℝ)) :=
            sum_image_le_of_nonneg' (fun _ _ => by positivity)
    have hprod_eq : ∑ x ∈ Finset.range (N + 1) ×ˢ S_s, (1 / (f x : ℝ)) =
        (∑ k ∈ Finset.range (N + 1), ((p : ℝ)⁻¹) ^ k) * (∑ m' ∈ S_s, (1 / (m' : ℝ))) := by
      rw [Finset.sum_product, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m' _
      dsimp only [f]
      push_cast
      rw [one_div, one_div, inv_pow, mul_inv]
    have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
    have hpinv_lt1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp_gt1
    have hgeom : ∑ k ∈ Finset.range (N + 1), ((p : ℝ)⁻¹) ^ k ≤ (p : ℝ) / ((p : ℝ) - 1) := by
      rw [geom_sum_eq hpinv_lt1.ne]
      have h1 : 0 ≤ ((p : ℝ)⁻¹) ^ (N + 1) := by positivity
      have h2 : (1 : ℝ) - (p : ℝ)⁻¹ = ((p : ℝ) - 1) / (p : ℝ) := by
        field_simp [hp_gt1.ne']
      have hden_pos : 0 < (1 : ℝ) - (p : ℝ)⁻¹ := by linarith
      calc (((p : ℝ)⁻¹) ^ (N + 1) - 1) / ((p : ℝ)⁻¹ - 1)
          = (1 - ((p : ℝ)⁻¹) ^ (N + 1)) / (1 - (p : ℝ)⁻¹) := by
            rw [← neg_div_neg_eq]; ring_nf
        _ ≤ 1 / (1 - (p : ℝ)⁻¹) := by gcongr; linarith
        _ = (p : ℝ) / ((p : ℝ) - 1) := by rw [h2]; field_simp [hp_gt1.ne']
    have hprod_nn : 0 ≤ ∏ q ∈ s, ((q : ℝ) / ((q : ℝ) - 1)) := by
      apply Finset.prod_nonneg
      intro q hq
      have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (hs q hq).one_lt
      exact div_nonneg (by linarith) (by linarith)
    calc ∑ m ∈ S_ps, (1 / (m : ℝ))
        ≤ (∑ k ∈ Finset.range (N + 1), ((p : ℝ)⁻¹) ^ k) * (∑ m' ∈ S_s, (1 / (m' : ℝ))) :=
          hsum_le.trans_eq hprod_eq
      _ ≤ ((p : ℝ) / ((p : ℝ) - 1)) * ∏ q ∈ s, ((q : ℝ) / ((q : ℝ) - 1)) :=
          mul_le_mul hgeom (ih hs) (Finset.sum_nonneg fun _ _ => by positivity)
            (div_nonneg (by linarith) (by linarith))

private lemma prod_primeFactors_div_eq_div_totient {q : ℕ} (hq : 1 ≤ q) :
    ∏ p ∈ q.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) = (q : ℝ) / (q.totient : ℝ) := by
  have hmul := Nat.totient_mul_prod_primeFactors q
  have hmulR : (q.totient : ℝ) * ∏ p ∈ q.primeFactors, (p : ℝ) =
      (q : ℝ) * ∏ p ∈ q.primeFactors, ((p : ℝ) - 1) := by
    have hcast : ((q.totient * ∏ p ∈ q.primeFactors, p : ℕ) : ℝ) =
        ((q * ∏ p ∈ q.primeFactors, (p - 1) : ℕ) : ℝ) := by exact_mod_cast hmul
    push_cast at hcast
    rw [hcast]
    congr 1
    apply Finset.prod_congr rfl
    intro p hp
    have hp1 : 1 ≤ p := (Nat.prime_of_mem_primeFactors hp).one_lt.le
    simpa using Nat.cast_sub (R := ℝ) hp1
  have htot_pos : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hden_ne : (∏ p ∈ q.primeFactors, ((p : ℝ) - 1)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro p hp
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
    linarith
  rw [Finset.prod_div_distrib, div_eq_div_iff hden_ne htot_pos.ne']
  linarith

private lemma harmonic_totient_lower {q R₀ : ℕ} (hq : 1 ≤ q) (hR : 1 ≤ R₀) :
    Real.log (R₀ : ℝ) ≤
      ((q : ℝ) / (q.totient : ℝ)) *
        ∑ r ∈ (Finset.Icc 1 R₀).filter (fun r => Squarefree r ∧ Nat.Coprime r q),
          (1 / (r.totient : ℝ)) := by
  set Sq := (Finset.Icc 1 R₀).filter (fun m => m.primeFactors ⊆ q.primeFactors)
  set Rset := (Finset.Icc 1 R₀).filter (fun r => Squarefree r ∧ Nat.Coprime r q)
  set Sr : ℕ → Finset ℕ := fun r =>
    (Finset.Icc 1 R₀).filter (fun c => c.primeFactors ⊆ r.primeFactors)
  -- Every n in Icc 1 R0 factors as n = a * (r * c) with a in Sq, r in Rset, c in Sr r
  set T : Finset (ℕ × ℕ × ℕ) :=
    Sq.biUnion (fun a => Rset.biUnion (fun r => (Sr r).image (fun c => (a, r, c))))
  set prod3 : ℕ × ℕ × ℕ → ℕ := fun x => x.1 * (x.2.1 * x.2.2)
  have hcover : Finset.Icc 1 R₀ ⊆ T.image prod3 := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    have hn0 : n ≠ 0 := by omega
    set P1 := n.primeFactors.filter (fun p => p ∈ q.primeFactors)
    set P2 := n.primeFactors.filter (fun p => p ∉ q.primeFactors)
    set a := ∏ p ∈ P1, p ^ n.factorization p
    set b := ∏ p ∈ P2, p ^ n.factorization p
    have hab : a * b = n := by
      have hdisj : Disjoint P1 P2 := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
      have hunion : P1 ∪ P2 = n.primeFactors := by
        ext p; simp only [P1, P2, Finset.mem_union, Finset.mem_filter]; tauto
      rw [← Finset.prod_union hdisj, hunion]
      exact (Nat.prod_primeFactors_pow_factorization hn0).symm
    have ha_pos : 0 < a := Finset.prod_pos (fun p hp =>
      pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos _)
    have hb_pos : 0 < b := Finset.prod_pos (fun p hp =>
      pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos _)
    have ha_le : a ≤ R₀ := by
      have h1 : a ≤ a * b := Nat.le_mul_of_pos_right a hb_pos
      omega
    have hb_le : b ≤ R₀ := by
      have h1 : b ≤ a * b := Nat.le_mul_of_pos_left b ha_pos
      omega
    have ha_pf : a.primeFactors ⊆ q.primeFactors := by
      intro p hp
      have hpP : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hp_dvd : p ∣ a := Nat.dvd_of_mem_primeFactors hp
      obtain ⟨p', hp'_mem, hpp'⟩ := (hpP.prime.dvd_finsetProd_iff _).mp hp_dvd
      have hp'P : p'.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp'_mem).1
      have hpp'_dvd : p ∣ p' := hpP.dvd_of_dvd_pow hpp'
      have heq : p = p' := (Nat.prime_dvd_prime_iff_eq hpP hp'P).mp hpp'_dvd
      exact heq ▸ (Finset.mem_filter.mp hp'_mem).2
    set r := ∏ p ∈ b.primeFactors, p
    have hr_dvd_b : r ∣ b := Nat.prod_primeFactors_dvd b
    have hr_pos : 0 < r := Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
    have hr_le : r ≤ R₀ := (Nat.le_of_dvd hb_pos hr_dvd_b).trans hb_le
    have hr_sq : Squarefree r := by
      rw [Nat.squarefree_iff_prime_squarefree]
      -- Use Nat.prod_primeFactors_squarefree or pairwise coprime primes
      intro p hpP hpp
      have hp_dvd : p ∣ r := (dvd_mul_left p p).trans hpp
      have hp_mem : p ∈ b.primeFactors := by
        obtain ⟨p', hp'_mem, hpp'⟩ := (hpP.prime.dvd_finsetProd_iff _).mp hp_dvd
        have heq : p = p' := (Nat.prime_dvd_prime_iff_eq hpP (Nat.prime_of_mem_primeFactors hp'_mem)).mp hpp'
        exact heq ▸ hp'_mem
      have hrew : r = p * ∏ q' ∈ b.primeFactors.erase p, q' :=
        (Finset.mul_prod_erase b.primeFactors id hp_mem).symm
      rw [hrew] at hpp
      have hpdvd2 : p ∣ ∏ q' ∈ b.primeFactors.erase p, q' :=
        (Nat.mul_dvd_mul_iff_left hpP.pos).mp hpp
      obtain ⟨q', hq'_mem, hpq'⟩ := (hpP.prime.dvd_finsetProd_iff _).mp hpdvd2
      have hq'P : q'.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hq'_mem)
      have heq : p = q' := (Nat.prime_dvd_prime_iff_eq hpP hq'P).mp hpq'
      exact (Finset.ne_of_mem_erase hq'_mem) heq.symm
    have hb_pf_disj : ∀ p ∈ b.primeFactors, p ∉ q.primeFactors := by
      intro p hp
      have hpP : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hp_dvd : p ∣ b := Nat.dvd_of_mem_primeFactors hp
      obtain ⟨p', hp'_mem, hpp'⟩ := (hpP.prime.dvd_finsetProd_iff _).mp hp_dvd
      have hp'P : p'.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp'_mem).1
      have heq : p = p' := (Nat.prime_dvd_prime_iff_eq hpP hp'P).mp (hpP.dvd_of_dvd_pow hpp')
      exact heq ▸ (Finset.mem_filter.mp hp'_mem).2
    have hr_cop : Nat.Coprime r q := by
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne
      obtain ⟨p, hpP, hp_dvd⟩ := Nat.exists_prime_and_dvd hne
      have hp_r : p ∣ r := hp_dvd.trans (Nat.gcd_dvd_left r q)
      have hp_q : p ∣ q := hp_dvd.trans (Nat.gcd_dvd_right r q)
      have hp_b : p ∈ b.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hpP, hp_r.trans hr_dvd_b, hb_pos.ne'⟩
      exact hb_pf_disj p hp_b (Nat.mem_primeFactors.mpr ⟨hpP, hp_q, by omega⟩)
    set c := b / r
    have hrc : r * c = b := Nat.mul_div_cancel' hr_dvd_b
    have hc_pos : 0 < c := by
      by_contra h0
      have hc0 : c = 0 := Nat.eq_zero_of_not_pos h0
      rw [hc0, mul_zero] at hrc
      omega
    have hc_le : c ≤ R₀ := by
      have h1 : c ≤ r * c := Nat.le_mul_of_pos_left c hr_pos
      omega
    have hc_pf : c.primeFactors ⊆ r.primeFactors := by
      intro p hp
      have hpP : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hp_b : p ∈ b.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hpP, (Nat.dvd_of_mem_primeFactors hp).trans (hrc ▸ dvd_mul_left c r), hb_pos.ne'⟩
      rw [Nat.primeFactors_prod_primeFactors]
      exact hp_b
    rw [Finset.mem_image]
    refine ⟨(a, r, c), ?_, ?_⟩
    · rw [Finset.mem_biUnion]
      refine ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ha_pos, ha_le⟩, ha_pf⟩, ?_⟩
      rw [Finset.mem_biUnion]
      refine ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hr_pos, hr_le⟩, hr_sq, hr_cop⟩, ?_⟩
      rw [Finset.mem_image]
      exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hc_pos, hc_le⟩, hc_pf⟩, rfl⟩
    · dsimp only [prod3]; rw [hrc, hab]
  have hsum_T : ∑ x ∈ T, (1 / (prod3 x : ℝ)) ≤
      (∑ a ∈ Sq, (1 / (a : ℝ))) *
        ∑ r ∈ Rset, (1 / (r : ℝ)) * (∑ c ∈ Sr r, (1 / (c : ℝ))) := by
    dsimp only [T]
    calc ∑ x ∈ Sq.biUnion (fun a => Rset.biUnion (fun r => (Sr r).image (fun c => (a, r, c)))),
            (1 / (prod3 x : ℝ))
        ≤ ∑ a ∈ Sq, ∑ x ∈ Rset.biUnion (fun r => (Sr r).image (fun c => (a, r, c))),
            (1 / (prod3 x : ℝ)) :=
          sum_biUnion_le_of_nonneg' (fun _ _ _ _ => by positivity)
      _ ≤ ∑ a ∈ Sq, ∑ r ∈ Rset, ∑ x ∈ (Sr r).image (fun c => (a, r, c)),
            (1 / (prod3 x : ℝ)) := by
          apply Finset.sum_le_sum; intro a _
          exact sum_biUnion_le_of_nonneg' (fun _ _ _ _ => by positivity)
      _ ≤ ∑ a ∈ Sq, ∑ r ∈ Rset, ∑ c ∈ Sr r, (1 / (prod3 (a, r, c) : ℝ)) := by
          apply Finset.sum_le_sum; intro a _
          apply Finset.sum_le_sum; intro r _
          exact sum_image_le_of_nonneg' (fun _ _ => by positivity)
      _ = (∑ a ∈ Sq, (1 / (a : ℝ))) *
            ∑ r ∈ Rset, (1 / (r : ℝ)) * (∑ c ∈ Sr r, (1 / (c : ℝ))) := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl; intro a _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro r _
          rw [Finset.mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro c _
          dsimp only [prod3]
          push_cast
          ring
  have hSq_le : ∑ a ∈ Sq, (1 / (a : ℝ)) ≤ (q : ℝ) / (q.totient : ℝ) := by
    rw [← prod_primeFactors_div_eq_div_totient hq]
    exact sum_smooth_inv_le_prod q.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp) R₀
  have hSr_le : ∀ r ∈ Rset, (1 / (r : ℝ)) * (∑ c ∈ Sr r, (1 / (c : ℝ))) ≤ 1 / (r.totient : ℝ) := by
    intro r hr
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).1
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
    have h1 : ∑ c ∈ Sr r, (1 / (c : ℝ)) ≤ (r : ℝ) / (r.totient : ℝ) := by
      rw [← prod_primeFactors_div_eq_div_totient hr1]
      exact sum_smooth_inv_le_prod r.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp) R₀
    calc (1 / (r : ℝ)) * (∑ c ∈ Sr r, (1 / (c : ℝ)))
        ≤ (1 / (r : ℝ)) * ((r : ℝ) / (r.totient : ℝ)) := by gcongr
      _ = 1 / (r.totient : ℝ) := by field_simp [hr_pos.ne']
  calc Real.log (R₀ : ℝ)
      ≤ ∑ n ∈ Finset.Icc 1 R₀, (1 / (n : ℝ)) := log_le_harmonic_sum hR
    _ ≤ ∑ n ∈ T.image prod3, (1 / (n : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hcover (fun _ _ _ => by positivity)
    _ ≤ ∑ x ∈ T, (1 / (prod3 x : ℝ)) :=
        sum_image_le_of_nonneg' (fun _ _ => by positivity)
    _ ≤ (∑ a ∈ Sq, (1 / (a : ℝ))) *
          ∑ r ∈ Rset, (1 / (r : ℝ)) * (∑ c ∈ Sr r, (1 / (c : ℝ))) := hsum_T
    _ ≤ ((q : ℝ) / (q.totient : ℝ)) * ∑ r ∈ Rset, (1 / (r.totient : ℝ)) := by
        apply mul_le_mul hSq_le (Finset.sum_le_sum hSr_le)
          (Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity))
          (by positivity)

/- ### Part 2: Disk mean-value inequality and disjoint-disk L2 bound -/

private lemma circle_l2_lower (F : ℂ → ℂ) (hF : Differentiable ℂ F) (ρ : ℂ) {s : ℝ} (hs : 0 < s) :
    ‖F ρ‖ ^ 2 ≤
      (2 * Real.pi)⁻¹ *
        ∫ θ in (-Real.pi)..Real.pi,
          ‖F (ρ + (s : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2 := by
  have havg : Real.circleAverage F ρ s = F ρ := hF.diffContOnCl.circleAverage
  rw [Real.circleAverage_def] at havg
  have hper : Function.Periodic (fun θ : ℝ => F (circleMap ρ s θ)) (2 * Real.pi) :=
    (periodic_circleMap ρ s).comp F
  have hint_per : ∫ θ in (0 : ℝ)..(2 * Real.pi), F (circleMap ρ s θ) =
      ∫ θ in (-Real.pi)..Real.pi, F (circleMap ρ s θ) := by
    have h1 := hper.intervalIntegral_add_eq (-Real.pi) 0
    simpa [show (-Real.pi : ℝ) + 2 * Real.pi = Real.pi by ring] using h1.symm
  have hnorm : ‖F ρ‖ ≤ (2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..Real.pi, ‖F (circleMap ρ s θ)‖ := by
    rw [← havg, hint_per, norm_smul, Real.norm_of_nonneg (by positivity)]
    gcongr
    exact intervalIntegral.norm_integral_le_integral_norm (by linarith [Real.pi_pos])
  have hcont : Continuous (fun θ : ℝ => ‖F (circleMap ρ s θ)‖) :=
    (hF.continuous.comp (continuous_circleMap ρ s)).norm
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hcs : (∫ θ in (-Real.pi)..Real.pi, ‖F (circleMap ρ s θ)‖) ^ 2 ≤
      (2 * Real.pi) * ∫ θ in (-Real.pi)..Real.pi, ‖F (circleMap ρ s θ)‖ ^ 2 := by
    set M : ℝ := (∫ x in (-Real.pi)..Real.pi, ‖F (circleMap ρ s x)‖) / (2 * Real.pi)
    have h0 : 0 ≤ ∫ θ in (-Real.pi)..Real.pi, (‖F (circleMap ρ s θ)‖ - M) ^ 2 :=
      intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) (fun _ _ => sq_nonneg _)
    have hexp : ∀ θ : ℝ, (‖F (circleMap ρ s θ)‖ - M) ^ 2 =
        ‖F (circleMap ρ s θ)‖ ^ 2 - 2 * M * ‖F (circleMap ρ s θ)‖ + M ^ 2 := fun _ => by ring
    simp_rw [hexp] at h0
    have hi1 : IntervalIntegrable (fun θ => ‖F (circleMap ρ s θ)‖ ^ 2) volume (-Real.pi) Real.pi :=
      (hcont.pow 2).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun θ => 2 * M * ‖F (circleMap ρ s θ)‖) volume (-Real.pi) Real.pi :=
      (hcont.const_mul _).intervalIntegrable _ _
    have hi3 : IntervalIntegrable (fun _ : ℝ => M ^ 2) volume (-Real.pi) Real.pi :=
      intervalIntegrable_const
    rw [intervalIntegral.integral_add (hi1.sub hi2) hi3,
      intervalIntegral.integral_sub hi1 hi2,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul] at h0
    have hlen : Real.pi - (-Real.pi) = 2 * Real.pi := by ring
    rw [hlen] at h0
    have hM : ∫ x in (-Real.pi)..Real.pi, ‖F (circleMap ρ s x)‖ = (2 * Real.pi) * M := by
      dsimp only [M]; field_simp [h2pi_pos.ne']
    rw [hM] at h0 ⊢
    nlinarith [Real.pi_pos]
  have hsq : ‖F ρ‖ ^ 2 ≤ ((2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..Real.pi, ‖F (circleMap ρ s θ)‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have hmap : ∀ θ : ℝ, circleMap ρ s θ = ρ + (s : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) := by
    intro θ; simp [circleMap, mul_comm Complex.I]
  simp_rw [hmap] at hsq hcs
  calc ‖F ρ‖ ^ 2
      ≤ (2 * Real.pi)⁻¹ ^ 2 *
          (∫ θ in (-Real.pi)..Real.pi, ‖F (ρ + (s : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖) ^ 2 := by
        simpa [mul_pow] using hsq
    _ ≤ (2 * Real.pi)⁻¹ ^ 2 *
          ((2 * Real.pi) * ∫ θ in (-Real.pi)..Real.pi,
            ‖F (ρ + (s : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2) := by
        gcongr
    _ = (2 * Real.pi)⁻¹ *
          ∫ θ in (-Real.pi)..Real.pi, ‖F (ρ + (s : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2 := by
        field_simp [h2pi_pos.ne']

private lemma disk_mean_value_sq (F : ℂ → ℂ) (hF : Differentiable ℂ F) (ρ : ℂ)
    {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ‖F ρ‖ ^ 2 ≤ (1 / (Real.pi * r₀ ^ 2)) * ∫ z in Metric.ball ρ r₀, ‖F z‖ ^ 2 := by
  let g : ℂ → ℝ := Set.indicator (Metric.ball 0 r₀) (fun z => ‖F (ρ + z)‖ ^ 2)
  have hball_eq : ∫ z in Metric.ball ρ r₀, ‖F z‖ ^ 2 = ∫ z : ℂ, g z := by
    rw [← MeasureTheory.integral_indicator measurableSet_ball]
    have htr := MeasureTheory.integral_add_left_eq_self (μ := (volume : Measure ℂ))
      (fun z : ℂ => Set.indicator (Metric.ball ρ r₀) (fun w => ‖F w‖ ^ 2) z) ρ
    rw [← htr]
    congr 1
    ext z
    simp only [g, Set.indicator, Metric.mem_ball, dist_eq_norm, sub_zero, add_sub_cancel_left]
  have hpolar : ∫ z : ℂ, g z =
      ∫ p in Set.Ioo (0 : ℝ) r₀ ×ˢ Set.Ioo (-Real.pi) Real.pi,
        p.1 * ‖F (ρ + Complex.polarCoord.symm p)‖ ^ 2 := by
    rw [← Complex.integral_comp_polarCoord_symm g]
    have hset_eq : (Set.Ioo (0 : ℝ) r₀ ×ˢ Set.Ioo (-Real.pi) Real.pi) ⊆
        Complex.polarCoord.target := by
      rw [Complex.polarCoord_target]
      exact Set.prod_mono (fun _ hx => hx.1) Set.Subset.rfl
    calc ∫ p in Complex.polarCoord.target, p.1 • g (Complex.polarCoord.symm p)
        = ∫ p in Set.Ioo (0 : ℝ) r₀ ×ˢ Set.Ioo (-Real.pi) Real.pi,
            p.1 • g (Complex.polarCoord.symm p) := by
          refine MeasureTheory.setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
            (by rw [Complex.polarCoord_target]; exact (measurableSet_Ioi.prod measurableSet_Ioo).nullMeasurableSet)
            hset_eq ?_
          filter_upwards with p hp
          rw [Complex.polarCoord_target] at hp
          have hp1 : p.1 > 0 := hp.1.1
          have hp2 : p.2 ∈ Set.Ioo (-Real.pi) Real.pi := hp.1.2
          have hnotlt : ¬ p.1 < r₀ := fun hlt => hp.2 ⟨⟨hp1, hlt⟩, hp2⟩
          simp only [g, Set.indicator, Metric.mem_ball, dist_eq_norm, sub_zero,
            Complex.norm_polarCoord_symm, abs_of_pos hp1, hnotlt, ↓reduceIte, smul_zero]
      _ = ∫ p in Set.Ioo (0 : ℝ) r₀ ×ˢ Set.Ioo (-Real.pi) Real.pi,
            p.1 * ‖F (ρ + Complex.polarCoord.symm p)‖ ^ 2 := by
          refine MeasureTheory.setIntegral_congr_fun
            (measurableSet_Ioo.prod measurableSet_Ioo) (fun p hp => ?_)
          simp only [g, Set.indicator, Metric.mem_ball, dist_eq_norm, sub_zero,
            Complex.norm_polarCoord_symm, abs_of_pos hp.1.1, hp.1.2, ↓reduceIte, smul_eq_mul]
  have hcont_polar : Continuous (fun p : ℝ × ℝ => p.1 * ‖F (ρ + Complex.polarCoord.symm p)‖ ^ 2) := by
    have hrew : (fun p : ℝ × ℝ => p.1 * ‖F (ρ + Complex.polarCoord.symm p)‖ ^ 2) =
        fun p : ℝ × ℝ =>
          p.1 * ‖F (ρ + (p.1 : ℂ) * ((Real.cos p.2 : ℂ) + (Real.sin p.2 : ℂ) * Complex.I))‖ ^ 2 := by
      ext p; rw [Complex.polarCoord_symm_apply]
    rw [hrew]
    refine continuous_fst.mul (((hF.continuous.comp ?_).norm).pow 2)
    fun_prop
  have hint_prod : IntegrableOn (fun p : ℝ × ℝ => p.1 * ‖F (ρ + Complex.polarCoord.symm p)‖ ^ 2)
      (Set.Ioo (0 : ℝ) r₀ ×ˢ Set.Ioo (-Real.pi) Real.pi) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    have hK : IsCompact (Set.Icc (0 : ℝ) r₀ ×ˢ Set.Icc (-Real.pi) Real.pi) :=
      isCompact_Icc.prod isCompact_Icc
    exact (hcont_polar.continuousOn.integrableOn_compact hK).mono_set
      (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self)
  have hfubini : ∫ p in Set.Ioo (0 : ℝ) r₀ ×ˢ Set.Ioo (-Real.pi) Real.pi,
      p.1 * ‖F (ρ + Complex.polarCoord.symm p)‖ ^ 2 =
      ∫ s in (0 : ℝ)..r₀,
        s * ∫ θ in (-Real.pi)..Real.pi,
          ‖F (ρ + (s : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2 := by
    rw [Measure.volume_eq_prod, MeasureTheory.setIntegral_prod _ hint_prod]
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr₀.le]
    apply intervalIntegral.integral_congr
    intro s _
    dsimp only
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi),
      intervalIntegral.integral_const_mul]
    congr 1
    apply intervalIntegral.integral_congr
    intro θ _
    dsimp only
    congr 3
    rw [Complex.polarCoord_symm_apply, mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I,
      Complex.ofReal_cos, Complex.ofReal_sin]
  have hlower : ∫ s in (0 : ℝ)..r₀, (2 * Real.pi * ‖F ρ‖ ^ 2) * s ≤
      ∫ s in (0 : ℝ)..r₀,
        s * ∫ θ in (-Real.pi)..Real.pi,
          ‖F (ρ + (s : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2 := by
    refine intervalIntegral.integral_mono_on hr₀.le ?_ ?_ ?_
    · exact (continuous_const.mul continuous_id).intervalIntegrable _ _
    · have hcont2 : Continuous (Function.uncurry fun s θ : ℝ =>
          ‖F (ρ + (s : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2) :=
        ((hF.continuous.comp (by fun_prop)).norm).pow 2
      have hcont_int : Continuous (fun s : ℝ =>
          s * ∫ θ in (-Real.pi)..Real.pi,
            ‖F (ρ + (s : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2) :=
        continuous_id.mul
          (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
            hcont2 (-Real.pi) Real.pi)
      exact hcont_int.intervalIntegrable _ _
    · intro s hs
      rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
      · simp
      · have hc := circle_l2_lower F hF ρ hs_pos
        have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
        have h1 : (2 * Real.pi) * ‖F ρ‖ ^ 2 ≤
            ∫ θ in (-Real.pi)..Real.pi,
              ‖F (ρ + (s : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2 := by
          have := mul_le_mul_of_nonneg_left hc h2pi_pos.le
          rwa [← mul_assoc, mul_inv_cancel₀ h2pi_pos.ne', one_mul] at this
        nlinarith
  have hlhs_eval : ∫ s in (0 : ℝ)..r₀, (2 * Real.pi * ‖F ρ‖ ^ 2) * s =
      Real.pi * r₀ ^ 2 * ‖F ρ‖ ^ 2 := by
    rw [intervalIntegral.integral_const_mul, integral_id]
    ring
  have hpi_r : 0 < Real.pi * r₀ ^ 2 := by positivity
  rw [hball_eq, hpolar, hfubini]
  rw [hlhs_eval] at hlower
  rw [one_div, inv_mul_eq_div, le_div_iff₀ hpi_r]
  linarith

private lemma disjoint_disks_sum_le_rect_integral (F : ℂ → ℂ) (hF : Differentiable ℂ F)
    {a b T r₀ : ℝ} (hab : a ≤ b) (hT : 0 < T) (hr₀ : 0 < r₀)
    (S : Finset ℂ)
    (hS_box : ∀ ρ ∈ S, a ≤ ρ.re ∧ ρ.re ≤ b ∧ |ρ.im| ≤ T)
    (hS_sep : ∀ ρ₁ ∈ S, ∀ ρ₂ ∈ S, ρ₁ ≠ ρ₂ → 2 * r₀ ≤ ‖ρ₁ - ρ₂‖) :
    ∑ ρ ∈ S, ‖F ρ‖ ^ 2 ≤
      (1 / (Real.pi * r₀ ^ 2)) *
        ∫ u in (a - r₀)..(b + r₀),
          ∫ t in (-T - r₀)..(T + r₀),
            ‖F ((u : ℂ) + Complex.I * (t : ℂ))‖ ^ 2 := by
  let R : Set ℂ := Complex.measurableEquivRealProd ⁻¹'
    (Set.Ioc (a - r₀) (b + r₀) ×ˢ Set.Ioc (-T - r₀) (T + r₀))
  have hR_meas : MeasurableSet R :=
    (measurableSet_Ioc.prod measurableSet_Ioc).preimage Complex.measurableEquivRealProd.measurable
  have hR_int : IntegrableOn (fun z : ℂ => ‖F z‖ ^ 2) R := by
    have hK : IsCompact (Complex.equivRealProdCLM.symm ''
        (Set.Icc (a - r₀) (b + r₀) ×ˢ Set.Icc (-T - r₀) (T + r₀))) :=
      (isCompact_Icc.prod isCompact_Icc).image Complex.equivRealProdCLM.symm.continuous
    refine ((hF.continuous.norm.pow 2).continuousOn.integrableOn_compact hK).mono_set ?_
    intro z hz
    refine ⟨(z.re, z.im), ⟨⟨(hz.1).1.le, (hz.1).2⟩, ⟨(hz.2).1.le, (hz.2).2⟩⟩, ?_⟩
    exact Complex.equivRealProdCLM.symm_apply_apply z
  have hsub : ∀ ρ ∈ S, Metric.ball ρ r₀ ⊆ R := by
    intro ρ hρ z hz
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have hre_dist : |z.re - ρ.re| < r₀ := by
      calc |z.re - ρ.re| = |(z - ρ).re| := by simp
        _ ≤ ‖z - ρ‖ := Complex.abs_re_le_norm _
        _ < r₀ := hz
    have him_dist : |z.im - ρ.im| < r₀ := by
      calc |z.im - ρ.im| = |(z - ρ).im| := by simp
        _ ≤ ‖z - ρ‖ := Complex.abs_im_le_norm _
        _ < r₀ := hz
    obtain ⟨hρ1, hρ2, hρ3⟩ := hS_box ρ hρ
    rw [abs_lt] at hre_dist him_dist
    rw [abs_le] at hρ3
    change (z.re ∈ Set.Ioc (a - r₀) (b + r₀)) ∧ (z.im ∈ Set.Ioc (-T - r₀) (T + r₀))
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hdisj : Set.PairwiseDisjoint (S : Set ℂ) (fun ρ => Metric.ball ρ r₀) := by
    intro ρ₁ h1 ρ₂ h2 hne
    rw [Function.onFun, Set.disjoint_left]
    intro z hz1 hz2
    rw [Metric.mem_ball, dist_eq_norm] at hz1 hz2
    have hsep := hS_sep ρ₁ h1 ρ₂ h2 hne
    have htri : ‖ρ₁ - ρ₂‖ ≤ ‖z - ρ₁‖ + ‖z - ρ₂‖ := by
      calc ‖ρ₁ - ρ₂‖ = ‖(z - ρ₂) - (z - ρ₁)‖ := by ring_nf
        _ ≤ ‖z - ρ₂‖ + ‖z - ρ₁‖ := norm_sub_le _ _
        _ = ‖z - ρ₁‖ + ‖z - ρ₂‖ := add_comm _ _
    linarith
  have hsum_balls : ∑ ρ ∈ S, ∫ z in Metric.ball ρ r₀, ‖F z‖ ^ 2 ≤ ∫ z in R, ‖F z‖ ^ 2 := by
    rw [← MeasureTheory.integral_biUnion_finset S (fun _ _ => measurableSet_ball) hdisj
      (fun ρ hρ => hR_int.mono_set (hsub ρ hρ))]
    refine MeasureTheory.setIntegral_mono_set hR_int
      (Filter.Eventually.of_forall fun _ => sq_nonneg _) ?_
    exact Filter.Eventually.of_forall (Set.iUnion₂_subset hsub)
  have hR_eq : ∫ z in R, ‖F z‖ ^ 2 =
      ∫ u in (a - r₀)..(b + r₀),
        ∫ t in (-T - r₀)..(T + r₀),
          ‖F ((u : ℂ) + Complex.I * (t : ℂ))‖ ^ 2 := by
    have hmp := Complex.volume_preserving_equiv_real_prod.symm
    have hemb := Complex.measurableEquivRealProd.symm.measurableEmbedding
    have h1 := hmp.setIntegral_preimage_emb hemb (fun z : ℂ => ‖F z‖ ^ 2) R
    have hpre : Complex.measurableEquivRealProd.symm ⁻¹' R =
        Set.Ioc (a - r₀) (b + r₀) ×ˢ Set.Ioc (-T - r₀) (T + r₀) := by
      ext p; simp [R]
    rw [hpre] at h1
    rw [← h1]
    have hint2 : IntegrableOn (fun p : ℝ × ℝ => ‖F (Complex.measurableEquivRealProd.symm p)‖ ^ 2)
        (Set.Ioc (a - r₀) (b + r₀) ×ˢ Set.Ioc (-T - r₀) (T + r₀)) (volume.prod volume) := by
      rw [← Measure.volume_eq_prod, ← hpre]
      exact (hmp.integrableOn_comp_preimage hemb).mpr hR_int
    rw [Measure.volume_eq_prod, MeasureTheory.setIntegral_prod _ hint2,
      ← intervalIntegral.integral_of_le (by linarith : a - r₀ ≤ b + r₀)]
    apply intervalIntegral.integral_congr
    intro u _
    dsimp only
    rw [← intervalIntegral.integral_of_le (by linarith : -T - r₀ ≤ T + r₀)]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only
    congr 3
    change Complex.equivRealProdCLM.symm (u, t) = (u : ℂ) + Complex.I * (t : ℂ)
    rw [Complex.equivRealProdCLM_symm_apply]
    ring
  calc ∑ ρ ∈ S, ‖F ρ‖ ^ 2
      ≤ ∑ ρ ∈ S, (1 / (Real.pi * r₀ ^ 2)) * ∫ z in Metric.ball ρ r₀, ‖F z‖ ^ 2 :=
        Finset.sum_le_sum (fun ρ _ => disk_mean_value_sq F hF ρ hr₀)
    _ = (1 / (Real.pi * r₀ ^ 2)) * ∑ ρ ∈ S, ∫ z in Metric.ball ρ r₀, ‖F z‖ ^ 2 := by
        rw [Finset.mul_sum]
    _ ≤ (1 / (Real.pi * r₀ ^ 2)) * ∫ z in R, ‖F z‖ ^ 2 := by
        gcongr
    _ = (1 / (Real.pi * r₀ ^ 2)) *
          ∫ u in (a - r₀)..(b + r₀),
            ∫ t in (-T - r₀)..(T + r₀),
              ‖F ((u : ℂ) + Complex.I * (t : ℂ))‖ ^ 2 := by
        rw [hR_eq]

/- ### Part 3: Discrete Abel summation and elementary sum/integral bounds -/

private lemma discrete_abel_sum_le {M₀ : ℕ} {K : ℝ} (hK : 0 ≤ K)
    (a g : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n)
    (hB : ∀ k : ℕ, ∑ n ∈ Finset.Ioc M₀ k, a n ≤ K * (k : ℝ))
    (hg_nn : ∀ n, 0 ≤ g n) (hg_anti : ∀ n, g (n + 1) ≤ g n) (N : ℕ) :
    ∑ n ∈ Finset.Ioc M₀ N, a n * g n ≤
      K * ((M₀ : ℝ) * g (M₀ + 1) + ∑ n ∈ Finset.Ioc M₀ N, g n) := by
  let B : ℕ → ℝ := fun k => ∑ n ∈ Finset.Ioc M₀ k, a n
  have hrec : ∀ N : ℕ, M₀ ≤ N →
      (∑ n ∈ Finset.Ioc M₀ N, a n * g n) + K * (N : ℝ) * g (N + 1) - B N * g (N + 1) ≤
        K * ((M₀ : ℝ) * g (M₀ + 1) + ∑ n ∈ Finset.Ioc M₀ N, g n) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      simp only [B, Finset.Ioc_eq_empty (lt_irrefl M₀), Finset.sum_empty, zero_mul, sub_zero,
        zero_add, add_zero]
      linarith
    | succ k hk ih =>
      have hIoc : Finset.Ioc M₀ (k + 1) = insert (k + 1) (Finset.Ioc M₀ k) := by
        ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      have hnot : k + 1 ∉ Finset.Ioc M₀ k := by simp
      have hB_succ : B (k + 1) = B k + a (k + 1) := by
        dsimp only [B]; rw [hIoc, Finset.sum_insert hnot]; ring
      have hsum_succ : ∑ n ∈ Finset.Ioc M₀ (k + 1), a n * g n =
          (∑ n ∈ Finset.Ioc M₀ k, a n * g n) + a (k + 1) * g (k + 1) := by
        rw [hIoc, Finset.sum_insert hnot]; ring
      have hg_succ : ∑ n ∈ Finset.Ioc M₀ (k + 1), g n =
          (∑ n ∈ Finset.Ioc M₀ k, g n) + g (k + 1) := by
        rw [hIoc, Finset.sum_insert hnot]; ring
      rw [hsum_succ, hB_succ, hg_succ]
      have hBk : B k ≤ K * (k : ℝ) := hB k
      have hBk1 : B k + a (k + 1) ≤ K * ((k + 1 : ℕ) : ℝ) := by
        rw [← hB_succ]; exact hB (k + 1)
      have hdiff : 0 ≤ g (k + 1) - g (k + 2) := sub_nonneg.mpr (hg_anti (k + 1))
      have hstep : (B k + a (k + 1)) * (g (k + 1) - g (k + 2)) ≤
          K * ((k + 1 : ℕ) : ℝ) * (g (k + 1) - g (k + 2)) :=
        mul_le_mul_of_nonneg_right hBk1 hdiff
      push_cast at hstep ⊢
      linarith
  by_cases hMN : M₀ ≤ N
  · have h1 := hrec N hMN
    have hBN : B N ≤ K * (N : ℝ) := hB N
    have h2 : 0 ≤ (K * (N : ℝ) - B N) * g (N + 1) :=
      mul_nonneg (sub_nonneg.mpr hBN) (hg_nn (N + 1))
    linarith
  · have hemp : Finset.Ioc M₀ N = ∅ := Finset.Ioc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty, Finset.sum_empty, add_zero]
    exact mul_nonneg hK (mul_nonneg (Nat.cast_nonneg M₀) (hg_nn (M₀ + 1)))

private lemma sum_rpow_le_integral {p : ℝ} (hp : p ≤ 0) {M₀ N : ℕ} (hM : 1 ≤ M₀) (hMN : M₀ ≤ N) :
    ∑ n ∈ Finset.Ioc M₀ N, (n : ℝ) ^ p ≤ ∫ x in (M₀ : ℝ)..(N : ℝ), x ^ p := by
  induction N, hMN using Nat.le_induction with
  | base =>
    simp
  | succ k hk ih =>
    have hIoc : Finset.Ioc M₀ (k + 1) = insert (k + 1) (Finset.Ioc M₀ k) := by
      ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    have hnot : k + 1 ∉ Finset.Ioc M₀ k := by simp
    rw [hIoc, Finset.sum_insert hnot]
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hstep : ((k + 1 : ℕ) : ℝ) ^ p ≤ ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), x ^ p := by
      have hconst : ((k + 1 : ℕ) : ℝ) ^ p =
          ∫ _x in (k : ℝ)..((k + 1 : ℕ) : ℝ), ((k + 1 : ℕ) : ℝ) ^ p := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        push_cast; ring
      rw [hconst]
      refine intervalIntegral.integral_mono_on (by push_cast; linarith) intervalIntegrable_const ?_ ?_
      · exact intervalIntegral.intervalIntegrable_rpow (Or.inr fun h0 => by
          rw [Set.mem_uIcc] at h0
          rcases h0 with ⟨h1, _⟩ | ⟨_, h2⟩ <;> push_cast at * <;> linarith)
      · intro x hx
        exact Real.rpow_le_rpow_of_nonpos (by linarith [hx.1]) hx.2 hp
    have hint1 : IntervalIntegrable (fun x : ℝ => x ^ p) volume (M₀ : ℝ) (k : ℝ) :=
      intervalIntegral.intervalIntegrable_rpow (Or.inr fun h0 => by
        rw [Set.mem_uIcc] at h0
        have hM_pos : (0 : ℝ) < (M₀ : ℝ) := by exact_mod_cast (by omega : 0 < M₀)
        rcases h0 with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith)
    have hint2 : IntervalIntegrable (fun x : ℝ => x ^ p) volume (k : ℝ) ((k + 1 : ℕ) : ℝ) :=
      intervalIntegral.intervalIntegrable_rpow (Or.inr fun h0 => by
        rw [Set.mem_uIcc] at h0
        rcases h0 with ⟨h1, _⟩ | ⟨_, h2⟩ <;> push_cast at * <;> linarith)
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
    linarith

private lemma sum_rpow_neg_le {p : ℝ} (hp : p < -1) {M₀ N : ℕ} (hM : 1 ≤ M₀) :
    ∑ n ∈ Finset.Ioc M₀ N, (n : ℝ) ^ p ≤ (M₀ : ℝ) ^ (p + 1) / (-(p + 1)) := by
  by_cases hMN : M₀ ≤ N
  · have h1 := sum_rpow_le_integral (by linarith) hM hMN
    have hM_pos : (0 : ℝ) < (M₀ : ℝ) := by exact_mod_cast (by omega : 0 < M₀)
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hint : ∫ x in (M₀ : ℝ)..(N : ℝ), x ^ p =
        ((N : ℝ) ^ (p + 1) - (M₀ : ℝ) ^ (p + 1)) / (p + 1) := by
      exact integral_rpow (Or.inr ⟨by linarith, fun h0 => by
        rw [Set.mem_uIcc] at h0
        rcases h0 with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith⟩)
    rw [hint] at h1
    have hden_neg : p + 1 < 0 := by linarith
    have hN_nn : 0 ≤ (N : ℝ) ^ (p + 1) := Real.rpow_nonneg hN_pos.le _
    calc ∑ n ∈ Finset.Ioc M₀ N, (n : ℝ) ^ p
        ≤ ((N : ℝ) ^ (p + 1) - (M₀ : ℝ) ^ (p + 1)) / (p + 1) := h1
      _ = ((M₀ : ℝ) ^ (p + 1) - (N : ℝ) ^ (p + 1)) / (-(p + 1)) := by
          rw [← neg_div_neg_eq]; ring_nf
      _ ≤ (M₀ : ℝ) ^ (p + 1) / (-(p + 1)) :=
          div_le_div_of_nonneg_right (by linarith) (by linarith)
  · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty]
    have hM_pos : (0 : ℝ) < (M₀ : ℝ) := by exact_mod_cast (by omega : 0 < M₀)
    have hden : 0 < -(p + 1) := by linarith
    positivity

private lemma sum_rpow_pos_le {p : ℝ} (hp1 : -1 < p) (hp2 : p ≤ 0) {M₀ N : ℕ} (hM : 1 ≤ M₀) :
    ∑ n ∈ Finset.Ioc M₀ N, (n : ℝ) ^ p ≤ (N : ℝ) ^ (p + 1) / (p + 1) := by
  by_cases hMN : M₀ ≤ N
  · have h1 := sum_rpow_le_integral hp2 hM hMN
    have hM_pos : (0 : ℝ) < (M₀ : ℝ) := by exact_mod_cast (by omega : 0 < M₀)
    have hint : ∫ x in (M₀ : ℝ)..(N : ℝ), x ^ p =
        ((N : ℝ) ^ (p + 1) - (M₀ : ℝ) ^ (p + 1)) / (p + 1) :=
      integral_rpow (Or.inl hp1)
    rw [hint] at h1
    have hM_nn : 0 ≤ (M₀ : ℝ) ^ (p + 1) := Real.rpow_nonneg hM_pos.le _
    have hden : 0 < p + 1 := by linarith
    calc ∑ n ∈ Finset.Ioc M₀ N, (n : ℝ) ^ p
        ≤ ((N : ℝ) ^ (p + 1) - (M₀ : ℝ) ^ (p + 1)) / (p + 1) := h1
      _ ≤ (N : ℝ) ^ (p + 1) / (p + 1) := by gcongr; linarith
  · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty]
    have hden : 0 < p + 1 := by linarith
    exact div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _) hden.le

private lemma integral_rpow_neg_two_mul_le {z₁ σ δ : ℝ} (hz₁ : 2 ≤ z₁) (hδ : 0 < δ)
    (hσ : σ = 1 - δ) {n : ℕ} (hn : z₁ < (n : ℝ)) :
    ∫ u in (σ - δ / 2)..(1 + δ / 2), (n : ℝ) ^ (-2 * u) ≤
      (n : ℝ) ^ (-2 + 3 * δ) / (2 * Real.log z₁) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hlogz₁_pos : 0 < Real.log z₁ := Real.log_pos (by linarith)
  have hlog_le : Real.log z₁ ≤ Real.log (n : ℝ) := Real.log_le_log (by linarith) hn.le
  have hrew : ∀ u : ℝ, (n : ℝ) ^ (-2 * u) = Real.exp ((-2 * Real.log (n : ℝ)) * u) := by
    intro u
    rw [Real.rpow_def_of_pos hn_pos]
    congr 1; ring
  simp_rw [hrew]
  set c : ℝ := -2 * Real.log (n : ℝ)
  have hc_ne : c ≠ 0 := by dsimp only [c]; linarith
  have hftc : ∫ u in (σ - δ / 2)..(1 + δ / 2), Real.exp (c * u) =
      (Real.exp (c * (1 + δ / 2)) - Real.exp (c * (σ - δ / 2))) / c := by
    have hderiv : ∀ u ∈ Set.uIcc (σ - δ / 2) (1 + δ / 2),
        HasDerivAt (fun x => Real.exp (c * x) / c) (Real.exp (c * u)) u := by
      intro u _
      have h1 : HasDerivAt (fun x => Real.exp (c * x)) (Real.exp (c * u) * c) u := by
        simpa [mul_comm] using ((hasDerivAt_id u).const_mul c).exp
      simpa [mul_div_cancel_right₀ _ hc_ne] using h1.div_const c
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
    ring
  rw [hftc]
  have he1 : Real.exp (c * (σ - δ / 2)) = (n : ℝ) ^ (-2 + 3 * δ) := by
    rw [Real.rpow_def_of_pos hn_pos]
    congr 1; dsimp only [c]; rw [hσ]; ring
  have he2 : 0 ≤ Real.exp (c * (1 + δ / 2)) := (Real.exp_pos _).le
  have hneg : -c = 2 * Real.log (n : ℝ) := by dsimp only [c]; ring
  calc (Real.exp (c * (1 + δ / 2)) - Real.exp (c * (σ - δ / 2))) / c
      = (Real.exp (c * (σ - δ / 2)) - Real.exp (c * (1 + δ / 2))) / (-c) := by
        rw [← neg_div_neg_eq]; ring_nf
    _ ≤ Real.exp (c * (σ - δ / 2)) / (-c) := by
        rw [hneg]; gcongr; linarith
    _ = (n : ℝ) ^ (-2 + 3 * δ) / (2 * Real.log (n : ℝ)) := by rw [he1, hneg]
    _ ≤ (n : ℝ) ^ (-2 + 3 * δ) / (2 * Real.log z₁) := by
        gcongr

private lemma sum_bv_term1_le {C₂ z₁ z δ Y : ℝ} (hC₂ : 0 < C₂) (hz₁ : 2 ≤ z₁) (hz : 2 * z₁ ≤ z)
    (hδ1 : 0 < δ) (hδ2 : δ ≤ 1 / 10) (hY : 1 ≤ Y)
    (hBV : ∀ k : ℕ, ∑ n ∈ Finset.Ioc ⌊z₁⌋₊ k, (bvCoeff z₁ z n) ^ 2 ≤
      C₂ * (k : ℝ) / Real.log (z / z₁))
    (N : ℕ) :
    ∑ n ∈ Finset.Ioc ⌊z₁⌋₊ N,
      (bvCoeff z₁ z n) ^ 2 * (n : ℝ) ^ (-2 + 3 * δ) * Real.exp (-2 * (n : ℝ) / Y) ≤
      (C₂ / Real.log (z / z₁)) * 5 * z₁ ^ (-1 + 3 * δ) := by
  set M₀ : ℕ := ⌊z₁⌋₊
  have hM₀_ge2 : 2 ≤ M₀ := Nat.le_floor hz₁
  have hM₀_ge_half : z₁ / 2 ≤ (M₀ : ℝ) := by
    have hlt : z₁ - 1 < (M₀ : ℝ) := by
      have := Nat.lt_floor_add_one z₁; linarith
    linarith
  have hlog_pos : 0 < Real.log (z / z₁) :=
    Real.log_pos (by rw [lt_div_iff₀ (by linarith)]; linarith)
  set K : ℝ := C₂ / Real.log (z / z₁)
  have hK_nn : 0 ≤ K := by positivity
  have hB : ∀ k : ℕ, ∑ n ∈ Finset.Ioc M₀ k, (bvCoeff z₁ z n) ^ 2 ≤ K * (k : ℝ) := by
    intro k
    have h := hBV k
    dsimp only [K]; linarith [mul_div_right_comm C₂ (k : ℝ) (Real.log (z / z₁))]
  have hdrop : ∑ n ∈ Finset.Ioc M₀ N,
      (bvCoeff z₁ z n) ^ 2 * (n : ℝ) ^ (-2 + 3 * δ) * Real.exp (-2 * (n : ℝ) / Y) ≤
      ∑ n ∈ Finset.Ioc M₀ N, (bvCoeff z₁ z n) ^ 2 * (n : ℝ) ^ (-2 + 3 * δ) := by
    apply Finset.sum_le_sum; intro n _
    have hexp_le : Real.exp (-2 * (n : ℝ) / Y) ≤ 1 := by
      rw [Real.exp_le_one_iff]; exact div_nonpos_of_nonpos_of_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by linarith)
    have hnn : 0 ≤ (bvCoeff z₁ z n) ^ 2 * (n : ℝ) ^ (-2 + 3 * δ) :=
      mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    nlinarith
  set g : ℕ → ℝ := fun n => if n = 0 then 1 else (n : ℝ) ^ (-2 + 3 * δ)
  have hg_nn : ∀ n, 0 ≤ g n := by
    intro n; dsimp only [g]; split_ifs
    · linarith
    · exact Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hg_anti : ∀ n, g (n + 1) ≤ g n := by
    intro n; dsimp only [g]
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp only [Nat.succ_ne_zero, ↓reduceIte, hn]
      exact Real.rpow_le_rpow_of_nonpos (by exact_mod_cast Nat.pos_of_ne_zero hn)
        (by exact_mod_cast Nat.le_succ n) (by linarith)
  have habel := discrete_abel_sum_le hK_nn (fun n => (bvCoeff z₁ z n) ^ 2) g
    (fun _ => sq_nonneg _) hB hg_nn hg_anti N
  have hcongr1 : ∑ n ∈ Finset.Ioc M₀ N, (bvCoeff z₁ z n) ^ 2 * (n : ℝ) ^ (-2 + 3 * δ) =
      ∑ n ∈ Finset.Ioc M₀ N, (bvCoeff z₁ z n) ^ 2 * g n := by
    apply Finset.sum_congr rfl; intro n hn
    have hn0 : n ≠ 0 := by rw [Finset.mem_Ioc] at hn; omega
    simp [g, hn0]
  have hcongr2 : ∑ n ∈ Finset.Ioc M₀ N, g n = ∑ n ∈ Finset.Ioc M₀ N, (n : ℝ) ^ (-2 + 3 * δ) := by
    apply Finset.sum_congr rfl; intro n hn
    have hn0 : n ≠ 0 := by rw [Finset.mem_Ioc] at hn; omega
    simp [g, hn0]
  have hM₀1 : (M₀ : ℝ) * g (M₀ + 1) ≤ z₁ ^ (-1 + 3 * δ) := by
    simp only [g, Nat.succ_ne_zero, ↓reduceIte]
    have hM1_gt : z₁ < ((M₀ + 1 : ℕ) : ℝ) := by
      have := Nat.lt_floor_add_one z₁; push_cast; linarith
    have hM1_pos : (0 : ℝ) < ((M₀ + 1 : ℕ) : ℝ) := by positivity
    calc (M₀ : ℝ) * ((M₀ + 1 : ℕ) : ℝ) ^ (-2 + 3 * δ)
        ≤ ((M₀ + 1 : ℕ) : ℝ) * ((M₀ + 1 : ℕ) : ℝ) ^ (-2 + 3 * δ) := by
          gcongr; exact_mod_cast Nat.le_succ M₀
      _ = ((M₀ + 1 : ℕ) : ℝ) ^ (1 : ℝ) * ((M₀ + 1 : ℕ) : ℝ) ^ (-2 + 3 * δ) := by
          rw [Real.rpow_one]
      _ = ((M₀ + 1 : ℕ) : ℝ) ^ (-1 + 3 * δ) := by
          rw [← Real.rpow_add hM1_pos]; ring_nf
      _ ≤ z₁ ^ (-1 + 3 * δ) :=
          Real.rpow_le_rpow_of_nonpos (by linarith) hM1_gt.le (by linarith)
  have hsum_bd : ∑ n ∈ Finset.Ioc M₀ N, (n : ℝ) ^ (-2 + 3 * δ) ≤ 4 * z₁ ^ (-1 + 3 * δ) := by
    have h1 := sum_rpow_neg_le (p := -2 + 3 * δ) (by linarith) (by omega : 1 ≤ M₀) (N := N)
    have hden : (1 / 2 : ℝ) ≤ -(-2 + 3 * δ + 1) := by linarith
    have h2 : (M₀ : ℝ) ^ (-2 + 3 * δ + 1) ≤ (z₁ / 2) ^ (-1 + 3 * δ) := by
      rw [show -2 + 3 * δ + 1 = -1 + 3 * δ by ring]
      exact Real.rpow_le_rpow_of_nonpos (by linarith) hM₀_ge_half (by linarith)
    have h3 : (z₁ / 2) ^ (-1 + 3 * δ) ≤ 2 * z₁ ^ (-1 + 3 * δ) := by
      rw [Real.div_rpow (by linarith) (by norm_num)]
      have hpow : (2 : ℝ) ^ (-1 + 3 * δ) ≥ (2 : ℝ) ^ (-1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      rw [show (2 : ℝ) ^ (-1 : ℝ) = (1 / 2 : ℝ) by norm_num] at hpow
      rw [div_le_iff₀ (by positivity)]
      nlinarith [Real.rpow_nonneg (by linarith : 0 ≤ z₁) (-1 + 3 * δ)]
    calc ∑ n ∈ Finset.Ioc M₀ N, (n : ℝ) ^ (-2 + 3 * δ)
        ≤ (M₀ : ℝ) ^ (-2 + 3 * δ + 1) / (-(-2 + 3 * δ + 1)) := h1
      _ ≤ (z₁ / 2) ^ (-1 + 3 * δ) / (1 / 2) := by
          gcongr
      _ = 2 * (z₁ / 2) ^ (-1 + 3 * δ) := by ring
      _ ≤ 2 * (2 * z₁ ^ (-1 + 3 * δ)) := by gcongr
      _ = 4 * z₁ ^ (-1 + 3 * δ) := by ring
  calc ∑ n ∈ Finset.Ioc M₀ N,
          (bvCoeff z₁ z n) ^ 2 * (n : ℝ) ^ (-2 + 3 * δ) * Real.exp (-2 * (n : ℝ) / Y)
      ≤ ∑ n ∈ Finset.Ioc M₀ N, (bvCoeff z₁ z n) ^ 2 * g n := hdrop.trans_eq hcongr1
    _ ≤ K * ((M₀ : ℝ) * g (M₀ + 1) + ∑ n ∈ Finset.Ioc M₀ N, g n) := habel
    _ ≤ K * (z₁ ^ (-1 + 3 * δ) + 4 * z₁ ^ (-1 + 3 * δ)) := by
        rw [hcongr2]; gcongr
    _ = K * 5 * z₁ ^ (-1 + 3 * δ) := by ring

private lemma sum_bv_term2_le {C₂ z₁ z δ Y : ℝ} (hC₂ : 0 < C₂) (hz₁ : 2 ≤ z₁) (hz : 2 * z₁ ≤ z)
    (hδ1 : 0 < δ) (hδ2 : δ ≤ 1 / 10) (hY : 2 * z₁ ≤ Y)
    (hBV : ∀ k : ℕ, ∑ n ∈ Finset.Ioc ⌊z₁⌋₊ k, (bvCoeff z₁ z n) ^ 2 ≤
      C₂ * (k : ℝ) / Real.log (z / z₁))
    (N : ℕ) :
    ∑ n ∈ Finset.Ioc ⌊z₁⌋₊ N,
      (bvCoeff z₁ z n) ^ 2 * (n : ℝ) ^ (-1 + 3 * δ) * Real.exp (-2 * (n : ℝ) / Y) ≤
      (C₂ / Real.log (z / z₁)) * (4 / δ) * Y ^ (3 * δ) := by
  set M₀ : ℕ := ⌊z₁⌋₊
  have hM₀_ge2 : 2 ≤ M₀ := Nat.le_floor hz₁
  have hY_ge4 : 4 ≤ Y := by linarith
  have hlog_pos : 0 < Real.log (z / z₁) :=
    Real.log_pos (by rw [lt_div_iff₀ (by linarith)]; linarith)
  set K : ℝ := C₂ / Real.log (z / z₁)
  have hK_nn : 0 ≤ K := by positivity
  have hB : ∀ k : ℕ, ∑ n ∈ Finset.Ioc M₀ k, (bvCoeff z₁ z n) ^ 2 ≤ K * (k : ℝ) := by
    intro k
    have h := hBV k
    dsimp only [K]; linarith [mul_div_right_comm C₂ (k : ℝ) (Real.log (z / z₁))]
  set g : ℕ → ℝ := fun n =>
    if n = 0 then 1 else (n : ℝ) ^ (-1 + 3 * δ) * Real.exp (-2 * (n : ℝ) / Y)
  have hg_nn : ∀ n, 0 ≤ g n := by
    intro n; dsimp only [g]; split_ifs
    · linarith
    · exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _) (Real.exp_pos _).le
  have hg_anti : ∀ n, g (n + 1) ≤ g n := by
    intro n; dsimp only [g]
    rcases eq_or_ne n 0 with rfl | hn
    · simp only [Nat.succ_ne_zero, ↓reduceIte, zero_add, Nat.cast_one, Real.one_rpow, one_mul]
      rw [Real.exp_le_one_iff]
      exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (by linarith)
    · simp only [Nat.succ_ne_zero, ↓reduceIte, hn]
      refine mul_le_mul
        (Real.rpow_le_rpow_of_nonpos (by exact_mod_cast Nat.pos_of_ne_zero hn)
          (by exact_mod_cast Nat.le_succ n) (by linarith))
        (Real.exp_le_exp.mpr (by
          apply div_le_div_of_nonneg_right _ (by linarith)
          have : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
          linarith))
        (Real.exp_pos _).le (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have habel := discrete_abel_sum_le hK_nn (fun n => (bvCoeff z₁ z n) ^ 2) g
    (fun _ => sq_nonneg _) hB hg_nn hg_anti N
  have hcongr1 : ∑ n ∈ Finset.Ioc M₀ N,
      (bvCoeff z₁ z n) ^ 2 * (n : ℝ) ^ (-1 + 3 * δ) * Real.exp (-2 * (n : ℝ) / Y) =
      ∑ n ∈ Finset.Ioc M₀ N, (bvCoeff z₁ z n) ^ 2 * g n := by
    apply Finset.sum_congr rfl; intro n hn
    have hn0 : n ≠ 0 := by rw [Finset.mem_Ioc] at hn; omega
    simp only [g, hn0, ↓reduceIte]; ring
  have hM₀1 : (M₀ : ℝ) * g (M₀ + 1) ≤ Y ^ (3 * δ) := by
    simp only [g, Nat.succ_ne_zero, ↓reduceIte]
    have hM1_le : ((M₀ + 1 : ℕ) : ℝ) ≤ Y := by
      have h1 : (M₀ : ℝ) ≤ z₁ := Nat.floor_le (by linarith)
      push_cast; linarith
    have hM1_pos : (0 : ℝ) < ((M₀ + 1 : ℕ) : ℝ) := by positivity
    have hexp_le : Real.exp (-2 * ((M₀ + 1 : ℕ) : ℝ) / Y) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    calc (M₀ : ℝ) * (((M₀ + 1 : ℕ) : ℝ) ^ (-1 + 3 * δ) * Real.exp (-2 * ((M₀ + 1 : ℕ) : ℝ) / Y))
        ≤ ((M₀ + 1 : ℕ) : ℝ) * (((M₀ + 1 : ℕ) : ℝ) ^ (-1 + 3 * δ) * 1) := by
          gcongr
          exact_mod_cast Nat.le_succ M₀
      _ = ((M₀ + 1 : ℕ) : ℝ) ^ (1 : ℝ) * ((M₀ + 1 : ℕ) : ℝ) ^ (-1 + 3 * δ) := by
          rw [mul_one, Real.rpow_one]
      _ = ((M₀ + 1 : ℕ) : ℝ) ^ (3 * δ) := by
          rw [← Real.rpow_add hM1_pos]; ring_nf
      _ ≤ Y ^ (3 * δ) := Real.rpow_le_rpow hM1_pos.le hM1_le (by linarith)
  -- Split sum of g n at Y_nat = floor(Y)
  set Yn : ℕ := ⌊Y⌋₊
  have hYn_ge4 : 4 ≤ Yn := Nat.le_floor hY_ge4
  have hYn_ge_half : Y / 2 ≤ (Yn : ℝ) := by
    have := Nat.lt_floor_add_one Y; linarith
  have hYn_le : (Yn : ℝ) ≤ Y := Nat.floor_le (by linarith)
  have hsplit : ∑ n ∈ Finset.Ioc M₀ N, g n ≤
      (∑ n ∈ Finset.Ioc M₀ Yn, (n : ℝ) ^ (-1 + 3 * δ)) +
      (∑ n ∈ Finset.Ioc Yn N, (Y ^ 2 / 2) * (n : ℝ) ^ (-3 + 3 * δ)) := by
    have hsub : Finset.Ioc M₀ N ⊆ Finset.Ioc M₀ Yn ∪ Finset.Ioc Yn N := by
      intro n hn; rw [Finset.mem_Ioc] at hn
      rw [Finset.mem_union, Finset.mem_Ioc, Finset.mem_Ioc]
      omega
    calc ∑ n ∈ Finset.Ioc M₀ N, g n
        ≤ ∑ n ∈ Finset.Ioc M₀ Yn ∪ Finset.Ioc Yn N, g n :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => hg_nn n)
      _ ≤ (∑ n ∈ Finset.Ioc M₀ Yn, g n) + ∑ n ∈ Finset.Ioc Yn N, g n :=
          sum_union_le' (fun n _ => hg_nn n)
      _ ≤ (∑ n ∈ Finset.Ioc M₀ Yn, (n : ℝ) ^ (-1 + 3 * δ)) +
            ∑ n ∈ Finset.Ioc Yn N, (Y ^ 2 / 2) * (n : ℝ) ^ (-3 + 3 * δ) := by
          apply add_le_add
          · apply Finset.sum_le_sum; intro n hn
            have hn0 : n ≠ 0 := by rw [Finset.mem_Ioc] at hn; omega
            simp only [g, hn0, ↓reduceIte]
            have hexp_le : Real.exp (-2 * (n : ℝ) / Y) ≤ 1 := by
              rw [Real.exp_le_one_iff]
              exact div_nonpos_of_nonpos_of_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by linarith)
            nlinarith [Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) n) (-1 + 3 * δ)]
          · apply Finset.sum_le_sum; intro n hn
            have hn0 : n ≠ 0 := by rw [Finset.mem_Ioc] at hn; omega
            have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
            simp only [g, hn0, ↓reduceIte]
            -- Use exp(-2n/Y) <= 1 / (2 * (n/Y)^2) = Y^2 / (2 * n^2)
            set u : ℝ := 2 * (n : ℝ) / Y
            have hu_pos : 0 < u := by positivity
            have hexp_ge : u ^ 2 / 2 ≤ Real.exp u := by
              have h1 := Real.sum_le_exp_of_nonneg hu_pos.le 3
              simp [Finset.sum_range_succ, Nat.factorial] at h1
              linarith
            have hexp_neg : Real.exp (-u) ≤ 2 / u ^ 2 := by
              rw [Real.exp_neg, le_div_iff₀ (by positivity)]
              have := mul_le_mul_of_nonneg_left hexp_ge (inv_pos.mpr (Real.exp_pos u)).le
              rw [inv_mul_cancel₀ (Real.exp_pos u).ne'] at this
              linarith
            have hbound : Real.exp (-2 * (n : ℝ) / Y) ≤ (Y ^ 2 / 2) * (n : ℝ) ^ (-2 : ℝ) := by
              have hrew : -2 * (n : ℝ) / Y = -u := by dsimp only [u]; ring
              rw [hrew]
              calc Real.exp (-u) ≤ 2 / u ^ 2 := hexp_neg
                _ = (Y ^ 2 / 2) * (n : ℝ) ^ (-2 : ℝ) := by
                    rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg hn_pos.le,
                      Real.rpow_natCast]
                    dsimp only [u]; field_simp [hn_pos.ne', (by linarith : Y ≠ 0)]
            calc (n : ℝ) ^ (-1 + 3 * δ) * Real.exp (-2 * (n : ℝ) / Y)
                ≤ (n : ℝ) ^ (-1 + 3 * δ) * ((Y ^ 2 / 2) * (n : ℝ) ^ (-2 : ℝ)) := by gcongr
              _ = (Y ^ 2 / 2) * ((n : ℝ) ^ (-1 + 3 * δ) * (n : ℝ) ^ (-2 : ℝ)) := by ring
              _ = (Y ^ 2 / 2) * (n : ℝ) ^ (-3 + 3 * δ) := by
                  rw [← Real.rpow_add hn_pos]; ring_nf
  have hpart1 : ∑ n ∈ Finset.Ioc M₀ Yn, (n : ℝ) ^ (-1 + 3 * δ) ≤ Y ^ (3 * δ) / (3 * δ) := by
    have h1 := sum_rpow_pos_le (p := -1 + 3 * δ) (by linarith) (by linarith) (by omega : 1 ≤ M₀) (N := Yn)
    rw [show -1 + 3 * δ + 1 = 3 * δ by ring] at h1
    calc ∑ n ∈ Finset.Ioc M₀ Yn, (n : ℝ) ^ (-1 + 3 * δ)
        ≤ (Yn : ℝ) ^ (3 * δ) / (3 * δ) := h1
      _ ≤ Y ^ (3 * δ) / (3 * δ) := by
          gcongr
  have hpart2 : ∑ n ∈ Finset.Ioc Yn N, (Y ^ 2 / 2) * (n : ℝ) ^ (-3 + 3 * δ) ≤ 2 * Y ^ (3 * δ) := by
    rw [← Finset.mul_sum]
    have h1 := sum_rpow_neg_le (p := -3 + 3 * δ) (by linarith) (by omega : 1 ≤ Yn) (N := N)
    rw [show -3 + 3 * δ + 1 = -2 + 3 * δ by ring] at h1
    have hden : (1 : ℝ) ≤ -(-2 + 3 * δ) := by linarith
    have hYn_pow : (Yn : ℝ) ^ (-2 + 3 * δ) ≤ (Y / 2) ^ (-2 + 3 * δ) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) hYn_ge_half (by linarith)
    have hdiv_pow : (Y / 2) ^ (-2 + 3 * δ) ≤ 4 * Y ^ (-2 + 3 * δ) := by
      rw [Real.div_rpow (by linarith) (by norm_num)]
      have h2p : (1 / 4 : ℝ) ≤ (2 : ℝ) ^ (-2 + 3 * δ) := by
        calc (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℝ) := by norm_num
          _ ≤ (2 : ℝ) ^ (-2 + 3 * δ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      rw [div_le_iff₀ (by positivity)]
      nlinarith [Real.rpow_nonneg (by linarith : 0 ≤ Y) (-2 + 3 * δ)]
    have hY_pos : (0 : ℝ) < Y := by linarith
    calc (Y ^ 2 / 2) * ∑ n ∈ Finset.Ioc Yn N, (n : ℝ) ^ (-3 + 3 * δ)
        ≤ (Y ^ 2 / 2) * ((Yn : ℝ) ^ (-2 + 3 * δ) / (-(-2 + 3 * δ))) := by gcongr
      _ ≤ (Y ^ 2 / 2) * ((Y / 2) ^ (-2 + 3 * δ) / 1) := by gcongr
      _ ≤ (Y ^ 2 / 2) * (4 * Y ^ (-2 + 3 * δ)) := by
          rw [div_one]; gcongr
      _ = 2 * (Y ^ (2 : ℝ) * Y ^ (-2 + 3 * δ)) := by
          rw [show Y ^ (2 : ℝ) = Y ^ (2 : ℕ) by norm_cast]; ring
      _ = 2 * Y ^ (3 * δ) := by
          rw [← Real.rpow_add hY_pos]; ring_nf
  have hY3_nn : 0 ≤ Y ^ (3 * δ) := Real.rpow_nonneg (by linarith) _
  have htotal : Y ^ (3 * δ) + (Y ^ (3 * δ) / (3 * δ) + 2 * Y ^ (3 * δ)) ≤
      (4 / δ) * Y ^ (3 * δ) := by
    have h3 : (3 : ℝ) ≤ 1 / δ := by rw [le_div_iff₀ hδ1]; linarith
    have h4 : (1 / (3 * δ) : ℝ) + 3 ≤ 4 / δ := by
      have h13 : (1 / (3 * δ) : ℝ) ≤ 1 / δ := by gcongr; linarith
      have h1δ_pos : (0 : ℝ) < 1 / δ := by positivity
      have h4eq : (4 / δ : ℝ) = 4 * (1 / δ) := by ring
      linarith
    calc Y ^ (3 * δ) + (Y ^ (3 * δ) / (3 * δ) + 2 * Y ^ (3 * δ))
        = (1 / (3 * δ) + 3) * Y ^ (3 * δ) := by ring
      _ ≤ (4 / δ) * Y ^ (3 * δ) := mul_le_mul_of_nonneg_right h4 hY3_nn
  calc ∑ n ∈ Finset.Ioc M₀ N,
          (bvCoeff z₁ z n) ^ 2 * (n : ℝ) ^ (-1 + 3 * δ) * Real.exp (-2 * (n : ℝ) / Y)
      = ∑ n ∈ Finset.Ioc M₀ N, (bvCoeff z₁ z n) ^ 2 * g n := hcongr1
    _ ≤ K * ((M₀ : ℝ) * g (M₀ + 1) + ∑ n ∈ Finset.Ioc M₀ N, g n) := habel
    _ ≤ K * (Y ^ (3 * δ) + (Y ^ (3 * δ) / (3 * δ) + 2 * Y ^ (3 * δ))) := by
        gcongr; exact hsplit.trans (add_le_add hpart1 hpart2)
    _ ≤ K * ((4 / δ) * Y ^ (3 * δ)) := by gcongr
    _ = K * (4 / δ) * Y ^ (3 * δ) := by ring

/- ### Part 4: Global zero count from `H1` and `delta`-well-spaced partition -/

private lemma global_zero_count_of_H1 {C₁ : ℝ} (hC₁ : 0 < C₁)
    (h1 : ∀ (q : ℕ) [NeZero q], 2 ≤ q →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → χ ≠ 1 →
        ∀ (t₀ δ : ℝ), 0 < δ → δ ≤ (1 / 2 : ℝ) →
          ∀ Z : Finset ℂ,
            (∀ ρ ∈ Z, DirichletCharacter.LFunction χ ρ = 0 ∧
              1 - δ ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im - t₀| ≤ δ) →
            ∑ ρ ∈ Z, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) ≤
              C₁ * (1 + δ * Real.log ((q : ℝ) * (|t₀| + 2))))
    {q : ℕ} [NeZero q] (hq : 2 ≤ q) {T : ℝ} (hT : 1 ≤ T)
    (χ : DirichletCharacter ℂ q) (hprim : χ.IsPrimitive) (hne : χ ≠ 1)
    (Z : Finset ℂ)
    (hZ : ∀ ρ ∈ Z, DirichletCharacter.LFunction χ ρ = 0 ∧
      (1 / 2 : ℝ) ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| ≤ T) :
    ∑ ρ ∈ Z, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) ≤
      6 * C₁ * T * Real.log (4 * (q : ℝ) * T) := by
  set K : ℕ := ⌊2 * T⌋₊ + 1
  let t : ℕ → ℝ := fun k => -T + (k : ℝ) + 1 / 2
  let bk : ℕ → Finset ℂ := fun k => Z.filter (fun ρ => |ρ.im - t k| ≤ 1 / 2)
  have hcover : Z ⊆ (Finset.range K).biUnion bk := by
    intro ρ hρ
    rw [Finset.mem_biUnion]
    have him := (hZ ρ hρ).2.2.2
    rw [abs_le] at him
    set k : ℕ := ⌊ρ.im + T⌋₊
    have hk_lt : k < K := by
      have h1 : k ≤ ⌊2 * T⌋₊ := Nat.floor_mono (by linarith)
      omega
    refine ⟨k, Finset.mem_range.mpr hk_lt, Finset.mem_filter.mpr ⟨hρ, ?_⟩⟩
    have hlo : (k : ℝ) ≤ ρ.im + T := Nat.floor_le (by linarith)
    have hhi : ρ.im + T < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [abs_le]
    dsimp only [t]
    constructor <;> linarith
  have hlog_ge1 : 1 ≤ Real.log (4 * (q : ℝ) * T) := by
    have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have h8 : Real.exp 1 ≤ 4 * (q : ℝ) * T := by
      have he : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
      nlinarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (4 * (q : ℝ) * T) := Real.log_le_log (Real.exp_pos 1) h8
  have hbk_bd : ∀ k ∈ Finset.range K,
      ∑ ρ ∈ bk k, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) ≤
        2 * C₁ * Real.log (4 * (q : ℝ) * T) := by
    intro k hk
    have hk_le : (k : ℝ) ≤ 2 * T := by
      have h1 : k ≤ ⌊2 * T⌋₊ := by
        have := Finset.mem_range.mp hk; omega
      exact le_trans (by exact_mod_cast h1) (Nat.floor_le (by linarith))
    have ht_abs : |t k| ≤ T + 1 / 2 := by
      rw [abs_le]; dsimp only [t]; constructor <;> linarith
    have hqt : (q : ℝ) * (|t k| + 2) ≤ 4 * (q : ℝ) * T := by
      have hq_nn : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
      nlinarith
    have hlocal := h1 q hq χ hprim hne (t k) (1 / 2) (by norm_num) le_rfl (bk k) (fun ρ hρ => by
      rw [Finset.mem_filter] at hρ
      have hz := hZ ρ hρ.1
      exact ⟨hz.1, by linarith [hz.2.1], hz.2.2.1, hρ.2⟩)
    have hlog_mono : Real.log ((q : ℝ) * (|t k| + 2)) ≤ Real.log (4 * (q : ℝ) * T) :=
      Real.log_le_log (by positivity) hqt
    calc ∑ ρ ∈ bk k, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ)
        ≤ C₁ * (1 + (1 / 2 : ℝ) * Real.log ((q : ℝ) * (|t k| + 2))) := hlocal
      _ ≤ C₁ * (1 + (1 / 2 : ℝ) * Real.log (4 * (q : ℝ) * T)) := by gcongr
      _ ≤ C₁ * (2 * Real.log (4 * (q : ℝ) * T)) := by nlinarith
      _ = 2 * C₁ * Real.log (4 * (q : ℝ) * T) := by ring
  have hK_le : (K : ℝ) ≤ 3 * T := by
    have h1 : (⌊2 * T⌋₊ : ℝ) ≤ 2 * T := Nat.floor_le (by linarith)
    dsimp only [K]; push_cast; linarith
  calc ∑ ρ ∈ Z, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ)
      ≤ ∑ ρ ∈ (Finset.range K).biUnion bk,
          (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hcover (fun _ _ _ => Nat.cast_nonneg _)
    _ ≤ ∑ k ∈ Finset.range K,
          ∑ ρ ∈ bk k, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) :=
        sum_biUnion_le_of_nonneg' (fun _ _ _ _ => Nat.cast_nonneg _)
    _ ≤ ∑ _k ∈ Finset.range K, (2 * C₁ * Real.log (4 * (q : ℝ) * T)) :=
        Finset.sum_le_sum hbk_bd
    _ = (K : ℝ) * (2 * C₁ * Real.log (4 * (q : ℝ) * T)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ (3 * T) * (2 * C₁ * Real.log (4 * (q : ℝ) * T)) := by
        gcongr
    _ = 6 * C₁ * T * Real.log (4 * (q : ℝ) * T) := by ring

private lemma well_spaced_partition {C₁ : ℝ} (hC₁ : 0 < C₁)
    (h1 : ∀ (q : ℕ) [NeZero q], 2 ≤ q →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → χ ≠ 1 →
        ∀ (t₀ δ : ℝ), 0 < δ → δ ≤ (1 / 2 : ℝ) →
          ∀ Z : Finset ℂ,
            (∀ ρ ∈ Z, DirichletCharacter.LFunction χ ρ = 0 ∧
              1 - δ ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im - t₀| ≤ δ) →
            ∑ ρ ∈ Z, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) ≤
              C₁ * (1 + δ * Real.log ((q : ℝ) * (|t₀| + 2))))
    {q : ℕ} [NeZero q] (hq : 2 ≤ q) {δ T : ℝ} (hδ1 : 0 < δ) (hδ2 : δ ≤ 1 / 2)
    (χ : DirichletCharacter ℂ q) (hprim : χ.IsPrimitive) (hne : χ ≠ 1)
    (Z : Finset ℂ)
    (hZ : ∀ ρ ∈ Z, DirichletCharacter.LFunction χ ρ = 0 ∧
      1 - δ ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| ≤ T) :
    ∃ (S₀ S₁ : Finset ℂ),
      S₀ ⊆ Z ∧ S₁ ⊆ Z ∧
      (∀ ρ₁ ∈ S₀, ∀ ρ₂ ∈ S₀, ρ₁ ≠ ρ₂ → δ ≤ ‖ρ₁ - ρ₂‖) ∧
      (∀ ρ₁ ∈ S₁, ∀ ρ₂ ∈ S₁, ρ₁ ≠ ρ₂ → δ ≤ ‖ρ₁ - ρ₂‖) ∧
      ∑ ρ ∈ Z, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) ≤
        C₁ * (1 + δ * Real.log ((q : ℝ) * (T + 2))) * ((S₀.card : ℝ) + (S₁.card : ℝ)) := by
  let bkt : ℂ → ℤ := fun ρ => ⌊ρ.im / δ⌋
  let K : Finset ℤ := Z.image bkt
  let piece : ℤ → Finset ℂ := fun k => Z.filter (fun ρ => bkt ρ = k)
  have hne_piece : ∀ k ∈ K, (piece k).Nonempty := by
    intro k hk
    obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp hk
    exact ⟨ρ, Finset.mem_filter.mpr ⟨hρ, rfl⟩⟩
  let rep : ℤ → ℂ := fun k =>
    if h : (piece k).Nonempty then h.choose else 0
  have hrep_mem : ∀ k ∈ K, rep k ∈ piece k := by
    intro k hk
    dsimp only [rep]; rw [dif_pos (hne_piece k hk)]
    exact (hne_piece k hk).choose_spec
  have hrep_bkt : ∀ k ∈ K, bkt (rep k) = k :=
    fun k hk => (Finset.mem_filter.mp (hrep_mem k hk)).2
  let K₀ : Finset ℤ := K.filter (fun k => k % 2 = 0)
  let K₁ : Finset ℤ := K.filter (fun k => k % 2 ≠ 0)
  let S₀ : Finset ℂ := K₀.image rep
  let S₁ : Finset ℂ := K₁.image rep
  have hS_sub : ∀ K' ⊆ K, K'.image rep ⊆ Z := by
    intro K' hK' ρ hρ
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hρ
    exact (Finset.mem_filter.mp (hrep_mem k (hK' hk))).1
  have hS_sep : ∀ (K' : Finset ℤ), K' ⊆ K →
      (∀ k₁ ∈ K', ∀ k₂ ∈ K', k₁ ≠ k₂ → k₁ + 2 ≤ k₂ ∨ k₂ + 2 ≤ k₁) →
      ∀ ρ₁ ∈ K'.image rep, ∀ ρ₂ ∈ K'.image rep, ρ₁ ≠ ρ₂ → δ ≤ ‖ρ₁ - ρ₂‖ := by
    intro K' hK' hgap ρ₁ h1 ρ₂ h2 hne_ρ
    obtain ⟨k₁, hk₁, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨k₂, hk₂, rfl⟩ := Finset.mem_image.mp h2
    have hkne : k₁ ≠ k₂ := fun heq => hne_ρ (by rw [heq])
    have hg := hgap k₁ hk₁ k₂ hk₂ hkne
    have hb1 : (k₁ : ℝ) ≤ (rep k₁).im / δ ∧ (rep k₁).im / δ < (k₁ : ℝ) + 1 := by
      have hk1eq : ⌊(rep k₁).im / δ⌋ = k₁ := hrep_bkt k₁ (hK' hk₁)
      have hfl := Int.floor_le ((rep k₁).im / δ)
      have hlt := Int.lt_floor_add_one ((rep k₁).im / δ)
      rw [hk1eq] at hfl hlt
      exact ⟨hfl, hlt⟩
    have hb2 : (k₂ : ℝ) ≤ (rep k₂).im / δ ∧ (rep k₂).im / δ < (k₂ : ℝ) + 1 := by
      have hk2eq : ⌊(rep k₂).im / δ⌋ = k₂ := hrep_bkt k₂ (hK' hk₂)
      have hfl := Int.floor_le ((rep k₂).im / δ)
      have hlt := Int.lt_floor_add_one ((rep k₂).im / δ)
      rw [hk2eq] at hfl hlt
      exact ⟨hfl, hlt⟩
    have him_ge : δ ≤ |(rep k₁).im - (rep k₂).im| := by
      rcases hg with h2 | h2
      · have h2R : (k₁ : ℝ) + 2 ≤ (k₂ : ℝ) := by exact_mod_cast h2
        have hd : 1 ≤ (rep k₂).im / δ - (rep k₁).im / δ := by linarith
        rw [← sub_div, le_div_iff₀ hδ1] at hd
        rw [abs_sub_comm, abs_of_nonneg (by linarith)]
        linarith
      · have h2R : (k₂ : ℝ) + 2 ≤ (k₁ : ℝ) := by exact_mod_cast h2
        have hd : 1 ≤ (rep k₁).im / δ - (rep k₂).im / δ := by linarith
        rw [← sub_div, le_div_iff₀ hδ1] at hd
        rw [abs_of_nonneg (by linarith)]
        linarith
    calc δ ≤ |(rep k₁).im - (rep k₂).im| := him_ge
      _ = |(rep k₁ - rep k₂).im| := by simp
      _ ≤ ‖rep k₁ - rep k₂‖ := Complex.abs_im_le_norm _
  have hrep_inj : Set.InjOn rep (K : Set ℤ) := by
    intro k₁ h1 k₂ h2 heq
    rw [← hrep_bkt k₁ h1, ← hrep_bkt k₂ h2, heq]
  have hcard0 : S₀.card = K₀.card :=
    Finset.card_image_of_injOn (hrep_inj.mono (Finset.filter_subset _ K))
  have hcard1 : S₁.card = K₁.card :=
    Finset.card_image_of_injOn (hrep_inj.mono (Finset.filter_subset _ K))
  have hK_card : K.card = K₀.card + K₁.card := by
    have hdisj : Disjoint K₀ K₁ := by
      rw [Finset.disjoint_left]
      intro k h0 h1
      exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h0).2
    have hunion : K₀ ∪ K₁ = K := by
      ext k
      simp only [K₀, K₁, Finset.mem_union, Finset.mem_filter]
      tauto
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have hpiece_bd : ∀ k ∈ K,
      ∑ ρ ∈ piece k, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) ≤
        C₁ * (1 + δ * Real.log ((q : ℝ) * (T + 2))) := by
    intro k hk
    have hrepZ : rep k ∈ Z := (Finset.mem_filter.mp (hrep_mem k hk)).1
    have hrep_im : |(rep k).im| ≤ T := (hZ (rep k) hrepZ).2.2.2
    have hloc := h1 q hq χ hprim hne (rep k).im δ hδ1 hδ2 (piece k) (fun ρ hρ => by
      rw [Finset.mem_filter] at hρ
      have hz := hZ ρ hρ.1
      have h1a : (k : ℝ) ≤ ρ.im / δ ∧ ρ.im / δ < (k : ℝ) + 1 := by
        have hkeq : ⌊ρ.im / δ⌋ = k := hρ.2
        exact ⟨hkeq ▸ Int.floor_le (ρ.im / δ), hkeq ▸ Int.lt_floor_add_one (ρ.im / δ)⟩
      have h2a : (k : ℝ) ≤ (rep k).im / δ ∧ (rep k).im / δ < (k : ℝ) + 1 := by
        have hkeq : ⌊(rep k).im / δ⌋ = k := hrep_bkt k hk
        have hfl := Int.floor_le ((rep k).im / δ)
        have hlt := Int.lt_floor_add_one ((rep k).im / δ)
        rw [hkeq] at hfl hlt
        exact ⟨hfl, hlt⟩
      have hdiff : |ρ.im - (rep k).im| ≤ δ := by
        rw [abs_le]
        have hd1 : -1 ≤ (ρ.im - (rep k).im) / δ := by rw [sub_div]; linarith
        have hd2 : (ρ.im - (rep k).im) / δ ≤ 1 := by rw [sub_div]; linarith
        rw [le_div_iff₀ hδ1] at hd1
        rw [div_le_iff₀ hδ1] at hd2
        constructor <;> linarith
      exact ⟨hz.1, hz.2.1, hz.2.2.1, hdiff⟩)
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    have hlog_mono : Real.log ((q : ℝ) * (|(rep k).im| + 2)) ≤ Real.log ((q : ℝ) * (T + 2)) :=
      Real.log_le_log (mul_pos hq_pos (by linarith [abs_nonneg (rep k).im])) (by gcongr)
    calc ∑ ρ ∈ piece k, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ)
        ≤ C₁ * (1 + δ * Real.log ((q : ℝ) * (|(rep k).im| + 2))) := hloc
      _ ≤ C₁ * (1 + δ * Real.log ((q : ℝ) * (T + 2))) := by gcongr
  have hcover : Z ⊆ K.biUnion piece := by
    intro ρ hρ
    rw [Finset.mem_biUnion]
    exact ⟨bkt ρ, Finset.mem_image_of_mem bkt hρ, Finset.mem_filter.mpr ⟨hρ, rfl⟩⟩
  refine ⟨S₀, S₁, hS_sub K₀ (Finset.filter_subset _ K), hS_sub K₁ (Finset.filter_subset _ K),
    hS_sep K₀ (Finset.filter_subset _ K) (fun k₁ h1 k₂ h2 hne => by
      have hm1 := (Finset.mem_filter.mp h1).2
      have hm2 := (Finset.mem_filter.mp h2).2
      omega),
    hS_sep K₁ (Finset.filter_subset _ K) (fun k₁ h1 k₂ h2 hne => by
      have hm1 := (Finset.mem_filter.mp h1).2
      have hm2 := (Finset.mem_filter.mp h2).2
      omega), ?_⟩
  calc ∑ ρ ∈ Z, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ)
      ≤ ∑ ρ ∈ K.biUnion piece, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hcover (fun _ _ _ => Nat.cast_nonneg _)
    _ ≤ ∑ k ∈ K, ∑ ρ ∈ piece k, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) :=
        sum_biUnion_le_of_nonneg' (fun _ _ _ _ => Nat.cast_nonneg _)
    _ ≤ ∑ _k ∈ K, (C₁ * (1 + δ * Real.log ((q : ℝ) * (T + 2)))) := Finset.sum_le_sum hpiece_bd
    _ = (K.card : ℝ) * (C₁ * (1 + δ * Real.log ((q : ℝ) * (T + 2)))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = C₁ * (1 + δ * Real.log ((q : ℝ) * (T + 2))) * ((S₀.card : ℝ) + (S₁.card : ℝ)) := by
        rw [hcard0, hcard1, hK_card]; push_cast; ring

/- ### Part 5: Core regime well-spaced cardinality bound -/

private lemma dirichlet_poly_differentiable (M N : ℕ) (hM : 1 ≤ M) (b : ℕ → ℂ) :
    Differentiable ℂ (fun s : ℂ => ∑ n ∈ Finset.Icc M N, b n * ((n : ℂ) ^ (-s))) := by
  refine Differentiable.fun_sum (fun n hn => ?_)
  have hn0 : (n : ℂ) ≠ 0 := by
    have : 1 ≤ n := (Finset.mem_Icc.mp hn).1.trans' hM
    exact_mod_cast (by omega : n ≠ 0)
  refine (differentiable_const (b n)).mul ?_
  have hrew : (fun s : ℂ => (n : ℂ) ^ (-s)) = (fun s : ℂ => Complex.exp (Complex.log (n : ℂ) * (-s))) := by
    ext s; rw [Complex.cpow_def_of_ne_zero hn0]
  rw [hrew]
  exact ((differentiable_id.neg).const_mul (Complex.log (n : ℂ))).cexp

private lemma cpow_neg_add_mul_I {n : ℕ} (hn : 1 ≤ n) (u t : ℝ) :
    (n : ℂ) ^ (-((u : ℂ) + Complex.I * (t : ℂ))) =
      (((n : ℝ) ^ (-u) : ℝ) : ℂ) * ((n : ℂ) ^ (-(Complex.I * (t : ℂ)))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  rw [neg_add, Complex.cpow_add _ _ hn0]
  congr 1
  rw [Complex.ofReal_cpow hn_pos.le]
  simp

private noncomputable def dirPoly (z₁ z Y : ℝ) (M₀ N : ℕ) (q : ℕ)
    (χ : DirichletCharacter ℂ q) (r : ℕ) (s : ℂ) : ℂ :=
  ∑ n ∈ Finset.Icc (M₀ + 1) N,
    ((bvCoeff z₁ z n : ℂ) * (pseudoChar r n : ℂ) * χ (n : ZMod q) *
      (Real.exp (-(n : ℝ) / Y) : ℂ)) * ((n : ℂ) ^ (-s))

private noncomputable def rset (R₀ d : ℕ) : Finset ℕ :=
  (Finset.Icc 1 R₀).filter (fun r => Squarefree r ∧ Nat.Coprime r d)

private noncomputable def innerDirSum (z₁ z Y U : ℝ) (Q R₀ M₀ N : ℕ) (u : ℝ) : ℝ :=
  ∑ q ∈ Finset.range Q,
    ((q + 1 : ℝ) / ((q + 1).totient : ℝ)) *
      ∑ χ ∈ primNonprinc (q + 1),
        ∑ r ∈ rset R₀ (q + 1),
          (1 / (r.totient : ℝ)) *
            ∫ t in (-U)..U, ‖dirPoly z₁ z Y M₀ N (q + 1) χ r ((u : ℂ) + Complex.I * (t : ℂ))‖ ^ 2

private lemma continuous_dirPoly_int (z₁ z Y U : ℝ) (M₀ N q r : ℕ)
    (χ : DirichletCharacter ℂ (q + 1)) :
    Continuous (fun u : ℝ =>
      ∫ t in (-U)..U, ‖dirPoly z₁ z Y M₀ N (q + 1) χ r ((u : ℂ) + Complex.I * (t : ℂ))‖ ^ 2) := by
  have hdiff : Differentiable ℂ (dirPoly z₁ z Y M₀ N (q + 1) χ r) :=
    dirichlet_poly_differentiable (M₀ + 1) N (by omega) _
  have hcont : Continuous (Function.uncurry fun u t : ℝ =>
      ‖dirPoly z₁ z Y M₀ N (q + 1) χ r ((u : ℂ) + Complex.I * (t : ℂ))‖ ^ 2) :=
    ((hdiff.continuous.comp (by fun_prop)).norm).pow 2
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont (-U) U

private lemma innerDirSum_le_of_H4 {C₄ : ℝ}
    (h4 : ∀ (Q R₀ : ℕ) (U : ℝ), 1 ≤ Q → 1 ≤ R₀ → 1 ≤ U →
      ∀ (M N : ℕ) (c : ℕ → ℂ), 1 ≤ M →
        ∑ q ∈ Finset.range Q,
          ((q + 1 : ℝ) / ((q + 1).totient : ℝ)) *
            ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ (q + 1) => χ.IsPrimitive),
              ∑ r ∈ (Finset.Icc 1 R₀).filter (fun r => Squarefree r ∧ Nat.Coprime r (q + 1)),
                (1 / (r.totient : ℝ)) *
                  ∫ t in (-U)..U,
                    ‖∑ n ∈ Finset.Icc M N,
                      c n * (pseudoChar r n : ℂ) * χ (n : ZMod (q + 1)) *
                        ((n : ℂ) ^ (-(Complex.I * (t : ℂ))))‖ ^ 2 ≤
        C₄ * ∑ n ∈ Finset.Icc M N,
          (((Q : ℝ) ^ 2 * (R₀ : ℝ) ^ 2 * U + (n : ℝ)) * ‖c n‖ ^ 2))
    {Q R₀ M₀ N : ℕ} {z₁ z Y U : ℝ} (hQ : 1 ≤ Q) (hR₀ : 1 ≤ R₀) (hU : 1 ≤ U) (u : ℝ) :
    innerDirSum z₁ z Y U Q R₀ M₀ N u ≤
      C₄ * ∑ n ∈ Finset.Icc (M₀ + 1) N,
        (((Q : ℝ) ^ 2 * (R₀ : ℝ) ^ 2 * U + (n : ℝ)) *
          ((bvCoeff z₁ z n) ^ 2 * (n : ℝ) ^ (-2 * u) * Real.exp (-2 * (n : ℝ) / Y))) := by
  let c : ℕ → ℂ := fun n =>
    (bvCoeff z₁ z n : ℂ) * (((n : ℝ) ^ (-u) : ℝ) : ℂ) * (Real.exp (-(n : ℝ) / Y) : ℂ)
  have hFeq_u : ∀ (q : ℕ) (χ : DirichletCharacter ℂ (q + 1)) (r : ℕ) (t : ℝ),
      dirPoly z₁ z Y M₀ N (q + 1) χ r ((u : ℂ) + Complex.I * (t : ℂ)) =
        ∑ n ∈ Finset.Icc (M₀ + 1) N,
          c n * (pseudoChar r n : ℂ) * χ (n : ZMod (q + 1)) *
            ((n : ℂ) ^ (-(Complex.I * (t : ℂ)))) := by
    intro q χ r t
    dsimp only [dirPoly, c]
    apply Finset.sum_congr rfl; intro n hn
    have hn1 : 1 ≤ n := by rw [Finset.mem_Icc] at hn; omega
    rw [cpow_neg_add_mul_I hn1 u t]
    ring
  have h4u := h4 Q R₀ U hQ hR₀ hU (M₀ + 1) N c (by omega)
  have hU_le : -U ≤ U := by linarith
  refine le_trans ?_ (h4u.trans_eq ?_)
  · dsimp only [innerDirSum]
    apply Finset.sum_le_sum; intro q _
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc ∑ χ ∈ primNonprinc (q + 1), ∑ r ∈ rset R₀ (q + 1),
            (1 / (r.totient : ℝ)) *
              ∫ t in (-U)..U, ‖dirPoly z₁ z Y M₀ N (q + 1) χ r ((u : ℂ) + Complex.I * (t : ℂ))‖ ^ 2
        = ∑ χ ∈ primNonprinc (q + 1),
            ∑ r ∈ (Finset.Icc 1 R₀).filter (fun r => Squarefree r ∧ Nat.Coprime r (q + 1)),
              (1 / (r.totient : ℝ)) *
                ∫ t in (-U)..U,
                  ‖∑ n ∈ Finset.Icc (M₀ + 1) N,
                    c n * (pseudoChar r n : ℂ) * χ (n : ZMod (q + 1)) *
                      ((n : ℂ) ^ (-(Complex.I * (t : ℂ))))‖ ^ 2 := by
          apply Finset.sum_congr rfl; intro χ _
          apply Finset.sum_congr (by ext r; simp [rset]); intro r _
          exact congrArg (fun x => (1 / (r.totient : ℝ)) * x)
            (intervalIntegral.integral_congr fun t _ =>
              congrArg (fun z : ℂ => ‖z‖ ^ 2) (hFeq_u q χ r t))
      _ ≤ _ := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (primNonprinc_subset_prim (q + 1) _) ?_
          intro χ _ _
          exact Finset.sum_nonneg fun r _ => mul_nonneg (by positivity)
            (intervalIntegral.integral_nonneg hU_le fun _ _ => sq_nonneg _)
  · congr 1
    apply Finset.sum_congr rfl; intro n hn
    congr 1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      have : 1 ≤ n := by rw [Finset.mem_Icc] at hn; omega
      exact_mod_cast (by omega : 0 < n)
    dsimp only [c]
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, mul_pow, sq_abs, sq_abs, sq_abs,
      ← Real.rpow_natCast ((n : ℝ) ^ (-u)) 2, ← Real.rpow_mul hn_pos.le,
      ← Real.exp_nat_mul]
    congr 1
    · congr 1; ring
    · congr 1; ring

private lemma integral_innerDirSum_le {C₂ C₄ z₁ z Y U σ δ : ℝ} {Q R₀ N : ℕ}
    (hC₂ : 0 < C₂) (hC₄ : 0 < C₄) (hz₁ : 2 ≤ z₁) (hz : 2 * z₁ ≤ z)
    (hY_ge_2z₁ : 2 * z₁ ≤ Y) (hU_nn : 0 ≤ U) (hδ_pos : 0 < δ) (hδ_hi : δ ≤ 1 / 10) (hσ : σ = 1 - δ)
    (hQRU_le : (Q : ℝ) ^ 2 * (R₀ : ℝ) ^ 2 * U ≤ 2 * z₁)
    (hBV : ∀ k : ℕ, ∑ n ∈ Finset.Ioc ⌊z₁⌋₊ k, (bvCoeff z₁ z n) ^ 2 ≤
      C₂ * (k : ℝ) / Real.log (z / z₁))
    (hinner_le : ∀ u : ℝ,
      innerDirSum z₁ z Y U Q R₀ ⌊z₁⌋₊ N u ≤
        C₄ * ∑ n ∈ Finset.Icc (⌊z₁⌋₊ + 1) N,
          (((Q : ℝ) ^ 2 * (R₀ : ℝ) ^ 2 * U + (n : ℝ)) *
            ((bvCoeff z₁ z n) ^ 2 * (n : ℝ) ^ (-2 * u) * Real.exp (-2 * (n : ℝ) / Y)))) :
    ∫ u in (σ - δ / 2)..(1 + δ / 2), innerDirSum z₁ z Y U Q R₀ ⌊z₁⌋₊ N u ≤
      C₄ * (1 / (2 * Real.log z₁)) * (C₂ / Real.log (z / z₁)) * (5 / δ) * Y ^ (3 * δ) := by
  set M₀ : ℕ := ⌊z₁⌋₊
  have hIoc_eq : Finset.Ioc M₀ N = Finset.Icc (M₀ + 1) N := by
    ext n; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
  have hmono : ∫ u in (σ - δ / 2)..(1 + δ / 2), innerDirSum z₁ z Y U Q R₀ M₀ N u ≤
      ∫ u in (σ - δ / 2)..(1 + δ / 2),
        C₄ * ∑ n ∈ Finset.Icc (M₀ + 1) N,
          (((Q : ℝ) ^ 2 * (R₀ : ℝ) ^ 2 * U + (n : ℝ)) *
            ((bvCoeff z₁ z n) ^ 2 * (n : ℝ) ^ (-2 * u) * Real.exp (-2 * (n : ℝ) / Y))) := by
    refine intervalIntegral.integral_mono_on (by linarith) ?_ ?_ (fun u _ => hinner_le u)
    · refine Continuous.intervalIntegrable ?_ _ _
      exact continuous_finsetSum _ (fun q _ => continuous_const.mul
        (continuous_finsetSum _ (fun χ _ =>
          continuous_finsetSum _ (fun r _ =>
            (continuous_dirPoly_int z₁ z Y U M₀ N q r χ).const_mul _))))
    · refine Continuous.intervalIntegrable ?_ _ _
      refine continuous_const.mul (continuous_finsetSum _ (fun n hn => ?_))
      have hn_pos : (0 : ℝ) < (n : ℝ) := by
        have : 1 ≤ n := by rw [Finset.mem_Icc] at hn; omega
        exact_mod_cast (by omega : 0 < n)
      have hcont_u : Continuous (fun u : ℝ => (n : ℝ) ^ (-2 * u)) := by
        have : (fun u : ℝ => (n : ℝ) ^ (-2 * u)) = fun u => Real.exp (Real.log (n : ℝ) * (-2 * u)) := by
          ext u; exact Real.rpow_def_of_pos hn_pos _
        rw [this]; fun_prop
      exact continuous_const.mul ((continuous_const.mul hcont_u).mul continuous_const)
  have hsw : ∫ u in (σ - δ / 2)..(1 + δ / 2),
      C₄ * ∑ n ∈ Finset.Icc (M₀ + 1) N,
        (((Q : ℝ) ^ 2 * (R₀ : ℝ) ^ 2 * U + (n : ℝ)) *
          ((bvCoeff z₁ z n) ^ 2 * (n : ℝ) ^ (-2 * u) * Real.exp (-2 * (n : ℝ) / Y))) =
      C₄ * ∑ n ∈ Finset.Icc (M₀ + 1) N,
        (((Q : ℝ) ^ 2 * (R₀ : ℝ) ^ 2 * U + (n : ℝ)) * (bvCoeff z₁ z n) ^ 2 *
          Real.exp (-2 * (n : ℝ) / Y) *
          ∫ u in (σ - δ / 2)..(1 + δ / 2), (n : ℝ) ^ (-2 * u)) := by
    rw [intervalIntegral.integral_const_mul]
    congr 1
    rw [intervalIntegral.integral_finsetSum]
    · apply Finset.sum_congr rfl; intro n _
      have hrew : (fun u : ℝ => (((Q : ℝ) ^ 2 * (R₀ : ℝ) ^ 2 * U + (n : ℝ)) *
          ((bvCoeff z₁ z n) ^ 2 * (n : ℝ) ^ (-2 * u) * Real.exp (-2 * (n : ℝ) / Y)))) =
          fun u => ((((Q : ℝ) ^ 2 * (R₀ : ℝ) ^ 2 * U + (n : ℝ)) * (bvCoeff z₁ z n) ^ 2 *
            Real.exp (-2 * (n : ℝ) / Y)) * (n : ℝ) ^ (-2 * u)) := by
        ext u; ring
      rw [hrew, intervalIntegral.integral_const_mul]
    · intro n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by
        have : 1 ≤ n := by rw [Finset.mem_Icc] at hn; omega
        exact_mod_cast (by omega : 0 < n)
      have hcont_u : Continuous (fun u : ℝ => (n : ℝ) ^ (-2 * u)) := by
        have : (fun u : ℝ => (n : ℝ) ^ (-2 * u)) = fun u => Real.exp (Real.log (n : ℝ) * (-2 * u)) := by
          ext u; exact Real.rpow_def_of_pos hn_pos _
        rw [this]; fun_prop
      exact (continuous_const.mul ((continuous_const.mul hcont_u).mul continuous_const)).intervalIntegrable _ _
  have hlogz₁_pos : 0 < Real.log z₁ := Real.log_pos (by linarith)
  have hlogzz₁_pos : 0 < Real.log (z / z₁) :=
    Real.log_pos (by rw [lt_div_iff₀ (by linarith)]; linarith)
  have hterm_u : ∑ n ∈ Finset.Icc (M₀ + 1) N,
      (((Q : ℝ) ^ 2 * (R₀ : ℝ) ^ 2 * U + (n : ℝ)) * (bvCoeff z₁ z n) ^ 2 *
        Real.exp (-2 * (n : ℝ) / Y) *
        ∫ u in (σ - δ / 2)..(1 + δ / 2), (n : ℝ) ^ (-2 * u)) ≤
      (1 / (2 * Real.log z₁)) *
        ((Q : ℝ) ^ 2 * (R₀ : ℝ) ^ 2 * U *
          (∑ n ∈ Finset.Ioc M₀ N,
            (bvCoeff z₁ z n) ^ 2 * (n : ℝ) ^ (-2 + 3 * δ) * Real.exp (-2 * (n : ℝ) / Y)) +
         ∑ n ∈ Finset.Ioc M₀ N,
            (bvCoeff z₁ z n) ^ 2 * (n : ℝ) ^ (-1 + 3 * δ) * Real.exp (-2 * (n : ℝ) / Y)) := by
    rw [hIoc_eq, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_le_sum; intro n hn
    have hn_gt : z₁ < (n : ℝ) := by
      have h1 : M₀ + 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have h2 := Nat.lt_floor_add_one z₁
      have h3 : ((M₀ + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h1
      push_cast at h3; linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have hu_bd := integral_rpow_neg_two_mul_le hz₁ hδ_pos hσ hn_gt
    have hmul_pow : (n : ℝ) * (n : ℝ) ^ (-2 + 3 * δ) = (n : ℝ) ^ (-1 + 3 * δ) := by
      calc (n : ℝ) * (n : ℝ) ^ (-2 + 3 * δ)
          = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-2 + 3 * δ) := by rw [Real.rpow_one]
        _ = (n : ℝ) ^ (-1 + 3 * δ) := by rw [← Real.rpow_add hn_pos]; ring_nf
    have hnn : 0 ≤ (((Q : ℝ) ^ 2 * (R₀ : ℝ) ^ 2 * U + (n : ℝ)) * (bvCoeff z₁ z n) ^ 2 *
        Real.exp (-2 * (n : ℝ) / Y)) := by positivity
    calc (((Q : ℝ) ^ 2 * (R₀ : ℝ) ^ 2 * U + (n : ℝ)) * (bvCoeff z₁ z n) ^ 2 *
            Real.exp (-2 * (n : ℝ) / Y) *
            ∫ u in (σ - δ / 2)..(1 + δ / 2), (n : ℝ) ^ (-2 * u))
        ≤ (((Q : ℝ) ^ 2 * (R₀ : ℝ) ^ 2 * U + (n : ℝ)) * (bvCoeff z₁ z n) ^ 2 *
            Real.exp (-2 * (n : ℝ) / Y)) * ((n : ℝ) ^ (-2 + 3 * δ) / (2 * Real.log z₁)) :=
          mul_le_mul_of_nonneg_left hu_bd hnn
      _ = (1 / (2 * Real.log z₁)) *
            ((Q : ℝ) ^ 2 * (R₀ : ℝ) ^ 2 * U *
              ((bvCoeff z₁ z n) ^ 2 * (n : ℝ) ^ (-2 + 3 * δ) * Real.exp (-2 * (n : ℝ) / Y)) +
            (bvCoeff z₁ z n) ^ 2 * ((n : ℝ) * (n : ℝ) ^ (-2 + 3 * δ)) *
              Real.exp (-2 * (n : ℝ) / Y)) := by ring
      _ = (1 / (2 * Real.log z₁)) *
            ((Q : ℝ) ^ 2 * (R₀ : ℝ) ^ 2 * U *
              ((bvCoeff z₁ z n) ^ 2 * (n : ℝ) ^ (-2 + 3 * δ) * Real.exp (-2 * (n : ℝ) / Y)) +
            (bvCoeff z₁ z n) ^ 2 * (n : ℝ) ^ (-1 + 3 * δ) * Real.exp (-2 * (n : ℝ) / Y)) := by
          rw [hmul_pow]
  have hbv1 := sum_bv_term1_le (Y := Y) hC₂ hz₁ hz hδ_pos hδ_hi (by linarith) hBV N
  have hbv2 := sum_bv_term2_le hC₂ hz₁ hz hδ_pos hδ_hi hY_ge_2z₁ hBV N
  have hz₁_pow_le : z₁ * z₁ ^ (-1 + 3 * δ) ≤ Y ^ (3 * δ) := by
    have hz₁_pos : 0 < z₁ := by linarith
    calc z₁ * z₁ ^ (-1 + 3 * δ)
        = z₁ ^ (1 : ℝ) * z₁ ^ (-1 + 3 * δ) := by rw [Real.rpow_one]
      _ = z₁ ^ (3 * δ) := by rw [← Real.rpow_add hz₁_pos]; ring_nf
      _ ≤ Y ^ (3 * δ) := Real.rpow_le_rpow hz₁_pos.le (by linarith) (by linarith)
  have h10_le : (10 : ℝ) ≤ 1 / δ := by rw [le_div_iff₀ hδ_pos]; linarith
  have hcomb : (Q : ℝ) ^ 2 * (R₀ : ℝ) ^ 2 * U * ((C₂ / Real.log (z / z₁)) * 5 * z₁ ^ (-1 + 3 * δ)) +
      (C₂ / Real.log (z / z₁)) * (4 / δ) * Y ^ (3 * δ) ≤
      (C₂ / Real.log (z / z₁)) * (5 / δ) * Y ^ (3 * δ) := by
    have h1 : (Q : ℝ) ^ 2 * (R₀ : ℝ) ^ 2 * U * ((C₂ / Real.log (z / z₁)) * 5 * z₁ ^ (-1 + 3 * δ)) ≤
        (C₂ / Real.log (z / z₁)) * 10 * (z₁ * z₁ ^ (-1 + 3 * δ)) := by
      have := mul_le_mul_of_nonneg_right hQRU_le
        (show 0 ≤ (C₂ / Real.log (z / z₁)) * 5 * z₁ ^ (-1 + 3 * δ) by positivity)
      exact this.trans_eq (by ring)
    have h2 : (C₂ / Real.log (z / z₁)) * 10 * (z₁ * z₁ ^ (-1 + 3 * δ)) ≤
        (C₂ / Real.log (z / z₁)) * (1 / δ) * Y ^ (3 * δ) := by
      calc (C₂ / Real.log (z / z₁)) * 10 * (z₁ * z₁ ^ (-1 + 3 * δ))
          ≤ (C₂ / Real.log (z / z₁)) * 10 * Y ^ (3 * δ) := by gcongr
        _ ≤ (C₂ / Real.log (z / z₁)) * (1 / δ) * Y ^ (3 * δ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h10_le (by positivity))
              (Real.rpow_nonneg (by linarith) _)
    have h5eq : (5 / δ : ℝ) = 1 / δ + 4 / δ := by ring
    calc (Q : ℝ) ^ 2 * (R₀ : ℝ) ^ 2 * U * ((C₂ / Real.log (z / z₁)) * 5 * z₁ ^ (-1 + 3 * δ)) +
          (C₂ / Real.log (z / z₁)) * (4 / δ) * Y ^ (3 * δ)
        ≤ (C₂ / Real.log (z / z₁)) * (1 / δ) * Y ^ (3 * δ) +
          (C₂ / Real.log (z / z₁)) * (4 / δ) * Y ^ (3 * δ) := by linarith
      _ = (C₂ / Real.log (z / z₁)) * (1 / δ + 4 / δ) * Y ^ (3 * δ) := by ring
      _ = (C₂ / Real.log (z / z₁)) * (5 / δ) * Y ^ (3 * δ) := by rw [← h5eq]
  calc ∫ u in (σ - δ / 2)..(1 + δ / 2), innerDirSum z₁ z Y U Q R₀ M₀ N u
      ≤ C₄ * ∑ n ∈ Finset.Icc (M₀ + 1) N,
          (((Q : ℝ) ^ 2 * (R₀ : ℝ) ^ 2 * U + (n : ℝ)) * (bvCoeff z₁ z n) ^ 2 *
            Real.exp (-2 * (n : ℝ) / Y) *
            ∫ u in (σ - δ / 2)..(1 + δ / 2), (n : ℝ) ^ (-2 * u)) := hmono.trans_eq hsw
    _ ≤ C₄ * ((1 / (2 * Real.log z₁)) *
          ((Q : ℝ) ^ 2 * (R₀ : ℝ) ^ 2 * U *
            ((C₂ / Real.log (z / z₁)) * 5 * z₁ ^ (-1 + 3 * δ)) +
          (C₂ / Real.log (z / z₁)) * (4 / δ) * Y ^ (3 * δ))) := by
        gcongr
        refine hterm_u.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ hbv2) (by positivity))
        exact mul_le_mul_of_nonneg_left hbv1 (by positivity)
    _ ≤ C₄ * ((1 / (2 * Real.log z₁)) * ((C₂ / Real.log (z / z₁)) * (5 / δ) * Y ^ (3 * δ))) := by
        gcongr
    _ = C₄ * (1 / (2 * Real.log z₁)) * (C₂ / Real.log (z / z₁)) * (5 / δ) * Y ^ (3 * δ) := by
        ring

private lemma dirPoly_rect_le {z₁ z Y σ δ T U : ℝ} {M₀ N q r : ℕ}
    {χ : DirichletCharacter ℂ (q + 1)} {S : Finset ℂ}
    (hT : 1 ≤ T) (hδ_pos : 0 < δ) (hσ : σ = 1 - δ) (hT_r₀ : T + δ / 2 ≤ U)
    (hS_box : ∀ ρ ∈ S, σ ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| ≤ T)
    (hS_sep : ∀ ρ₁ ∈ S, ∀ ρ₂ ∈ S, ρ₁ ≠ ρ₂ → 1 - σ ≤ ‖ρ₁ - ρ₂‖) :
    ∑ ρ ∈ S, ‖dirPoly z₁ z Y M₀ N (q + 1) χ r ρ‖ ^ 2 ≤
      (4 / (Real.pi * δ ^ 2)) *
        ∫ u in (σ - δ / 2)..(1 + δ / 2),
          ∫ t in (-U)..U, ‖dirPoly z₁ z Y M₀ N (q + 1) χ r ((u : ℂ) + Complex.I * (t : ℂ))‖ ^ 2 := by
  set r₀ : ℝ := δ / 2
  have hr₀_pos : 0 < r₀ := by positivity
  have hdiff : Differentiable ℂ (dirPoly z₁ z Y M₀ N (q + 1) χ r) :=
    dirichlet_poly_differentiable (M₀ + 1) N (by omega) _
  have h1 := disjoint_disks_sum_le_rect_integral (dirPoly z₁ z Y M₀ N (q + 1) χ r) hdiff
    (a := σ) (b := 1) (T := T) (r₀ := r₀) (by linarith) (by linarith) hr₀_pos S
    hS_box (fun ρ₁ h1 ρ₂ h2 hne => by
      rw [show 2 * r₀ = 1 - σ by dsimp only [r₀]; linarith]
      exact hS_sep ρ₁ h1 ρ₂ h2 hne)
  have hconst : 1 / (Real.pi * r₀ ^ 2) = 4 / (Real.pi * δ ^ 2) := by
    dsimp only [r₀]; field_simp [Real.pi_pos.ne', hδ_pos.ne']; ring
  rw [hconst] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine intervalIntegral.integral_mono_on (by dsimp only [r₀]; linarith) ?_ ?_ ?_
  · have hcont : Continuous (Function.uncurry fun u t : ℝ =>
        ‖dirPoly z₁ z Y M₀ N (q + 1) χ r ((u : ℂ) + Complex.I * (t : ℂ))‖ ^ 2) :=
      ((hdiff.continuous.comp (by fun_prop)).norm).pow 2
    exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      hcont (-T - r₀) (T + r₀)).intervalIntegrable _ _
  · have hcont : Continuous (Function.uncurry fun u t : ℝ =>
        ‖dirPoly z₁ z Y M₀ N (q + 1) χ r ((u : ℂ) + Complex.I * (t : ℂ))‖ ^ 2) :=
      ((hdiff.continuous.comp (by fun_prop)).norm).pow 2
    exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      hcont (-U) U).intervalIntegrable _ _
  · intro u _
    have hcont_t : Continuous (fun t : ℝ =>
        ‖dirPoly z₁ z Y M₀ N (q + 1) χ r ((u : ℂ) + Complex.I * (t : ℂ))‖ ^ 2) :=
      ((hdiff.continuous.comp (by fun_prop)).norm).pow 2
    rw [intervalIntegral.integral_of_le (by linarith : -T - r₀ ≤ T + r₀),
      intervalIntegral.integral_of_le (by linarith : -U ≤ U)]
    refine MeasureTheory.setIntegral_mono_set
      (hcont_t.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
      (Filter.Eventually.of_forall fun _ => sq_nonneg _) ?_
    exact Filter.Eventually.of_forall (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)

private lemma innerDirSum_swap_integral (z₁ z Y U σ δ : ℝ) (Q R₀ M₀ N : ℕ) :
    ∑ q ∈ Finset.range Q,
      ((q + 1 : ℝ) / ((q + 1).totient : ℝ)) *
        ∑ χ ∈ primNonprinc (q + 1),
          ∑ r ∈ rset R₀ (q + 1),
            (1 / (r.totient : ℝ)) *
              ∫ u in (σ - δ / 2)..(1 + δ / 2),
                ∫ t in (-U)..U,
                  ‖dirPoly z₁ z Y M₀ N (q + 1) χ r ((u : ℂ) + Complex.I * (t : ℂ))‖ ^ 2 =
    ∫ u in (σ - δ / 2)..(1 + δ / 2), innerDirSum z₁ z Y U Q R₀ M₀ N u := by
  dsimp only [innerDirSum]
  rw [intervalIntegral.integral_finsetSum]
  · apply Finset.sum_congr rfl; intro q _
    rw [intervalIntegral.integral_const_mul]
    congr 1
    rw [intervalIntegral.integral_finsetSum]
    · apply Finset.sum_congr rfl; intro χ _
      rw [intervalIntegral.integral_finsetSum]
      · apply Finset.sum_congr rfl; intro r _
        rw [intervalIntegral.integral_const_mul]
      · intro r _
        exact ((continuous_dirPoly_int z₁ z Y U M₀ N q r χ).const_mul _).intervalIntegrable _ _
    · intro χ _
      refine Continuous.intervalIntegrable ?_ _ _
      exact continuous_finsetSum _ (fun r _ =>
        (continuous_dirPoly_int z₁ z Y U M₀ N q r χ).const_mul _)
  · intro q _
    refine Continuous.intervalIntegrable ?_ _ _
    exact continuous_const.mul (continuous_finsetSum _ (fun χ _ =>
      continuous_finsetSum _ (fun r _ =>
        (continuous_dirPoly_int z₁ z Y U M₀ N q r χ).const_mul _)))

private lemma well_spaced_algebra_finish {C₂ C₄ D δ logR₀ total : ℝ}
    (hC₂ : 0 < C₂) (hC₄ : 0 < C₄) (hD_pos : 0 < D) (hlogD_pos : 0 < Real.log D)
    (hδ_pos : 0 < δ) (hδ_lo : 1 / Real.log D ≤ δ) (hlogR₀_ge : Real.log D / 40 ≤ logR₀)
    (htotal_nn : 0 ≤ total)
    (hfull : (1 / 4 : ℝ) * logR₀ * total ≤
      (4 / (Real.pi * δ ^ 2)) *
        (C₄ * (1 / (2 * ((11 / 10 : ℝ) * Real.log D))) *
          (C₂ / ((1 / 10 : ℝ) * Real.log D)) * (5 / δ) * D ^ (9 * δ))) :
    total ≤ (400000 * C₂ * C₄) * D ^ (9 * δ) := by
  have hδL : 1 ≤ δ * Real.log D := by
    rw [one_div, inv_le_iff_one_le_mul₀' hlogD_pos] at hδ_lo
    linarith
  have hδL3 : 1 ≤ (δ * Real.log D) ^ 3 := one_le_pow₀ hδL
  have hstep1 : (1 / 160 : ℝ) * Real.log D * total ≤ (1 / 4 : ℝ) * logR₀ * total :=
    mul_le_mul_of_nonneg_right (by linarith) htotal_nn
  have hbound_rhs :
      (4 / (Real.pi * δ ^ 2)) *
        (C₄ * (1 / (2 * ((11 / 10 : ℝ) * Real.log D))) *
          (C₂ / ((1 / 10 : ℝ) * Real.log D)) * (5 / δ) * D ^ (9 * δ)) ≤
      (1000 * C₂ * C₄) * (Real.log D / (δ * Real.log D) ^ 3) * D ^ (9 * δ) := by
    have hcoeff : (4 / (Real.pi * δ ^ 2)) *
        (C₄ * (1 / (2 * ((11 / 10 : ℝ) * Real.log D))) *
          (C₂ / ((1 / 10 : ℝ) * Real.log D)) * (5 / δ) * D ^ (9 * δ)) =
        (1000 / (11 * Real.pi)) * (C₂ * C₄) * (Real.log D / (δ * Real.log D) ^ 3) * D ^ (9 * δ) := by
      field_simp [Real.pi_pos.ne', hδ_pos.ne', hlogD_pos.ne']
      ring
    rw [hcoeff]
    have hfrac : (1000 / (11 * Real.pi) : ℝ) ≤ 1000 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [Real.pi_gt_three]
    have hnn : 0 ≤ (C₂ * C₄) * (Real.log D / (δ * Real.log D) ^ 3) * D ^ (9 * δ) := by positivity
    calc (1000 / (11 * Real.pi)) * (C₂ * C₄) * (Real.log D / (δ * Real.log D) ^ 3) * D ^ (9 * δ)
        = (1000 / (11 * Real.pi)) * ((C₂ * C₄) * (Real.log D / (δ * Real.log D) ^ 3) * D ^ (9 * δ)) := by ring
      _ ≤ 1000 * ((C₂ * C₄) * (Real.log D / (δ * Real.log D) ^ 3) * D ^ (9 * δ)) :=
          mul_le_mul_of_nonneg_right hfrac hnn
      _ = (1000 * C₂ * C₄) * (Real.log D / (δ * Real.log D) ^ 3) * D ^ (9 * δ) := by ring
  have hdiv_le : Real.log D / (δ * Real.log D) ^ 3 ≤ Real.log D :=
    div_le_self hlogD_pos.le hδL3
  have hcomb2 : (1 / 160 : ℝ) * Real.log D * total ≤ (1000 * C₂ * C₄) * Real.log D * D ^ (9 * δ) := by
    calc (1 / 160 : ℝ) * Real.log D * total
        ≤ (1000 * C₂ * C₄) * (Real.log D / (δ * Real.log D) ^ 3) * D ^ (9 * δ) :=
          (hstep1.trans hfull).trans hbound_rhs
      _ ≤ (1000 * C₂ * C₄) * Real.log D * D ^ (9 * δ) := by gcongr
  have h160 : total ≤ (160000 * C₂ * C₄) * D ^ (9 * δ) := by
    have hmul := mul_le_mul_of_nonneg_left hcomb2 (show 0 ≤ (160 / Real.log D) by positivity)
    have hlhs : (160 / Real.log D) * ((1 / 160 : ℝ) * Real.log D * total) = total := by
      field_simp [hlogD_pos.ne']
    have hrhs : (160 / Real.log D) * ((1000 * C₂ * C₄) * Real.log D * D ^ (9 * δ)) =
        (160000 * C₂ * C₄) * D ^ (9 * δ) := by
      field_simp [hlogD_pos.ne']; ring
    linarith
  calc total ≤ (160000 * C₂ * C₄) * D ^ (9 * δ) := h160
    _ ≤ (400000 * C₂ * C₄) * D ^ (9 * δ) := by gcongr; norm_num

private lemma well_spaced_card_bound {C₂ C₄ Y₀ : ℝ} (hC₂ : 0 < C₂) (hC₄ : 0 < C₄) (hY₀ : 2 ≤ Y₀)
    (h2 : ∀ (z₁ z : ℝ), 2 ≤ z₁ → 2 * z₁ ≤ z → ∀ N : ℕ,
      ∑ n ∈ Finset.Ioc ⌊z₁⌋₊ N, (bvCoeff z₁ z n) ^ 2 ≤ C₂ * (N : ℝ) / Real.log (z / z₁))
    (h3 : ∀ (q r : ℕ) [NeZero q], 2 ≤ q → 1 ≤ r → Squarefree r → Nat.Coprime r q →
      ∀ (χ : DirichletCharacter ℂ q), χ.IsPrimitive → χ ≠ 1 →
        ∀ (ρ : ℂ), DirichletCharacter.LFunction χ ρ = 0 →
          (9 / 10 : ℝ) ≤ ρ.re → ρ.re ≤ 1 →
          ∀ (z₁ z Y : ℝ), 2 ≤ z₁ → 2 * z₁ ≤ z → Y₀ ≤ Y →
            ((q : ℝ) * (|ρ.im| + 2)) ^ (3 / 10 : ℝ) * (r : ℝ) ^ (3 / 5 : ℝ) *
              z ^ (1 / 2 : ℝ) ≤ Y ^ (7 / 20 : ℝ) →
            (1 / 2 : ℝ) ≤
              ‖∑ n ∈ Finset.Ioc ⌊z₁⌋₊ ⌊Y * (Real.log Y) ^ 2⌋₊,
                (bvCoeff z₁ z n : ℂ) * (pseudoChar r n : ℂ) * χ (n : ZMod q) *
                  ((n : ℂ) ^ (-ρ)) * (Real.exp (-(n : ℝ) / Y) : ℂ)‖)
    (h4 : ∀ (Q R₀ : ℕ) (U : ℝ), 1 ≤ Q → 1 ≤ R₀ → 1 ≤ U →
      ∀ (M N : ℕ) (c : ℕ → ℂ), 1 ≤ M →
        ∑ q ∈ Finset.range Q,
          ((q + 1 : ℝ) / ((q + 1).totient : ℝ)) *
            ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ (q + 1) => χ.IsPrimitive),
              ∑ r ∈ (Finset.Icc 1 R₀).filter (fun r => Squarefree r ∧ Nat.Coprime r (q + 1)),
                (1 / (r.totient : ℝ)) *
                  ∫ t in (-U)..U,
                    ‖∑ n ∈ Finset.Icc M N,
                      c n * (pseudoChar r n : ℂ) * χ (n : ZMod (q + 1)) *
                        ((n : ℂ) ^ (-(Complex.I * (t : ℂ))))‖ ^ 2 ≤
        C₄ * ∑ n ∈ Finset.Icc M N,
          (((Q : ℝ) ^ 2 * (R₀ : ℝ) ^ 2 * U + (n : ℝ)) * ‖c n‖ ^ 2))
    {Q : ℕ} {σ T : ℝ} (hQ : 1 ≤ Q) (hT : 1 ≤ T)
    (hD_ge : max (Real.exp 100) Y₀ ≤ (Q : ℝ) ^ 2 * T)
    (hσ_lo : (9 / 10 : ℝ) ≤ σ) (hσ_hi : σ ≤ 1 - 1 / Real.log ((Q : ℝ) ^ 2 * T))
    (S : (q : ℕ) → [NeZero q] → DirichletCharacter ℂ q → Finset ℂ)
    (hS_zero : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), ∀ ρ ∈ S q χ,
      DirichletCharacter.LFunction χ ρ = 0 ∧ σ ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| ≤ T)
    (hS_sep : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      ∀ ρ₁ ∈ S q χ, ∀ ρ₂ ∈ S q χ, ρ₁ ≠ ρ₂ → 1 - σ ≤ ‖ρ₁ - ρ₂‖) :
    ∑ q ∈ Finset.range Q, ∑ χ ∈ primNonprinc (q + 1), ((S (q + 1) χ).card : ℝ) ≤
      (400000 * C₂ * C₄) * (((Q : ℝ) ^ 2 * T) ^ (9 * (1 - σ))) := by
  set D : ℝ := (Q : ℝ) ^ 2 * T
  have hD_exp100 : Real.exp 100 ≤ D := (le_max_left _ _).trans hD_ge
  have hD_Y₀ : Y₀ ≤ D := (le_max_right _ _).trans hD_ge
  have hD_pos : 0 < D := (Real.exp_pos 100).trans_le hD_exp100
  have hlogD_ge : 100 ≤ Real.log D := by
    calc (100 : ℝ) = Real.log (Real.exp 100) := (Real.log_exp 100).symm
      _ ≤ Real.log D := Real.log_le_log (Real.exp_pos 100) hD_exp100
  have hlogD_pos : 0 < Real.log D := by linarith
  set δ : ℝ := 1 - σ
  have hδ_lo : 1 / Real.log D ≤ δ := by dsimp only [δ]; linarith
  have hδ_pos : 0 < δ := (by positivity : 0 < 1 / Real.log D).trans_le hδ_lo
  have hδ_hi : δ ≤ 1 / 10 := by dsimp only [δ]; linarith
  set R₀ : ℕ := ⌊D ^ (1 / 20 : ℝ)⌋₊
  have hD20_ge : 100 ≤ D ^ (1 / 20 : ℝ) := by
    have h1 : Real.exp 5 ≤ D ^ (1 / 20 : ℝ) := by
      calc Real.exp 5 = (Real.exp 100) ^ (1 / 20 : ℝ) := by
            rw [← Real.exp_mul]; norm_num
        _ ≤ D ^ (1 / 20 : ℝ) := Real.rpow_le_rpow (Real.exp_pos 100).le hD_exp100 (by norm_num)
    have h2 : (100 : ℝ) ≤ Real.exp 5 := by
      have he : (27 / 10 : ℝ) ≤ Real.exp 1 := by
        have := Real.exp_one_gt_d9; linarith
      calc (100 : ℝ) ≤ (27 / 10 : ℝ) ^ (5 : ℕ) := by norm_num
        _ ≤ (Real.exp 1) ^ (5 : ℕ) := pow_le_pow_left₀ (by norm_num) he 5
        _ = Real.exp 5 := by rw [← Real.exp_nat_mul]; norm_num
    linarith
  have hR₀_ge100 : 100 ≤ R₀ := Nat.le_floor hD20_ge
  have hR₀_ge1 : 1 ≤ R₀ := by omega
  have hR₀_le : (R₀ : ℝ) ≤ D ^ (1 / 20 : ℝ) := Nat.floor_le (by positivity)
  have hR₀_ge_half : D ^ (1 / 20 : ℝ) / 2 ≤ (R₀ : ℝ) := by
    have := Nat.lt_floor_add_one (D ^ (1 / 20 : ℝ)); linarith
  have hlogR₀_ge : Real.log D / 40 ≤ Real.log (R₀ : ℝ) := by
    have h1 : Real.log (D ^ (1 / 20 : ℝ) / 2) ≤ Real.log (R₀ : ℝ) :=
      Real.log_le_log (by positivity) hR₀_ge_half
    rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow hD_pos] at h1
    have hlog2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
    linarith
  set z₁ : ℝ := D ^ (11 / 10 : ℝ)
  set z : ℝ := D ^ (6 / 5 : ℝ)
  set Y : ℝ := D ^ (3 : ℕ)
  have hz₁_ge2 : 2 ≤ z₁ := by
    have h1 : (2 : ℝ) ≤ Real.exp 100 := by
      have := Real.add_one_le_exp (100 : ℝ); linarith
    calc (2 : ℝ) ≤ D := h1.trans hD_exp100
      _ = D ^ (1 : ℝ) := (Real.rpow_one D).symm
      _ ≤ z₁ := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hz_div_z₁ : z / z₁ = D ^ (1 / 10 : ℝ) := by
    dsimp only [z, z₁]
    rw [← Real.rpow_sub hD_pos]; norm_num
  have hz_ge : 2 * z₁ ≤ z := by
    have h1 : (2 : ℝ) ≤ D ^ (1 / 10 : ℝ) := by
      have h2 : Real.exp 10 ≤ D ^ (1 / 10 : ℝ) := by
        calc Real.exp 10 = (Real.exp 100) ^ (1 / 10 : ℝ) := by rw [← Real.exp_mul]; norm_num
          _ ≤ D ^ (1 / 10 : ℝ) := Real.rpow_le_rpow (Real.exp_pos 100).le hD_exp100 (by norm_num)
      have h3 : (2 : ℝ) ≤ Real.exp 10 := by
        have := Real.add_one_le_exp (10 : ℝ); linarith
      linarith
    rw [← le_div_iff₀ (by linarith : 0 < z₁), hz_div_z₁]
    exact h1
  have hY_ge_Y₀ : Y₀ ≤ Y := by
    have hD1 : 1 ≤ D := by
      have := Real.add_one_le_exp (100 : ℝ); linarith
    calc Y₀ ≤ D := hD_Y₀
      _ = D ^ (1 : ℕ) := (pow_one D).symm
      _ ≤ D ^ (3 : ℕ) := pow_le_pow_right₀ hD1 (by norm_num)
  have hY_ge_2z₁ : 2 * z₁ ≤ Y := by
    have h1 : D ^ (11 / 10 : ℝ) ≤ D ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith [Real.add_one_le_exp (100 : ℝ)]) (by norm_num)
    have h2 : (2 : ℝ) ≤ D := by have := Real.add_one_le_exp (100 : ℝ); linarith
    have hD2 : D ^ (2 : ℝ) = D ^ (2 : ℕ) := by norm_cast
    dsimp only [Y, z₁]
    rw [hD2] at h1
    nlinarith [sq_nonneg D]
  have hlog_z₁ : Real.log z₁ = (11 / 10 : ℝ) * Real.log D := by
    dsimp only [z₁]; rw [Real.log_rpow hD_pos]
  have hlog_zz₁ : Real.log (z / z₁) = (1 / 10 : ℝ) * Real.log D := by
    rw [hz_div_z₁, Real.log_rpow hD_pos]
  set M₀ : ℕ := ⌊z₁⌋₊
  set N : ℕ := ⌊Y * (Real.log Y) ^ 2⌋₊
  set U : ℝ := T + 1
  have hU_ge1 : 1 ≤ U := by dsimp only [U]; linarith
  have hU_le2T : U ≤ 2 * T := by dsimp only [U]; linarith
  have hIoc_eq : Finset.Ioc M₀ N = Finset.Icc (M₀ + 1) N := by
    ext n; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
  -- Define the Dirichlet polynomial F q χ r s
  let F : (q : ℕ) → DirichletCharacter ℂ q → ℕ → ℂ → ℂ := dirPoly z₁ z Y M₀ N
  -- Step 1: lower bound at every zero in S (q + 1) χ using H3 and harmonic_totient_lower
  have hF_lower : ∀ q ∈ Finset.range Q, ∀ χ ∈ primNonprinc (q + 1), ∀ ρ ∈ S (q + 1) χ,
      (1 / 4 : ℝ) * Real.log (R₀ : ℝ) ≤
        ((q + 1 : ℝ) / ((q + 1).totient : ℝ)) *
          ∑ r ∈ rset R₀ (q + 1),
            (1 / (r.totient : ℝ)) * ‖F (q + 1) χ r ρ‖ ^ 2 := by
    intro q hq χ hχ ρ hρ
    have hq_ne0 : q ≠ 0 := by
      intro h0; subst h0
      rw [primNonprinc_one] at hχ; exact Finset.notMem_empty χ hχ
    have hq2 : 2 ≤ q + 1 := by omega
    have hχ_ne : χ ≠ 1 := (mem_primNonprinc.mp hχ).1
    have hχ_prim : χ.IsPrimitive := (mem_primNonprinc.mp hχ).2
    have hρ_spec := hS_zero (q + 1) χ ρ hρ
    have hq_leQ : (q + 1 : ℝ) ≤ (Q : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hq)
    have hH3_each : ∀ r ∈ rset R₀ (q + 1),
        (1 / 4 : ℝ) ≤ ‖F (q + 1) χ r ρ‖ ^ 2 := by
      intro r hr
      dsimp only [rset] at hr
      rw [Finset.mem_filter, Finset.mem_Icc] at hr
      have hcond : (((q + 1 : ℕ) : ℝ) * (|ρ.im| + 2)) ^ (3 / 10 : ℝ) * (r : ℝ) ^ (3 / 5 : ℝ) *
          z ^ (1 / 2 : ℝ) ≤ Y ^ (7 / 20 : ℝ) := by
        have hqt_le : (((q + 1 : ℕ) : ℝ) * (|ρ.im| + 2)) ≤ 3 * D := by
          have h1 : (q + 1 : ℝ) ≤ (Q : ℝ) ^ 2 := by
            have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
            nlinarith
          have h2 : |ρ.im| + 2 ≤ 3 * T := by linarith [hρ_spec.2.2.2]
          dsimp only [D]
          push_cast
          nlinarith
        have hr_leD : (r : ℝ) ≤ D ^ (1 / 20 : ℝ) :=
          le_trans (by exact_mod_cast hr.1.2) hR₀_le
        have h3pow : (3 : ℝ) ^ (3 / 10 : ℝ) ≤ D ^ (12 / 100 : ℝ) := by
          calc (3 : ℝ) ^ (3 / 10 : ℝ)
              ≤ (3 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 3 := Real.rpow_one 3
            _ ≤ Real.exp 12 := by have := Real.add_one_le_exp (12 : ℝ); linarith
            _ = (Real.exp 100) ^ (12 / 100 : ℝ) := by rw [← Real.exp_mul]; norm_num
            _ ≤ D ^ (12 / 100 : ℝ) :=
                Real.rpow_le_rpow (Real.exp_pos 100).le hD_exp100 (by norm_num)
        calc (((q + 1 : ℕ) : ℝ) * (|ρ.im| + 2)) ^ (3 / 10 : ℝ) * (r : ℝ) ^ (3 / 5 : ℝ) *
                z ^ (1 / 2 : ℝ)
            ≤ (3 * D) ^ (3 / 10 : ℝ) * (D ^ (1 / 20 : ℝ)) ^ (3 / 5 : ℝ) *
                (D ^ (6 / 5 : ℝ)) ^ (1 / 2 : ℝ) := by
              gcongr
          _ = (3 : ℝ) ^ (3 / 10 : ℝ) *
                (D ^ (3 / 10 : ℝ) * D ^ ((1 / 20 : ℝ) * (3 / 5 : ℝ)) *
                  D ^ ((6 / 5 : ℝ) * (1 / 2 : ℝ))) := by
              rw [Real.mul_rpow (by norm_num) hD_pos.le,
                ← Real.rpow_mul hD_pos.le, ← Real.rpow_mul hD_pos.le]
              ring
          _ = (3 : ℝ) ^ (3 / 10 : ℝ) * D ^ (93 / 100 : ℝ) := by
              rw [← Real.rpow_add hD_pos, ← Real.rpow_add hD_pos]; norm_num
          _ ≤ D ^ (12 / 100 : ℝ) * D ^ (93 / 100 : ℝ) := by gcongr
          _ = D ^ (105 / 100 : ℝ) := by rw [← Real.rpow_add hD_pos]; norm_num
          _ = Y ^ (7 / 20 : ℝ) := by
              dsimp only [Y]
              rw [← Real.rpow_natCast, ← Real.rpow_mul hD_pos.le]; norm_num
      have hhalf := h3 (q + 1) r hq2 hr.1.1 hr.2.1 hr.2.2 χ hχ_prim hχ_ne ρ
        hρ_spec.1 (hσ_lo.trans hρ_spec.2.1) hρ_spec.2.2.1 z₁ z Y hz₁_ge2 hz_ge hY_ge_Y₀ hcond
      have hFeq : F (q + 1) χ r ρ =
          ∑ n ∈ Finset.Ioc M₀ N,
            (bvCoeff z₁ z n : ℂ) * (pseudoChar r n : ℂ) * χ (n : ZMod (q + 1)) *
              ((n : ℂ) ^ (-ρ)) * (Real.exp (-(n : ℝ) / Y) : ℂ) := by
        dsimp only [F, dirPoly]; rw [hIoc_eq]
        apply Finset.sum_congr rfl; intro n _; ring
      rw [hFeq]
      have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hhalf 2
      norm_num at hsq ⊢
      exact hsq
    have hharm := harmonic_totient_lower (q := q + 1) (R₀ := R₀) (by omega) hR₀_ge1
    calc (1 / 4 : ℝ) * Real.log (R₀ : ℝ)
        ≤ (1 / 4 : ℝ) * (((q + 1 : ℝ) / ((q + 1).totient : ℝ)) *
            ∑ r ∈ rset R₀ (q + 1), (1 / (r.totient : ℝ))) := by
          have : ((q + 1 : ℕ) : ℝ) = (q + 1 : ℝ) := by push_cast; rfl
          dsimp only [rset]; rw [← this]; gcongr
      _ = ((q + 1 : ℝ) / ((q + 1).totient : ℝ)) *
            ∑ r ∈ rset R₀ (q + 1), (1 / (r.totient : ℝ)) * (1 / 4 : ℝ) := by
          rw [← Finset.sum_mul]; ring
      _ ≤ ((q + 1 : ℝ) / ((q + 1).totient : ℝ)) *
            ∑ r ∈ rset R₀ (q + 1), (1 / (r.totient : ℝ)) * ‖F (q + 1) χ r ρ‖ ^ 2 := by
          gcongr with r hr
          exact hH3_each r hr
  -- Step 2: sum over ρ, χ, q and apply dirPoly_rect_le and innerDirSum_swap_integral
  have hT_r₀ : T + δ / 2 ≤ U := by dsimp only [U]; linarith
  have hrect_each : ∀ q ∈ Finset.range Q, ∀ χ ∈ primNonprinc (q + 1), ∀ r ∈ rset R₀ (q + 1),
      ∑ ρ ∈ S (q + 1) χ, ‖F (q + 1) χ r ρ‖ ^ 2 ≤
        (4 / (Real.pi * δ ^ 2)) *
          ∫ u in (σ - δ / 2)..(1 + δ / 2),
            ∫ t in (-U)..U, ‖F (q + 1) χ r ((u : ℂ) + Complex.I * (t : ℂ))‖ ^ 2 :=
    fun q _ χ _ r _ =>
      dirPoly_rect_le hT hδ_pos (by dsimp only [δ]; ring) hT_r₀
        (fun ρ hρ => ⟨(hS_zero (q + 1) χ ρ hρ).2.1, (hS_zero (q + 1) χ ρ hρ).2.2.1,
          (hS_zero (q + 1) χ ρ hρ).2.2.2⟩)
        (hS_sep (q + 1) χ)
  have hswap := innerDirSum_swap_integral z₁ z Y U σ δ Q R₀ M₀ N
  have hQRU_le : (Q : ℝ) ^ 2 * (R₀ : ℝ) ^ 2 * U ≤ 2 * z₁ := by
    have hR₀sq : (R₀ : ℝ) ^ 2 ≤ D ^ (1 / 10 : ℝ) := by
      calc (R₀ : ℝ) ^ 2 ≤ (D ^ (1 / 20 : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg R₀) hR₀_le 2
        _ = D ^ (1 / 10 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hD_pos.le]; norm_num
    calc (Q : ℝ) ^ 2 * (R₀ : ℝ) ^ 2 * U
        ≤ (Q : ℝ) ^ 2 * D ^ (1 / 10 : ℝ) * (2 * T) := by gcongr
      _ = 2 * (D ^ (1 : ℝ) * D ^ (1 / 10 : ℝ)) := by
          rw [Real.rpow_one]; dsimp only [D]; ring
      _ = 2 * z₁ := by
          rw [← Real.rpow_add hD_pos]; dsimp only [z₁]; norm_num
  have hint_inner : ∫ u in (σ - δ / 2)..(1 + δ / 2), innerDirSum z₁ z Y U Q R₀ M₀ N u ≤
      C₄ * (1 / (2 * Real.log z₁)) * (C₂ / Real.log (z / z₁)) * (5 / δ) * Y ^ (3 * δ) :=
    integral_innerDirSum_le hC₂ hC₄ hz₁_ge2 hz_ge hY_ge_2z₁ (by linarith) hδ_pos hδ_hi
      (by dsimp only [δ]; ring) hQRU_le (h2 z₁ z hz₁_ge2 hz_ge)
      (fun u => innerDirSum_le_of_H4 h4 hQ hR₀_ge1 hU_ge1 u)
  -- Step 5: assemble the full inequality and cancel (δ * log D)^3 >= 1
  have hfull :
      (1 / 4 : ℝ) * Real.log (R₀ : ℝ) *
        (∑ q ∈ Finset.range Q, ∑ χ ∈ primNonprinc (q + 1), ((S (q + 1) χ).card : ℝ)) ≤
      (4 / (Real.pi * δ ^ 2)) *
        (C₄ * (1 / (2 * Real.log z₁)) * (C₂ / Real.log (z / z₁)) * (5 / δ) * Y ^ (3 * δ)) := by
    have hstepA :
        (1 / 4 : ℝ) * Real.log (R₀ : ℝ) *
          (∑ q ∈ Finset.range Q, ∑ χ ∈ primNonprinc (q + 1), ((S (q + 1) χ).card : ℝ)) =
        ∑ q ∈ Finset.range Q, ∑ χ ∈ primNonprinc (q + 1),
          ∑ _ρ ∈ S (q + 1) χ, ((1 / 4 : ℝ) * Real.log (R₀ : ℝ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro q _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro χ _
      rw [Finset.sum_const, nsmul_eq_mul]; ring
    have hstepB :
        ∑ q ∈ Finset.range Q, ∑ χ ∈ primNonprinc (q + 1),
          ∑ _ρ ∈ S (q + 1) χ, ((1 / 4 : ℝ) * Real.log (R₀ : ℝ)) ≤
        ∑ q ∈ Finset.range Q, ∑ χ ∈ primNonprinc (q + 1), ∑ ρ ∈ S (q + 1) χ,
          (((q + 1 : ℝ) / ((q + 1).totient : ℝ)) *
            ∑ r ∈ rset R₀ (q + 1), (1 / (r.totient : ℝ)) * ‖F (q + 1) χ r ρ‖ ^ 2) := by
      apply Finset.sum_le_sum; intro q hq
      apply Finset.sum_le_sum; intro χ hχ
      apply Finset.sum_le_sum; intro ρ hρ
      exact hF_lower q hq χ hχ ρ hρ
    have hstepC :
        ∑ q ∈ Finset.range Q, ∑ χ ∈ primNonprinc (q + 1), ∑ ρ ∈ S (q + 1) χ,
          (((q + 1 : ℝ) / ((q + 1).totient : ℝ)) *
            ∑ r ∈ rset R₀ (q + 1), (1 / (r.totient : ℝ)) * ‖F (q + 1) χ r ρ‖ ^ 2) =
        ∑ q ∈ Finset.range Q, ((q + 1 : ℝ) / ((q + 1).totient : ℝ)) *
          ∑ χ ∈ primNonprinc (q + 1), ∑ r ∈ rset R₀ (q + 1),
            (1 / (r.totient : ℝ)) * ∑ ρ ∈ S (q + 1) χ, ‖F (q + 1) χ r ρ‖ ^ 2 := by
      apply Finset.sum_congr rfl; intro q _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro χ _
      rw [← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro r _
      rw [← Finset.mul_sum]
    have hstepD :
        ∑ q ∈ Finset.range Q, ((q + 1 : ℝ) / ((q + 1).totient : ℝ)) *
          ∑ χ ∈ primNonprinc (q + 1), ∑ r ∈ rset R₀ (q + 1),
            (1 / (r.totient : ℝ)) * ∑ ρ ∈ S (q + 1) χ, ‖F (q + 1) χ r ρ‖ ^ 2 ≤
        ∑ q ∈ Finset.range Q, ((q + 1 : ℝ) / ((q + 1).totient : ℝ)) *
          ∑ χ ∈ primNonprinc (q + 1), ∑ r ∈ rset R₀ (q + 1),
            (1 / (r.totient : ℝ)) * ((4 / (Real.pi * δ ^ 2)) *
              ∫ u in (σ - δ / 2)..(1 + δ / 2),
                ∫ t in (-U)..U, ‖F (q + 1) χ r ((u : ℂ) + Complex.I * (t : ℂ))‖ ^ 2) := by
      apply Finset.sum_le_sum; intro q hq
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum; intro χ hχ
      apply Finset.sum_le_sum; intro r hr
      exact mul_le_mul_of_nonneg_left (hrect_each q hq χ hχ r hr) (by positivity)
    have hstepE :
        ∑ q ∈ Finset.range Q, ((q + 1 : ℝ) / ((q + 1).totient : ℝ)) *
          ∑ χ ∈ primNonprinc (q + 1), ∑ r ∈ rset R₀ (q + 1),
            (1 / (r.totient : ℝ)) * ((4 / (Real.pi * δ ^ 2)) *
              ∫ u in (σ - δ / 2)..(1 + δ / 2),
                ∫ t in (-U)..U, ‖F (q + 1) χ r ((u : ℂ) + Complex.I * (t : ℂ))‖ ^ 2) =
        (4 / (Real.pi * δ ^ 2)) * ∫ u in (σ - δ / 2)..(1 + δ / 2), innerDirSum z₁ z Y U Q R₀ M₀ N u := by
      rw [← hswap, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro q _
      rw [← mul_assoc, mul_comm (4 / (Real.pi * δ ^ 2)), mul_assoc]
      congr 1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro χ _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro r _
      dsimp only [F]; ring
    exact ((le_of_eq hstepA).trans
      (((hstepB.trans_eq hstepC).trans hstepD).trans_eq hstepE)).trans
      (mul_le_mul_of_nonneg_left hint_inner (by positivity))
  have hY_pow : Y ^ (3 * δ) = D ^ (9 * δ) := by
    dsimp only [Y]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hD_pos.le]
    congr 1; norm_cast; ring
  have hcard_nn : 0 ≤ ∑ q ∈ Finset.range Q, ∑ χ ∈ primNonprinc (q + 1), ((S (q + 1) χ).card : ℝ) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  rw [hY_pow, hlog_z₁, hlog_zz₁] at hfull
  exact well_spaced_algebra_finish hC₂ hC₄ hD_pos hlogD_pos hδ_pos hδ_lo hlogR₀_ge hcard_nn hfull

end Helpers

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos5_erdos_5_variants_merikoski_bounded_gaps_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 h3 h4
  obtain ⟨C₁, hC₁, h1'⟩ := h1
  obtain ⟨C₂, hC₂, h2'⟩ := h2
  obtain ⟨Y₀, hY₀, h3'⟩ := h3
  obtain ⟨C₄, hC₄, h4'⟩ := h4
  set D₀ : ℝ := max (Real.exp 100) Y₀
  have hD₀_ge : Real.exp 100 ≤ D₀ := le_max_left _ _
  have hD₀_pos : 0 < D₀ := (Real.exp_pos 100).trans_le hD₀_ge
  set C_core : ℝ := 2400000 * C₁ * C₂ * C₄
  have hC_core_pos : 0 < C_core := by positivity
  set C_small : ℝ := 6 * C₁ * D₀ * Real.log (4 * D₀)
  set C_low : ℝ := 120 * C₁
  set C_top : ℝ := C_core * Real.exp 12
  set C : ℝ := max (max C_small C_low) (max C_core C_top)
  have hC_pos : 0 < C := by
    calc (0 : ℝ) < C_core := hC_core_pos
      _ ≤ max C_core C_top := le_max_left _ _
      _ ≤ C := le_max_right _ _
  -- Helper for the core regime D >= D0, 9/10 <= σ <= 1 - 1 / log D
  have hcore : ∀ (Q : ℕ) (σ T : ℝ), 1 ≤ Q → 1 ≤ T → D₀ ≤ (Q : ℝ) ^ 2 * T →
      (9 / 10 : ℝ) ≤ σ → σ ≤ 1 - 1 / Real.log ((Q : ℝ) ^ 2 * T) →
      ∀ Z : (q : ℕ) → [NeZero q] → DirichletCharacter ℂ q → Finset ℂ,
        (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), ∀ ρ ∈ Z q χ,
          DirichletCharacter.LFunction χ ρ = 0 ∧ σ ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| ≤ T) →
        ∑ q ∈ Finset.range Q,
          ∑ χ ∈ primNonprinc (q + 1),
            ∑ ρ ∈ Z (q + 1) χ, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) ≤
          C_core * (((Q : ℝ) ^ 2 * T) ^ (12 * (1 - σ))) := by
    intro Q σ T hQ hT hD_ge hσ_lo hσ_hi Z hZ
    set D : ℝ := (Q : ℝ) ^ 2 * T
    have hD_exp100 : Real.exp 100 ≤ D := hD₀_ge.trans hD_ge
    have hD_pos : 0 < D := (Real.exp_pos 100).trans_le hD_exp100
    have hlogD_ge : 100 ≤ Real.log D := by
      calc (100 : ℝ) = Real.log (Real.exp 100) := (Real.log_exp 100).symm
        _ ≤ Real.log D := Real.log_le_log (Real.exp_pos 100) hD_exp100
    have hlogD_pos : 0 < Real.log D := by linarith
    set δ : ℝ := 1 - σ
    have hδ_lo : 1 / Real.log D ≤ δ := by dsimp only [δ]; linarith
    have hδ_pos : 0 < δ := (by positivity : 0 < 1 / Real.log D).trans_le hδ_lo
    have hδ_hi : δ ≤ 1 / 10 := by dsimp only [δ]; linarith
    -- For each q in range Q and χ in primNonprinc (q+1), pick even/odd well-spaced subsets
    have hpart : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
        ∃ (S₀ S₁ : Finset ℂ),
          S₀ ⊆ Z q χ ∧ S₁ ⊆ Z q χ ∧
          (∀ ρ₁ ∈ S₀, ∀ ρ₂ ∈ S₀, ρ₁ ≠ ρ₂ → δ ≤ ‖ρ₁ - ρ₂‖) ∧
          (∀ ρ₁ ∈ S₁, ∀ ρ₂ ∈ S₁, ρ₁ ≠ ρ₂ → δ ≤ ‖ρ₁ - ρ₂‖) ∧
          ((2 ≤ q ∧ χ.IsPrimitive ∧ χ ≠ 1) →
            ∑ ρ ∈ Z q χ, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) ≤
              C₁ * (1 + δ * Real.log ((q : ℝ) * (T + 2))) * ((S₀.card : ℝ) + (S₁.card : ℝ))) := by
      intro q _ χ
      by_cases hcond : 2 ≤ q ∧ χ.IsPrimitive ∧ χ ≠ 1
      · obtain ⟨S₀, S₁, hsub0, hsub1, hsep0, hsep1, hbd⟩ :=
          well_spaced_partition hC₁ h1' hcond.1 hδ_pos (by linarith) χ hcond.2.1 hcond.2.2
            (Z q χ) (fun ρ hρ => by
              have hz := hZ q χ ρ hρ
              exact ⟨hz.1, by dsimp only [δ]; linarith [hz.2.1], hz.2.2.1, hz.2.2.2⟩)
        exact ⟨S₀, S₁, hsub0, hsub1, hsep0, hsep1, fun _ => hbd⟩
      · exact ⟨∅, ∅, Finset.empty_subset _, Finset.empty_subset _,
          fun _ h => absurd h (Finset.notMem_empty _),
          fun _ h => absurd h (Finset.notMem_empty _),
          fun hc => absurd hc hcond⟩
    choose S₀ S₁ hsub0 hsub1 hsep0 hsep1 hbd using hpart
    have hws0 := well_spaced_card_bound hC₂ hC₄ hY₀ h2' h3' h4' hQ hT hD_ge hσ_lo hσ_hi S₀
      (fun q _ χ ρ hρ => hZ q χ ρ (hsub0 q χ hρ))
      (fun q _ χ => hsep0 q χ)
    have hws1 := well_spaced_card_bound hC₂ hC₄ hY₀ h2' h3' h4' hQ hT hD_ge hσ_lo hσ_hi S₁
      (fun q _ χ ρ hρ => hZ q χ ρ (hsub1 q χ hρ))
      (fun q _ χ => hsep1 q χ)
    have hbox_le : ∀ q ∈ Finset.range Q,
        1 + δ * Real.log (((q + 1 : ℕ) : ℝ) * (T + 2)) ≤ 3 * D ^ δ := by
      intro q hq
      have hq_leQ : ((q + 1 : ℕ) : ℝ) ≤ (Q : ℝ) :=
        by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hq)
      have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
      have hq_le_Q2 : ((q + 1 : ℕ) : ℝ) ≤ (Q : ℝ) ^ 2 := by nlinarith
      have hqt_le : ((q + 1 : ℕ) : ℝ) * (T + 2) ≤ 3 * D := by
        dsimp only [D]; nlinarith
      have hlog3D : Real.log (3 * D) ≤ 2 * Real.log D := by
        rw [Real.log_mul (by norm_num) hD_pos.ne']
        have hlog3 : Real.log 3 ≤ 2 := by
          have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3); linarith
        linarith
      have h1_le : 1 ≤ δ * Real.log D := by
        rw [one_div, inv_le_iff_one_le_mul₀' hlogD_pos] at hδ_lo; linarith
      have hexp_le : δ * Real.log D ≤ D ^ δ := by
        rw [Real.rpow_def_of_pos hD_pos]
        have := Real.add_one_le_exp (Real.log D * δ)
        linarith
      calc 1 + δ * Real.log (((q + 1 : ℕ) : ℝ) * (T + 2))
          ≤ 1 + δ * Real.log (3 * D) := by gcongr
        _ ≤ 1 + δ * (2 * Real.log D) := by gcongr
        _ ≤ 3 * (δ * Real.log D) := by linarith
        _ ≤ 3 * D ^ δ := by gcongr
    have hD_ge1 : 1 ≤ D := by have := Real.add_one_le_exp (100 : ℝ); linarith
    calc ∑ q ∈ Finset.range Q, ∑ χ ∈ primNonprinc (q + 1),
            ∑ ρ ∈ Z (q + 1) χ, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ)
        ≤ ∑ q ∈ Finset.range Q, ∑ χ ∈ primNonprinc (q + 1),
            (C₁ * (3 * D ^ δ)) * (((S₀ (q + 1) χ).card : ℝ) + ((S₁ (q + 1) χ).card : ℝ)) := by
          apply Finset.sum_le_sum; intro q hq
          apply Finset.sum_le_sum; intro χ hχ
          have hq_ne0 : q ≠ 0 := by
            intro h0; subst h0
            rw [primNonprinc_one] at hχ; exact Finset.notMem_empty χ hχ
          have hcond : 2 ≤ q + 1 ∧ χ.IsPrimitive ∧ χ ≠ 1 :=
            ⟨by omega, (mem_primNonprinc.mp hχ).2, (mem_primNonprinc.mp hχ).1⟩
          refine (hbd (q + 1) χ hcond).trans ?_
          gcongr
          exact hbox_le q hq
      _ = (3 * C₁ * D ^ δ) *
            ((∑ q ∈ Finset.range Q, ∑ χ ∈ primNonprinc (q + 1), ((S₀ (q + 1) χ).card : ℝ)) +
             (∑ q ∈ Finset.range Q, ∑ χ ∈ primNonprinc (q + 1), ((S₁ (q + 1) χ).card : ℝ))) := by
          rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro q _
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro χ _; ring
      _ ≤ (3 * C₁ * D ^ δ) * ((400000 * C₂ * C₄) * D ^ (9 * δ) + (400000 * C₂ * C₄) * D ^ (9 * δ)) := by
          gcongr
      _ = C_core * (D ^ δ * D ^ (9 * δ)) := by
          dsimp only [C_core]; ring
      _ = C_core * D ^ (10 * δ) := by
          rw [← Real.rpow_add hD_pos]; ring_nf
      _ ≤ C_core * D ^ (12 * δ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hD_ge1 (by linarith)) hC_core_pos.le
  refine ⟨C, hC_pos, fun Q σ T hQ hσ1 hσ2 hT Z hZ => ?_⟩
  -- Rewrite Finset.erase/filter to primNonprinc
  have hrew_goal :
      ∑ q ∈ Finset.range Q,
        ∑ χ ∈ (Finset.univ.filter (fun χ : DirichletCharacter ℂ (q + 1) => χ.IsPrimitive)).erase 1,
          ∑ ρ ∈ Z (q + 1) χ, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) =
      ∑ q ∈ Finset.range Q,
        ∑ χ ∈ primNonprinc (q + 1),
          ∑ ρ ∈ Z (q + 1) χ, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) := by
    apply Finset.sum_congr rfl; intro q _
    rw [primNonprinc_eq_any]
  rw [hrew_goal]
  set D : ℝ := (Q : ℝ) ^ 2 * T
  have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
  have hD_ge1 : 1 ≤ D := by dsimp only [D]; nlinarith
  have hD_pos : 0 < D := by linarith
  have hD_pow_ge1 : 1 ≤ D ^ (12 * (1 - σ)) :=
    Real.one_le_rpow hD_ge1 (by linarith)
  -- Helper global bound from H1
  have hglobal :
      ∑ q ∈ Finset.range Q, ∑ χ ∈ primNonprinc (q + 1),
        ∑ ρ ∈ Z (q + 1) χ, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) ≤
      6 * C₁ * D * Real.log (4 * D) := by
    calc ∑ q ∈ Finset.range Q, ∑ χ ∈ primNonprinc (q + 1),
            ∑ ρ ∈ Z (q + 1) χ, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ)
        ≤ ∑ q ∈ Finset.range Q, ∑ _χ ∈ primNonprinc (q + 1),
            (6 * C₁ * T * Real.log (4 * D)) := by
          apply Finset.sum_le_sum; intro q hq
          apply Finset.sum_le_sum; intro χ hχ
          have hq_ne0 : q ≠ 0 := by
            intro h0; subst h0
            rw [primNonprinc_one] at hχ; exact Finset.notMem_empty χ hχ
          have hq2 : 2 ≤ q + 1 := by omega
          have hχ_ne : χ ≠ 1 := (mem_primNonprinc.mp hχ).1
          have hχ_prim : χ.IsPrimitive := (mem_primNonprinc.mp hχ).2
          have hq_le : ((q + 1 : ℕ) : ℝ) ≤ (Q : ℝ) :=
            by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hq)
          have hq_le_Q2 : ((q + 1 : ℕ) : ℝ) ≤ (Q : ℝ) ^ 2 := by nlinarith
          have h4_le : 4 * ((q + 1 : ℕ) : ℝ) * T ≤ 4 * D := by
            dsimp only [D]; nlinarith
          have h1 := global_zero_count_of_H1 hC₁ h1' hq2 hT χ hχ_prim hχ_ne (Z (q + 1) χ)
            (fun ρ hρ => by
              have hz := hZ (q + 1) χ ρ hρ
              exact ⟨hz.1, hσ1.trans hz.2.1, hz.2.2.1, hz.2.2.2⟩)
          refine h1.trans ?_
          gcongr
      _ = (∑ q ∈ Finset.range Q, ((primNonprinc (q + 1)).card : ℝ)) *
            (6 * C₁ * T * Real.log (4 * D)) := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl; intro q _
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Q : ℝ) ^ 2 * (6 * C₁ * T * Real.log (4 * D)) := by
          have hcard : ∑ q ∈ Finset.range Q, ((primNonprinc (q + 1)).card : ℝ) ≤ (Q : ℝ) ^ 2 := by
            calc ∑ q ∈ Finset.range Q, ((primNonprinc (q + 1)).card : ℝ)
                ≤ ∑ _q ∈ Finset.range Q, (Q : ℝ) := by
                  apply Finset.sum_le_sum; intro q hq
                  exact_mod_cast (card_primNonprinc_le (q + 1)).trans
                    (Nat.succ_le_of_lt (Finset.mem_range.mp hq))
              _ = (Q : ℝ) ^ 2 := by
                  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, sq]
          have hnn : 0 ≤ 6 * C₁ * T * Real.log (4 * D) :=
            mul_nonneg (by positivity) (Real.log_nonneg (by linarith))
          exact mul_le_mul_of_nonneg_right hcard hnn
      _ = 6 * C₁ * D * Real.log (4 * D) := by dsimp only [D]; ring
  -- Dispatch the 4 regimes
  by_cases hD_small : D ≤ D₀
  · have hlog_le : Real.log (4 * D) ≤ Real.log (4 * D₀) :=
      Real.log_le_log (by positivity) (by linarith)
    have hlog4D_nn : 0 ≤ Real.log (4 * D) := Real.log_nonneg (by linarith)
    have hlog_nn : 0 ≤ Real.log (4 * D₀) :=
      Real.log_nonneg (by have := Real.add_one_le_exp (100 : ℝ); linarith)
    have hCs : C_small ≤ C := (le_max_left _ _).trans (le_max_left _ _)
    calc ∑ q ∈ Finset.range Q, ∑ χ ∈ primNonprinc (q + 1),
            ∑ ρ ∈ Z (q + 1) χ, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ)
        ≤ 6 * C₁ * D * Real.log (4 * D) := hglobal
      _ ≤ 6 * C₁ * D₀ * Real.log (4 * D₀) :=
          mul_le_mul (by gcongr) hlog_le hlog4D_nn (by positivity)
      _ = C_small * 1 := by dsimp only [C_small]; ring
      _ ≤ C * D ^ (12 * (1 - σ)) :=
          mul_le_mul hCs hD_pow_ge1 (by norm_num) hC_pos.le
  · push Not at hD_small
    by_cases hσ_low : σ ≤ 9 / 10
    · have hexp_ge : (6 / 5 : ℝ) ≤ 12 * (1 - σ) := by linarith
      have hlog_bd : Real.log (4 * D) ≤ 20 * D ^ (1 / 5 : ℝ) := by
        have h1 : Real.log (4 * D) = 5 * Real.log ((4 * D) ^ (1 / 5 : ℝ)) := by
          rw [Real.log_rpow (by positivity)]; ring
        have h2 : Real.log ((4 * D) ^ (1 / 5 : ℝ)) ≤ (4 * D) ^ (1 / 5 : ℝ) := by
          have := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (by positivity : 0 < 4 * D) (1 / 5 : ℝ))
          linarith
        have h3 : (4 * D) ^ (1 / 5 : ℝ) ≤ 4 * D ^ (1 / 5 : ℝ) := by
          rw [Real.mul_rpow (by norm_num) hD_pos.le]
          have h4 : (4 : ℝ) ^ (1 / 5 : ℝ) ≤ 4 := by
            calc (4 : ℝ) ^ (1 / 5 : ℝ) ≤ (4 : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
              _ = 4 := Real.rpow_one 4
          gcongr
        linarith
      have hCl : C_low ≤ C := (le_max_right _ _).trans (le_max_left _ _)
      calc ∑ q ∈ Finset.range Q, ∑ χ ∈ primNonprinc (q + 1),
              ∑ ρ ∈ Z (q + 1) χ, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ)
          ≤ 6 * C₁ * D * Real.log (4 * D) := hglobal
        _ ≤ 6 * C₁ * D * (20 * D ^ (1 / 5 : ℝ)) := by gcongr
        _ = C_low * (D ^ (1 : ℝ) * D ^ (1 / 5 : ℝ)) := by
            rw [Real.rpow_one]; dsimp only [C_low]; ring
        _ = C_low * D ^ (6 / 5 : ℝ) := by rw [← Real.rpow_add hD_pos]; norm_num
        _ ≤ C * D ^ (12 * (1 - σ)) := by
            apply mul_le_mul hCl (Real.rpow_le_rpow_of_exponent_le hD_ge1 hexp_ge)
              (Real.rpow_nonneg hD_pos.le _) hC_pos.le
    · push Not at hσ_low
      by_cases hσ_mid : σ ≤ 1 - 1 / Real.log D
      · have hCc : C_core ≤ C := (le_max_left _ _).trans (le_max_right _ _)
        exact (hcore Q σ T hQ hT hD_small.le hσ_low.le hσ_mid Z hZ).trans
          (mul_le_mul_of_nonneg_right hCc (Real.rpow_nonneg hD_pos.le _))
      · push Not at hσ_mid
        set σ' : ℝ := 1 - 1 / Real.log D
        have hlogD_ge : 100 ≤ Real.log D := by
          calc (100 : ℝ) = Real.log (Real.exp 100) := (Real.log_exp 100).symm
            _ ≤ Real.log D := Real.log_le_log (Real.exp_pos 100) (hD₀_ge.trans hD_small.le)
        have hlogD_pos : 0 < Real.log D := by linarith
        have hσ'_lo : (9 / 10 : ℝ) ≤ σ' := by
          dsimp only [σ']
          have : 1 / Real.log D ≤ 1 / 10 := by
            rw [div_le_div_iff₀ hlogD_pos (by norm_num)]; linarith
          linarith
        have hZ' : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), ∀ ρ ∈ Z q χ,
            DirichletCharacter.LFunction χ ρ = 0 ∧ σ' ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| ≤ T :=
          fun q _ χ ρ hρ =>
            ⟨(hZ q χ ρ hρ).1, hσ_mid.le.trans (hZ q χ ρ hρ).2.1,
              (hZ q χ ρ hρ).2.2.1, (hZ q χ ρ hρ).2.2.2⟩
        have h1 := hcore Q σ' T hQ hT hD_small.le hσ'_lo le_rfl Z hZ'
        have heval : D ^ (12 * (1 - σ')) = Real.exp 12 := by
          rw [Real.rpow_def_of_pos hD_pos]
          congr 1
          dsimp only [σ']
          field_simp [hlogD_pos.ne']
          ring
        rw [heval] at h1
        have hCt : C_top ≤ C := (le_max_right _ _).trans (le_max_right _ _)
        calc ∑ q ∈ Finset.range Q, ∑ χ ∈ primNonprinc (q + 1),
                ∑ ρ ∈ Z (q + 1) χ, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ)
            ≤ C_top * 1 := by dsimp only [C_top]; linarith
          _ ≤ C * D ^ (12 * (1 - σ)) :=
              mul_le_mul hCt hD_pow_ge1 (by norm_num) hC_pos.le

end OMA.R_Erdos5_erdos_5_variants_merikoski_bounded_gaps_R1_H1_R1_H1_R1_H1_R1_H2_R1
