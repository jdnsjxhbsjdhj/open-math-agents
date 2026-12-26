import OMAReductions.R_Green23_green_23_R3

-- Reduction Green23.green_23.R3.H2.R1 of step Green23.green_23.R3.H2
-- Credit: @justinehler

/-
Reduction of `Green23.green_23.R3.H2` (Green's Open Problem 23 for `k ≥ 3` colours)
following Frantzikinakis, Klurman, and Moreira, Partition regularity of Pythagorean pairs
(Forum of Mathematics, Pi 13, 2025, e5; arXiv:2309.10636).

In this file we prove unconditionally:
1. Explicit multiplicative Folner boxes `multBox M` built from prime powers `p^e` (`p < M`, `e < M`),
   unique-factorization injectivity, exact cardinality `M ^ |primesLT M|`, and the explicit
   multiplicative Folner boundary bound `O(Ω(r) / M) → 0`.
2. Infinite pigeonhole over `Fin k` extracting from any `k`-colouring (`3 ≤ k`) a monochromatic
   subset `A : ℕ → Bool` with uniform positive density `1 / k` along a multiplicative Folner
   sequence `Φ` of nonempty positive finite sets.
3. Borel measurability of the aperiodic class `Aper` and Archimedean class `Arch` in the product
   sigma-algebra on `ℕ → ℂ`, dominated convergence lifting pointwise aperiodic vanishing (`H2`)
   to `L^1(σ)` vanishing averaged over any finite nonempty set `S` of positive moduli, three-way
   Bochner integral decomposition, discrete positivity extraction, and Pythagorean pair assembly.

The four self-contained hypotheses decompose Frantzikinakis-Klurman-Moreira (2025) cleanly:
- `H1`: Multiplicative Furstenberg-Bochner correspondence for sets of positive multiplicative
  density along a multiplicative Folner sequence.
- `H2`: Pointwise aperiodic vanishing of tent-weighted Type-I Pythagorean correlations along
  `(Q * m + 1, Q * n)` near the Pell ray `m / n = 1 + sqrt 2`.
- `H3`: Non-Archimedean pretentious vanishing after averaging over a finite nonempty set `S`
  of positive moduli (averaging over `S` avoids the fixed-modulus obstruction for functions
  such as `(-1)^(v_p n)` that are pretentious to `1` but non-Archimedean).
- `H4`: Uniform Archimedean positivity near the Pell ray `m / n = 1 + sqrt 2`.
-/

open MeasureTheory Filter
open scoped BigOperators Topology

namespace OMA.R_Green23_green_23_R3_H2_R1

/- ### Part I: Explicit Multiplicative Folner Boxes and Colouring Pigeonhole -/

private def primesLT (M : ℕ) : Finset ℕ :=
  (Finset.range M).filter Nat.Prime

private noncomputable def evalExp (M : ℕ) (e : primesLT M → Fin M) : ℕ :=
  ∏ p : primesLT M, p.1 ^ (e p).val

private noncomputable def multBox (M : ℕ) : Finset ℕ :=
  Finset.univ.image (evalExp M)

private lemma evalExp_pos (M : ℕ) (e : primesLT M → Fin M) : 0 < evalExp M e := by
  unfold evalExp
  refine Finset.prod_pos (fun p _ => ?_)
  have hp : p.1.Prime := (Finset.mem_filter.mp p.2).2
  exact pow_pos hp.pos _

private lemma multBox_pos (M : ℕ) {n : ℕ} (hn : n ∈ multBox M) : 0 < n := by
  unfold multBox at hn
  obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hn
  exact evalExp_pos M e

private lemma multBox_nonempty {M : ℕ} (hM : 1 ≤ M) : (multBox M).Nonempty := by
  refine ⟨evalExp M (fun _ => ⟨0, hM⟩), ?_⟩
  unfold multBox
  exact Finset.mem_image_of_mem _ (Finset.mem_univ _)

private lemma factorization_evalExp (M : ℕ) (e : primesLT M → Fin M) (q : ℕ) :
    (evalExp M e).factorization q =
      if hq : q ∈ primesLT M then (e ⟨q, hq⟩).val else 0 := by
  unfold evalExp
  have hne : ∀ p ∈ (Finset.univ : Finset (primesLT M)), p.1 ^ (e p).val ≠ 0 := by
    intro p _
    have hp : p.1.Prime := (Finset.mem_filter.mp p.2).2
    exact (pow_pos hp.pos _).ne'
  rw [Nat.factorization_prod hne]
  simp only [Finsupp.finsetSum_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  by_cases hq : q ∈ primesLT M
  · rw [dif_pos hq]
    rw [Finset.sum_eq_single (⟨q, hq⟩ : primesLT M)]
    · have hp : q.Prime := (Finset.mem_filter.mp hq).2
      rw [hp.factorization, Finsupp.single_eq_same, mul_one]
    · intro p _ hpne
      have hp : p.1.Prime := (Finset.mem_filter.mp p.2).2
      have hne_val : p.1 ≠ q := fun h => hpne (Subtype.ext h)
      rw [hp.factorization, Finsupp.single_eq_of_ne hne_val.symm, mul_zero]
    · intro habs
      exact absurd (Finset.mem_univ _) habs
  · rw [dif_neg hq]
    refine Finset.sum_eq_zero (fun p _ => ?_)
    have hp : p.1.Prime := (Finset.mem_filter.mp p.2).2
    have hne_val : p.1 ≠ q := fun h => hq (h ▸ p.2)
    rw [hp.factorization, Finsupp.single_eq_of_ne hne_val.symm, mul_zero]

private lemma evalExp_injective (M : ℕ) : Function.Injective (evalExp M) := by
  intro e₁ e₂ heq
  funext p
  have hfac := congrArg (fun n : ℕ => n.factorization p.1) heq
  rw [factorization_evalExp, factorization_evalExp, dif_pos p.2, dif_pos p.2] at hfac
  exact Fin.ext hfac

private lemma card_multBox (M : ℕ) : (multBox M).card = M ^ (primesLT M).card := by
  unfold multBox
  rw [Finset.card_image_of_injective _ (evalExp_injective M)]
  simp

private lemma mul_mem_multBox_of_lt {M r : ℕ} (hr : 0 < r) (hM : r < M)
    (e : primesLT M → Fin M)
    (hw : ∀ p : primesLT M, (e p).val + r.factorization p.1 < M) :
    r * evalExp M e ∈ multBox M := by
  let e' : primesLT M → Fin M := fun p => ⟨(e p).val + r.factorization p.1, hw p⟩
  have heq : evalExp M e' = r * evalExp M e := by
    apply Nat.eq_of_factorization_eq (evalExp_pos M e').ne'
      (Nat.mul_pos hr (evalExp_pos M e)).ne'
    intro q
    rw [Nat.factorization_mul hr.ne' (evalExp_pos M e).ne', Finsupp.add_apply,
      factorization_evalExp, factorization_evalExp]
    by_cases hq : q ∈ primesLT M
    · rw [dif_pos hq, dif_pos hq]
      dsimp [e']
      omega
    · rw [dif_neg hq, dif_neg hq, add_zero]
      by_cases hqp : q.Prime
      · have hq_ge : M ≤ q := by
          by_contra hlt
          push Not at hlt
          exact hq (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hqp⟩)
        have hndvd : ¬ q ∣ r := fun hd => (not_le_of_gt (lt_of_lt_of_le hM hq_ge)) (Nat.le_of_dvd hr hd)
        exact (Nat.factorization_eq_zero_of_not_dvd hndvd).symm
      · exact (Nat.factorization_eq_zero_of_not_prime r hqp).symm
  rw [← heq]
  unfold multBox
  exact Finset.mem_image_of_mem _ (Finset.mem_univ e')

private lemma card_fin_ge_sub_le (M k : ℕ) :
    ((Finset.univ : Finset (Fin M)).filter (fun z : Fin M => M ≤ z.val + k)).card ≤ k := by
  calc
    ((Finset.univ : Finset (Fin M)).filter (fun z : Fin M => M ≤ z.val + k)).card ≤
        (Finset.range k).card := by
      refine Finset.card_le_card_of_injOn (fun z : Fin M => M - 1 - z.val) ?_ ?_
      · intro z hz
        have hzk : M ≤ z.val + k := (Finset.mem_filter.mp hz).2
        have hlt := z.isLt
        exact Finset.mem_range.mpr (by dsimp; omega)
      · intro z₁ _ z₂ _ heq
        dsimp at heq
        have h1 := z₁.isLt
        have h2 := z₂.isLt
        exact Fin.ext (by omega)
    _ = k := Finset.card_range k

private lemma card_bad_at_index (P : Finset ℕ) (M : ℕ) (p : P) (k : ℕ) :
    ((Finset.univ : Finset (P → Fin M)).filter
      (fun e => M ≤ (e p).val + k)).card ≤ k * M ^ (P.card - 1) := by
  let B : Finset (Fin M) := Finset.univ.filter (fun z : Fin M => M ≤ z.val + k)
  let C : P → Finset (Fin M) := fun q => if q = p then B else Finset.univ
  have hC : (Finset.univ.filter (fun e : P → Fin M => M ≤ (e p).val + k)) =
      Fintype.piFinset C := by
    ext e
    rw [Fintype.mem_piFinset]
    constructor
    · intro he q
      by_cases hqp : q = p
      · subst hqp
        simpa [C, B] using he
      · simp [C, hqp]
    · intro he
      have hp := he p
      simpa [C, B] using hp
  have hprod : (∏ q ∈ (Finset.univ : Finset P).erase p, (C q).card) =
      M ^ (P.card - 1) := by
    calc
      (∏ q ∈ (Finset.univ : Finset P).erase p, (C q).card) =
          ∏ _q ∈ (Finset.univ : Finset P).erase p, M := by
        refine Finset.prod_congr rfl (fun q hq => ?_)
        simp [C, (Finset.mem_erase.mp hq).1]
      _ = M ^ ((Finset.univ : Finset P).erase p).card := by simp
      _ = M ^ (P.card - 1) := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_univ, Fintype.card_coe]
  rw [hC, Fintype.card_piFinset,
    ← Finset.mul_prod_erase Finset.univ (fun q => (C q).card) (Finset.mem_univ p), hprod]
  have hB : B.card ≤ k := card_fin_ge_sub_le M k
  simpa [C] using Nat.mul_le_mul_right (M ^ (P.card - 1)) hB

private lemma card_bad_union_le (P : Finset ℕ) (M : ℕ) (w : ℕ → ℕ)
    (Bad : Finset (P → Fin M))
    (hsub : ∀ e ∈ Bad, ∃ p : P, M ≤ (e p).val + w p.1) :
    Bad.card ≤ (∑ p : P, w p.1) * M ^ (P.card - 1) := by
  let F : P → Finset (P → Fin M) := fun p => Finset.univ.filter (fun e => M ≤ (e p).val + w p.1)
  have hBad_sub : Bad ⊆ Finset.univ.biUnion F := by
    intro e he
    obtain ⟨p, hp⟩ := hsub e he
    exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ p, Finset.mem_filter.mpr ⟨Finset.mem_univ e, hp⟩⟩
  calc
    Bad.card ≤ (Finset.univ.biUnion F).card := Finset.card_le_card hBad_sub
    _ ≤ ∑ p : P, (F p).card := Finset.card_biUnion_le
    _ ≤ ∑ p : P, w p.1 * M ^ (P.card - 1) :=
      Finset.sum_le_sum (fun p _ => card_bad_at_index P M p (w p.1))
    _ = (∑ p : P, w p.1) * M ^ (P.card - 1) := by rw [Finset.sum_mul]

private lemma multBox_folner_bound {M r : ℕ} (hr : 0 < r) (hM : r < M) :
    (((multBox M).filter (fun n => r * n ∉ multBox M)).card : ℝ) / ((multBox M).card : ℝ) ≤
      ((∑ p ∈ r.factorization.support, r.factorization p : ℕ) : ℝ) / (M : ℝ) := by
  let Bad : Finset (primesLT M → Fin M) :=
    Finset.univ.filter (fun e => r * evalExp M e ∉ multBox M)
  have hfilt : (multBox M).filter (fun n => r * n ∉ multBox M) = Bad.image (evalExp M) := by
    ext n
    simp only [Finset.mem_filter, multBox, Finset.mem_image, Finset.mem_univ, true_and, Bad]
    constructor
    · rintro ⟨⟨e, rfl⟩, hnot⟩
      exact ⟨e, hnot, rfl⟩
    · rintro ⟨e, hnot, rfl⟩
      exact ⟨⟨e, rfl⟩, hnot⟩
  have hcard_eq : ((multBox M).filter (fun n => r * n ∉ multBox M)).card = Bad.card := by
    rw [hfilt, Finset.card_image_of_injective _ (evalExp_injective M)]
  have hbad_le : Bad.card ≤
      (∑ p : primesLT M, r.factorization p.1) * M ^ ((primesLT M).card - 1) := by
    refine card_bad_union_le (primesLT M) M (fun q => r.factorization q) Bad (fun e he => ?_)
    have hnot : r * evalExp M e ∉ multBox M := (Finset.mem_filter.mp he).2
    by_contra hno
    push Not at hno
    exact hnot (mul_mem_multBox_of_lt hr hM e hno)
  have hsum_le : (∑ p : primesLT M, r.factorization p.1) ≤
      ∑ p ∈ r.factorization.support, r.factorization p := by
    rw [Finset.univ_eq_attach, Finset.sum_attach (primesLT M) (fun p => r.factorization p)]
    have hsupp_sub : r.factorization.support ⊆ primesLT M := by
      intro p hp
      have hpos : 0 < r.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
      have hprime : p.Prime := Nat.prime_of_mem_primeFactors (by simpa using hp)
      have hdvd : p ∣ r := Nat.dvd_of_factorization_pos hpos.ne'
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ((Nat.le_of_dvd hr hdvd).trans_lt hM), hprime⟩
    have heq_sum : ∑ p ∈ primesLT M, r.factorization p =
        ∑ p ∈ r.factorization.support, r.factorization p := by
      symm
      refine Finset.sum_subset hsupp_sub (fun p _ hpnot => ?_)
      exact Finsupp.notMem_support_iff.mp hpnot
    exact heq_sum.le
  rw [hcard_eq, card_multBox]
  by_cases hc : (primesLT M).card = 0
  · have hsum0 : ∑ p : primesLT M, r.factorization p.1 = 0 := by
      have hempty : primesLT M = ∅ := Finset.card_eq_zero.mp hc
      have : IsEmpty (primesLT M) := ⟨fun p => by simp [hempty] at p; exact p.2⟩
      exact Finset.sum_eq_zero (fun p _ => (this.false p).elim)
    have hbad0 : Bad.card = 0 := by
      rw [hsum0, zero_mul] at hbad_le
      exact Nat.eq_zero_of_le_zero hbad_le
    rw [hbad0]
    simp only [Nat.cast_zero, zero_div]
    positivity
  · have hc_pos : 1 ≤ (primesLT M).card := Nat.one_le_iff_ne_zero.mpr hc
    have hM_pos : 0 < (M : ℝ) := by exact_mod_cast (lt_trans hr hM)
    have hpow_pos : 0 < (M : ℝ) ^ ((primesLT M).card - 1) := pow_pos hM_pos _
    have hpow_eq : (M : ℝ) ^ (primesLT M).card = (M : ℝ) ^ ((primesLT M).card - 1) * (M : ℝ) := by
      rw [← pow_succ, Nat.sub_add_cancel hc_pos]
    have hnum_le : (Bad.card : ℝ) ≤
        ((∑ p ∈ r.factorization.support, r.factorization p : ℕ) : ℝ) *
          (M : ℝ) ^ ((primesLT M).card - 1) := by
      exact_mod_cast hbad_le.trans (Nat.mul_le_mul_right _ hsum_le)
    rw [Nat.cast_pow, hpow_eq]
    calc
      (Bad.card : ℝ) / ((M : ℝ) ^ ((primesLT M).card - 1) * (M : ℝ)) ≤
          (((∑ p ∈ r.factorization.support, r.factorization p : ℕ) : ℝ) *
            (M : ℝ) ^ ((primesLT M).card - 1)) /
            ((M : ℝ) ^ ((primesLT M).card - 1) * (M : ℝ)) :=
        div_le_div_of_nonneg_right hnum_le (mul_pos hpow_pos hM_pos).le
      _ = ((∑ p ∈ r.factorization.support, r.factorization p : ℕ) : ℝ) / (M : ℝ) := by
        field_simp [hpow_pos.ne', hM_pos.ne']

private lemma multBox_folner {r : ℕ} (hr : 0 < r) :
    Tendsto (fun M : ℕ =>
      (((multBox M).filter (fun n => r * n ∉ multBox M)).card : ℝ) / ((multBox M).card : ℝ))
      atTop (nhds 0) := by
  refine squeeze_zero' ?_ ?_ (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
    Tendsto (fun M : ℕ => ((∑ p ∈ r.factorization.support, r.factorization p : ℕ) : ℝ) / (M : ℝ))
      atTop (nhds 0))
  · filter_upwards with M
    positivity
  · filter_upwards [eventually_gt_atTop r] with M hM
    exact multBox_folner_bound hr hM

private lemma exists_dense_colour_on_box {k : ℕ} (hk : 0 < k) (c : ℕ → Fin k)
    {M : ℕ} (hM : 1 ≤ M) :
    ∃ j : Fin k, (1 : ℝ) / (k : ℝ) ≤
      (((multBox M).filter (fun n => c n = j)).card : ℝ) / ((multBox M).card : ℝ) := by
  have hcard_pos : 0 < ((multBox M).card : ℝ) := by
    exact_mod_cast (multBox_nonempty hM).card_pos
  have hk_pos : 0 < (k : ℝ) := by exact_mod_cast hk
  have hsum : ∑ j : Fin k, (((multBox M).filter (fun n => c n = j)).card : ℝ) =
      ((multBox M).card : ℝ) := by
    have hnat : ∑ j : Fin k, ((multBox M).filter (fun n => c n = j)).card = (multBox M).card := by
      simpa using (Finset.card_eq_sum_card_fiberwise (f := c) (s := multBox M)
        (t := (Finset.univ : Finset (Fin k))) (fun _ _ => Finset.mem_univ _)).symm
    exact_mod_cast hnat
  by_contra hall
  push Not at hall
  have hlt_each : ∀ j : Fin k,
      (((multBox M).filter (fun n => c n = j)).card : ℝ) < ((multBox M).card : ℝ) / (k : ℝ) := by
    intro j
    have hj := hall j
    rw [div_lt_div_iff₀ hcard_pos hk_pos] at hj
    rw [lt_div_iff₀ hk_pos]
    linarith
  have hlt_sum : ∑ j : Fin k, (((multBox M).filter (fun n => c n = j)).card : ℝ) <
      ∑ _j : Fin k, ((multBox M).card : ℝ) / (k : ℝ) :=
    Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩) (fun j _ => hlt_each j)
  have hrhs : (∑ _j : Fin k, ((multBox M).card : ℝ) / (k : ℝ)) = ((multBox M).card : ℝ) := by
    simp
    exact mul_div_cancel₀ _ hk_pos.ne'
  linarith

private lemma colouring_exists_mult_dense {k : ℕ} (hk : 0 < k) (c : ℕ → Fin k) :
    ∃ (j₀ : Fin k) (Φ : ℕ → Finset ℕ),
      (∀ N : ℕ, (Φ N).Nonempty) ∧
      (∀ N : ℕ, ∀ n ∈ Φ N, 0 < n) ∧
      (∀ r : ℕ, 0 < r →
        Tendsto (fun N : ℕ => (((Φ N).filter (fun n => r * n ∉ Φ N)).card : ℝ) / ((Φ N).card : ℝ))
          atTop (nhds 0)) ∧
      (∀ N : ℕ, (1 : ℝ) / (k : ℝ) ≤
        (((Φ N).filter (fun n => (c n == j₀) = true)).card : ℝ) / ((Φ N).card : ℝ)) := by
  choose f hf using fun t : ℕ => exists_dense_colour_on_box hk c (M := t + 1) (Nat.succ_pos t)
  obtain ⟨j₀, hinf⟩ := Finite.exists_infinite_fiber f
  let S : Set ℕ := f ⁻¹' {j₀}
  have hS : S.Infinite := Set.infinite_coe_iff.mp hinf
  let φ : ℕ → ℕ := fun N => Nat.nth (· ∈ S) N + 1
  have hφ_tendsto : Tendsto φ atTop atTop := by
    refine tendsto_atTop_mono (fun N => ?_) tendsto_id
    have hle : N ≤ Nat.nth (· ∈ S) N := (Nat.nth_strictMono hS).id_le N
    dsimp [φ]
    omega
  refine ⟨j₀, fun N => multBox (φ N), ?_, ?_, ?_, ?_⟩
  · intro N
    exact multBox_nonempty (Nat.succ_pos _)
  · intro N n hn
    exact multBox_pos (φ N) hn
  · intro r hr
    exact (multBox_folner hr).comp hφ_tendsto
  · intro N
    have hmem : Nat.nth (· ∈ S) N ∈ S := Nat.nth_mem_of_infinite hS N
    have hfj : f (Nat.nth (· ∈ S) N) = j₀ := hmem
    have hdens := hf (Nat.nth (· ∈ S) N)
    rw [hfj] at hdens
    have hfilt_eq : (multBox (φ N)).filter (fun n => (c n == j₀) = true) =
        (multBox (φ N)).filter (fun n => c n = j₀) := by
      ext n
      simp [beq_iff_eq]
    rw [hfilt_eq]
    exact hdens

/- ### Part II: Tent Weight, Borel Measurability, and Spectral Decomposition -/

private noncomputable def wTent (δ : ℝ) (m n : ℕ) : ℝ :=
  if 0 < n ∧ n < m then
    max 0 (1 - |((m ^ 2 - n ^ 2 : ℕ) : ℝ) - 2 * (m : ℝ) * (n : ℝ)| /
      (δ * (2 * (m : ℝ) * (n : ℝ))))
  else 0

private lemma wTent_bounds {δ : ℝ} (hδ : 0 < δ) (m n : ℕ) :
    0 ≤ wTent δ m n ∧ wTent δ m n ≤ 1 := by
  unfold wTent
  split_ifs with hmn
  · have hden : 0 < δ * (2 * (m : ℝ) * (n : ℝ)) := by
      have hn : 0 < (n : ℝ) := by exact_mod_cast hmn.1
      have hm : 0 < (m : ℝ) := by exact_mod_cast (hmn.1.trans hmn.2)
      positivity
    have hdiv_nn : 0 ≤ |((m ^ 2 - n ^ 2 : ℕ) : ℝ) - 2 * (m : ℝ) * (n : ℝ)| /
        (δ * (2 * (m : ℝ) * (n : ℝ))) :=
      div_nonneg (abs_nonneg _) hden.le
    exact ⟨le_max_left _ _, max_le zero_le_one (by linarith)⟩
  · exact ⟨le_rfl, zero_le_one⟩

private noncomputable def pythAvg (δ : ℝ) (Q N : ℕ) (f : ℕ → ℂ) : ℂ :=
  ((N : ℂ) ^ 2)⁻¹ * ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
    (wTent δ m n : ℂ) * f ((Q * m + 1) ^ 2 - (Q * n) ^ 2) *
      star (f (2 * (Q * m + 1) * (Q * n)))

private noncomputable def pythBoxAvg (δ : ℝ) (S : Finset ℕ) (N : ℕ) (f : ℕ → ℂ) : ℂ :=
  (S.card : ℂ)⁻¹ * ∑ Q ∈ S, pythAvg δ Q N f

private def isAper (f : ℕ → ℂ) : Prop :=
  ∀ q : ℕ, 0 < q → ∀ a : ℕ,
    Tendsto (fun N : ℕ => (∑ k ∈ Finset.Icc 1 N, f (q * k + a)) / (N : ℂ)) atTop (nhds 0)

private def isArch (f : ℕ → ℂ) : Prop :=
  ∃ t : ℝ, ∀ r : ℕ, 0 < r → f r = (r : ℂ) ^ (Complex.I * (t : ℂ))

private lemma tendsto_zero_iff_countable (u : ℕ → ℂ) :
    Tendsto u atTop (nhds 0) ↔
      ∀ j : ℕ, ∃ M : ℕ, ∀ N : ℕ, M ≤ N → ‖u N‖ ≤ 1 / ((j : ℝ) + 1) := by
  rw [Metric.tendsto_atTop]
  constructor
  · intro h j
    obtain ⟨M, hM⟩ := h (1 / ((j : ℝ) + 1)) (by positivity)
    refine ⟨M, fun N hN => ?_⟩
    have hd := hM N hN
    rw [dist_zero_right] at hd
    exact hd.le
  · intro h ε hε
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
    obtain ⟨M, hM⟩ := h j
    refine ⟨M, fun N hN => ?_⟩
    rw [dist_zero_right]
    exact lt_of_le_of_lt (hM N hN) hj

private theorem measurableSet_aper : MeasurableSet {f : ℕ → ℂ | isAper f} := by
  have heq : {f : ℕ → ℂ | isAper f} =
      ⋂ q : ℕ, ⋂ (_ : 0 < q), ⋂ a : ℕ, ⋂ j : ℕ, ⋃ M : ℕ, ⋂ N : ℕ, ⋂ (_ : M ≤ N),
        {f : ℕ → ℂ | ‖(∑ k ∈ Finset.Icc 1 N, f (q * k + a)) / (N : ℂ)‖ ≤ 1 / ((j : ℝ) + 1)} := by
    ext f
    simp only [Set.mem_ofPred_eq, isAper, tendsto_zero_iff_countable,
      Set.mem_iInter, Set.mem_iUnion]
  rw [heq]
  refine MeasurableSet.iInter (fun q => MeasurableSet.iInter (fun _ =>
    MeasurableSet.iInter (fun a => MeasurableSet.iInter (fun j =>
      MeasurableSet.iUnion (fun M => MeasurableSet.iInter (fun N =>
        MeasurableSet.iInter (fun _ => ?_)))))))
  have hm_sum : Measurable (fun f : ℕ → ℂ => ∑ k ∈ Finset.Icc 1 N, f (q * k + a)) :=
    Finset.measurable_sum (Finset.Icc 1 N) (fun k _ => measurable_pi_apply (q * k + a))
  exact ((hm_sum.div_const (N : ℂ)).norm) measurableSet_Iic

private theorem measurableSet_arch : MeasurableSet {f : ℕ → ℂ | isArch f} := by
  have heq : {f : ℕ → ℂ | isArch f} =
      ⋃ M : ℕ, ⋂ R : ℕ, ⋂ j : ℕ, ⋃ q : {q : ℚ // |(q : ℝ)| ≤ (M : ℝ)},
        ⋂ r ∈ Finset.Icc 1 R,
          {f : ℕ → ℂ | ‖f r - (r : ℂ) ^ (Complex.I * ((q.1 : ℝ) : ℂ))‖ ≤
            1 / ((j : ℝ) + 1)} := by
    ext f
    simp only [Set.mem_ofPred_eq, isArch, Set.mem_iUnion, Set.mem_iInter, Subtype.exists]
    constructor
    · rintro ⟨t, ht⟩
      obtain ⟨M, hM⟩ := exists_nat_ge |t|
      refine ⟨M, fun R j => ?_⟩
      have hcont : Continuous (fun s : ℝ =>
          ∑ r ∈ Finset.Icc 1 R, ‖(r : ℂ) ^ (Complex.I * (t : ℂ)) -
            (r : ℂ) ^ (Complex.I * (s : ℂ))‖) := by
        refine continuous_finsetSum _ (fun r hr => ?_)
        have hr_pos : 0 < r := (Finset.mem_Icc.mp hr).1
        have hr_ne : (r : ℂ) ≠ 0 := by exact_mod_cast hr_pos.ne'
        refine Continuous.norm (continuous_const.sub ?_)
        exact Continuous.const_cpow (continuous_const.mul Complex.continuous_ofReal) (Or.inl hr_ne)
      have h0 : (∑ r ∈ Finset.Icc 1 R, ‖(r : ℂ) ^ (Complex.I * (t : ℂ)) -
          (r : ℂ) ^ (Complex.I * (t : ℂ))‖) = 0 := by simp
      have hnhds := Metric.continuousAt_iff.mp (hcont.continuousAt (x := t))
        (1 / ((j : ℝ) + 1)) (by positivity)
      rw [h0] at hnhds
      obtain ⟨η, hη_pos, hη⟩ := hnhds
      have hM_approx : ∃ q : ℚ, |(q : ℝ)| ≤ (M : ℝ) ∧ |(q : ℝ) - t| < η := by
        rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
        · have ht_ge : -(M : ℝ) ≤ t := by linarith [neg_abs_le t]
          obtain ⟨q, hq_lo, hq_hi⟩ :=
            exists_rat_btwn (lt_min (lt_add_of_pos_right t hη_pos) ht_neg)
          have hq_lt_add : (q : ℝ) < t + η := lt_of_lt_of_le hq_hi (min_le_left _ _)
          have hq_neg : (q : ℝ) < 0 := lt_of_lt_of_le hq_hi (min_le_right _ _)
          exact ⟨q, abs_le.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
        · exact ⟨0, by simp, by simpa using hη_pos⟩
        · have ht_le : t ≤ (M : ℝ) := (le_abs_self t).trans hM
          obtain ⟨q, hq_lo, hq_hi⟩ :=
            exists_rat_btwn (max_lt (sub_lt_self t hη_pos) (by positivity : (0 : ℝ) < t))
          have hq_gt_sub : t - η < (q : ℝ) := lt_of_le_of_lt (le_max_left _ _) hq_lo
          have hq_pos : 0 < (q : ℝ) := lt_of_le_of_lt (le_max_right _ _) hq_lo
          exact ⟨q, abs_le.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
      obtain ⟨q, hqM, hqt⟩ := hM_approx
      refine ⟨q, hqM, fun r hr => ?_⟩
      have hr_pos : 0 < r := (Finset.mem_Icc.mp hr).1
      rw [ht r hr_pos]
      have hd := hη hqt
      rw [Real.dist_0_eq_abs, abs_of_nonneg
        (Finset.sum_nonneg (fun _ _ => norm_nonneg _))] at hd
      have hterm :
          ‖(r : ℂ) ^ (Complex.I * (t : ℂ)) - (r : ℂ) ^ (Complex.I * ((q : ℝ) : ℂ))‖ ≤
            ∑ x ∈ Finset.Icc 1 R,
              ‖(x : ℂ) ^ (Complex.I * (t : ℂ)) - (x : ℂ) ^ (Complex.I * ((q : ℝ) : ℂ))‖ :=
        Finset.single_le_sum
          (f := fun x : ℕ =>
            ‖(x : ℂ) ^ (Complex.I * (t : ℂ)) - (x : ℂ) ^ (Complex.I * ((q : ℝ) : ℂ))‖)
          (fun _ _ => norm_nonneg _) hr
      exact hterm.trans hd.le
    · rintro ⟨M, happrox⟩
      choose q_seq hq_bound hq_close using fun n : ℕ => happrox n n
      have hmem_Icc : ∀ n : ℕ, ((q_seq n : ℚ) : ℝ) ∈ Set.Icc (-(M : ℝ)) (M : ℝ) :=
        fun n => abs_le.mp (hq_bound n)
      obtain ⟨t, _, φ, hφ_mono, hφ_lim⟩ := isCompact_Icc.isSeqCompact hmem_Icc
      refine ⟨t, fun r hr_pos => ?_⟩
      have hlim_pow : Tendsto (fun k : ℕ => (r : ℂ) ^ (Complex.I * (((q_seq (φ k) : ℚ) : ℝ) : ℂ)))
          atTop (nhds ((r : ℂ) ^ (Complex.I * (t : ℂ)))) := by
        have hr_ne : (r : ℂ) ≠ 0 := by exact_mod_cast hr_pos.ne'
        have hc : Continuous (fun s : ℝ => (r : ℂ) ^ (Complex.I * (s : ℂ))) :=
          Continuous.const_cpow (continuous_const.mul Complex.continuous_ofReal) (Or.inl hr_ne)
        exact hc.continuousAt.tendsto.comp hφ_lim
      have hlim_diff : Tendsto (fun k : ℕ =>
          ‖f r - (r : ℂ) ^ (Complex.I * (((q_seq (φ k) : ℚ) : ℝ) : ℂ))‖) atTop (nhds 0) := by
        refine squeeze_zero_norm' ?_ tendsto_one_div_add_atTop_nhds_zero_nat
        filter_upwards [eventually_ge_atTop r] with k hk
        have hφk : r ≤ φ k := le_trans hk (hφ_mono.id_le k)
        have h1 := hq_close (φ k) r (Finset.mem_Icc.mpr ⟨hr_pos, hφk⟩)
        have h2 : 1 / (((φ k : ℕ) : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) := by
          have hk_le : (k : ℝ) ≤ (φ k : ℝ) := by exact_mod_cast hφ_mono.id_le k
          exact one_div_le_one_div_of_le (by positivity) (by linarith)
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact le_trans h1 h2
      have hconst : Tendsto (fun k : ℕ =>
          (f r - (r : ℂ) ^ (Complex.I * (((q_seq (φ k) : ℚ) : ℝ) : ℂ))) +
            (r : ℂ) ^ (Complex.I * (((q_seq (φ k) : ℚ) : ℝ) : ℂ)))
          atTop (nhds (0 + (r : ℂ) ^ (Complex.I * (t : ℂ)))) :=
        (tendsto_zero_iff_norm_tendsto_zero.mpr hlim_diff).add hlim_pow
      simp only [sub_add_cancel, zero_add] at hconst
      exact tendsto_nhds_unique tendsto_const_nhds hconst
  rw [heq]
  refine MeasurableSet.iUnion (fun M => MeasurableSet.iInter (fun R =>
    MeasurableSet.iInter (fun j => MeasurableSet.iUnion (fun q =>
      Finset.measurableSet_biInter (Finset.Icc 1 R) (fun r _ => ?_)))))
  exact ((measurable_pi_apply r).sub measurable_const).norm measurableSet_Iic

private lemma pythAvg_measurable (δ : ℝ) (Q N : ℕ) : Measurable (pythAvg δ Q N) := by
  unfold pythAvg
  refine Measurable.const_mul ?_ _
  refine Finset.measurable_sum (Finset.Icc 1 N) (fun m _ =>
    Finset.measurable_sum (Finset.Icc 1 N) (fun n _ => ?_))
  exact (measurable_const.mul (measurable_pi_apply _)).mul
    (Complex.continuous_conj.measurable.comp (measurable_pi_apply _))

private lemma pythBoxAvg_measurable (δ : ℝ) (S : Finset ℕ) (N : ℕ) :
    Measurable (pythBoxAvg δ S N) := by
  unfold pythBoxAvg
  exact (Finset.measurable_sum S (fun Q _ => pythAvg_measurable δ Q N)).const_mul _

private lemma pythAvg_norm_le_one {δ : ℝ} (hδ : 0 < δ) {Q N : ℕ} (hQ : 1 ≤ Q) (hN : 1 ≤ N)
    {f : ℕ → ℂ} (hnorm : ∀ r : ℕ, 0 < r → ‖f r‖ = 1) :
    ‖pythAvg δ Q N f‖ ≤ 1 := by
  unfold pythAvg
  rw [norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
  have hN_pos : 0 < (N : ℝ) ^ 2 := by positivity
  rw [inv_mul_le_iff₀ hN_pos, mul_one]
  calc
    ‖∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
        (wTent δ m n : ℂ) * f ((Q * m + 1) ^ 2 - (Q * n) ^ 2) *
          star (f (2 * (Q * m + 1) * (Q * n)))‖ ≤
      ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
        ‖(wTent δ m n : ℂ) * f ((Q * m + 1) ^ 2 - (Q * n) ^ 2) *
          star (f (2 * (Q * m + 1) * (Q * n)))‖ :=
      le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun _ _ => norm_sum_le _ _))
    _ ≤ ∑ _m ∈ Finset.Icc 1 N, ∑ _n ∈ Finset.Icc 1 N, (1 : ℝ) := by
      refine Finset.sum_le_sum (fun m _ => Finset.sum_le_sum (fun n _ => ?_))
      by_cases hmn : 0 < n ∧ n < m
      · obtain ⟨hn, hnm⟩ := hmn
        have hlt_q : Q * n < Q * m + 1 := by nlinarith
        have hsq_lt : (Q * n) ^ 2 < (Q * m + 1) ^ 2 := Nat.pow_lt_pow_left hlt_q (by decide)
        have hr1 : 0 < (Q * m + 1) ^ 2 - (Q * n) ^ 2 := Nat.sub_pos_of_lt hsq_lt
        have hr2 : 0 < 2 * (Q * m + 1) * (Q * n) := by positivity
        rw [norm_mul, norm_mul, hnorm _ hr1, norm_star, hnorm _ hr2, mul_one, mul_one,
          Complex.norm_real, Real.norm_of_nonneg (wTent_bounds hδ m n).1]
        exact (wTent_bounds hδ m n).2
      · have hw0 : wTent δ m n = 0 := by simp [wTent, hmn]
        simp [hw0]
    _ = (N : ℝ) ^ 2 := by
      simp [Nat.card_Icc, sq]

private lemma pythBoxAvg_norm_le_one {δ : ℝ} (hδ : 0 < δ) {S : Finset ℕ} (hS : S.Nonempty)
    (hS_pos : ∀ Q ∈ S, 1 ≤ Q) {N : ℕ} (hN : 1 ≤ N)
    {f : ℕ → ℂ} (hnorm : ∀ r : ℕ, 0 < r → ‖f r‖ = 1) :
    ‖pythBoxAvg δ S N f‖ ≤ 1 := by
  unfold pythBoxAvg
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  have hSc : 0 < (S.card : ℝ) := by exact_mod_cast hS.card_pos
  rw [inv_mul_le_iff₀ hSc, mul_one]
  calc
    ‖∑ Q ∈ S, pythAvg δ Q N f‖ ≤ ∑ Q ∈ S, ‖pythAvg δ Q N f‖ := norm_sum_le _ _
    _ ≤ ∑ _Q ∈ S, (1 : ℝ) := Finset.sum_le_sum (fun Q hQ =>
        pythAvg_norm_le_one hδ (hS_pos Q hQ) hN hnorm)
    _ = (S.card : ℝ) := by simp

private lemma eventually_all_finset {α : Type*} (S : Finset α) {p : α → ℕ → Prop}
    (hp : ∀ a ∈ S, ∀ᶠ N : ℕ in atTop, p a N) :
    ∀ᶠ N : ℕ in atTop, ∀ a ∈ S, p a N := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    filter_upwards with N a ha
    exact (Finset.notMem_empty a ha).elim
  | insert a s ha ih =>
    have h1 := hp a (Finset.mem_insert_self a s)
    have h2 := ih (fun b hb => hp b (Finset.mem_insert_of_mem hb))
    filter_upwards [h1, h2] with N hNa hNs b hb
    rcases Finset.mem_insert.mp hb with rfl | hbs
    · exact hNa
    · exact hNs b hbs

private theorem aper_box_integral_tendsto_zero
    {σ : Measure (ℕ → ℂ)} [IsFiniteMeasure σ]
    (hchars : ∀ᵐ f ∂σ, (∀ r : ℕ, 0 < r → ‖f r‖ = 1) ∧
      ∀ r s : ℕ, 0 < r → 0 < s → f (r * s) = f r * f s)
    {δ : ℝ} (hδ0 : 0 < δ) {S : Finset ℕ} (hS_ne : S.Nonempty) (hS_pos : ∀ Q ∈ S, 1 ≤ Q)
    (h_pt : ∀ f : ℕ → ℂ, (∀ r : ℕ, 0 < r → ‖f r‖ = 1) →
      (∀ r s : ℕ, 0 < r → 0 < s → f (r * s) = f r * f s) →
      isAper f → ∀ Q : ℕ, 1 ≤ Q → Tendsto (fun N : ℕ => pythAvg δ Q N f) atTop (nhds 0)) :
    Tendsto (fun N : ℕ => ∫ f in ({f | isAper f} \ {f | isArch f}), pythBoxAvg δ S N f ∂σ)
      atTop (nhds 0) := by
  let S_ap := ({f : ℕ → ℂ | isAper f} \ {f : ℕ → ℂ | isArch f})
  let μ := σ.restrict S_ap
  have hm_ap : MeasurableSet S_ap := measurableSet_aper.diff measurableSet_arch
  have hchars_μ : ∀ᵐ f ∂μ, (∀ r : ℕ, 0 < r → ‖f r‖ = 1) ∧
      ∀ r s : ℕ, 0 < r → 0 < s → f (r * s) = f r * f s :=
    ae_restrict_of_ae hchars
  have haper_μ : ∀ᵐ f ∂μ, isAper f := by
    filter_upwards [ae_restrict_mem hm_ap] with f hf
    exact hf.1
  have hlim : ∀ᵐ f ∂μ, Tendsto (fun N : ℕ => pythBoxAvg δ S N f) atTop (nhds 0) := by
    filter_upwards [hchars_μ, haper_μ] with f hf hfa
    have hsum : Tendsto (fun N : ℕ => ∑ Q ∈ S, pythAvg δ Q N f) atTop (nhds (∑ _Q ∈ S, (0 : ℂ))) :=
      tendsto_finsetSum S (fun Q hQ => h_pt f hf.1 hf.2 hfa Q (hS_pos Q hQ))
    simpa [pythBoxAvg] using hsum.const_mul (S.card : ℂ)⁻¹
  simpa [μ, S_ap] using tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
    (fun N => (pythBoxAvg_measurable δ S N).aestronglyMeasurable)
    (integrable_const (1 : ℝ))
    (by
      intro N
      rcases Nat.eq_zero_or_pos N with rfl | hNpos
      · filter_upwards with f
        simp [pythBoxAvg, pythAvg]
      · filter_upwards [hchars_μ] with f hf
        exact pythBoxAvg_norm_le_one hδ0 hS_ne hS_pos hNpos hf.1)
    hlim

/- ### Hypotheses H1 through H4 -/

/-- Multiplicative Furstenberg-Bochner correspondence for sets of positive multiplicative density
along a multiplicative Folner sequence (Frantzikinakis-Klurman-Moreira 2025, Section 2.1). -/
def H1 : Prop :=
  ∀ (A : ℕ → Bool) (Φ : ℕ → Finset ℕ) (δ : ℝ),
    0 < δ →
    (∀ N : ℕ, (Φ N).Nonempty) →
    (∀ N : ℕ, ∀ n ∈ Φ N, 0 < n) →
    (∀ r : ℕ, 0 < r →
      Tendsto (fun N : ℕ => (((Φ N).filter (fun n => r * n ∉ Φ N)).card : ℝ) / ((Φ N).card : ℝ))
        atTop (nhds 0)) →
    (∀ N : ℕ, δ ≤ (((Φ N).filter (fun n => A n = true)).card : ℝ) / ((Φ N).card : ℝ)) →
    ∃ σ : Measure (ℕ → ℂ),
      IsFiniteMeasure σ ∧ 0 < σ {fun _ => (1 : ℂ)} ∧
      (∀ᵐ f ∂σ, (∀ r : ℕ, 0 < r → ‖f r‖ = 1) ∧
        ∀ r s : ℕ, 0 < r → 0 < s → f (r * s) = f r * f s) ∧
      ∃ K : ℕ → ℕ → ℝ,
        (∀ r s : ℕ, 0 < r → 0 < s →
          (∫ f, f r * star (f s) ∂σ) = (K r s : ℂ) ∧ 0 ≤ K r s) ∧
        ∀ r s : ℕ, 0 < r → 0 < s → 0 < K r s →
          ∃ d : ℕ, 0 < d ∧ A (d * r) = true ∧ A (d * s) = true

/-- Pointwise aperiodic vanishing of tent-weighted Type-I Pythagorean correlations along
`(Q * m + 1, Q * n)` (Frantzikinakis-Klurman-Moreira 2025, Proposition 3.1). -/
def H2 : Prop :=
  ∀ (f : ℕ → ℂ), (∀ r : ℕ, 0 < r → ‖f r‖ = 1) →
    (∀ r s : ℕ, 0 < r → 0 < s → f (r * s) = f r * f s) →
    (∀ q : ℕ, 0 < q → ∀ a : ℕ,
      Tendsto (fun N : ℕ => (∑ k ∈ Finset.Icc 1 N, f (q * k + a)) / (N : ℂ)) atTop (nhds 0)) →
    ∀ (Q : ℕ), 1 ≤ Q → ∀ (δ : ℝ), 0 < δ → δ < 1 / 2 →
      Tendsto (fun N : ℕ =>
        ((N : ℂ) ^ 2)⁻¹ * ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
          ((if 0 < n ∧ n < m then
              max 0 (1 - |((m ^ 2 - n ^ 2 : ℕ) : ℝ) - 2 * (m : ℝ) * (n : ℝ)| /
                (δ * (2 * (m : ℝ) * (n : ℝ))))
            else 0 : ℝ) : ℂ) *
            f ((Q * m + 1) ^ 2 - (Q * n) ^ 2) * star (f (2 * (Q * m + 1) * (Q * n))))
        atTop (nhds 0)

/-- Non-Archimedean pretentious vanishing after averaging over a finite nonempty set `S` of
positive moduli (Frantzikinakis-Klurman-Moreira 2025, Lemma 3.2). -/
def H3 : Prop :=
  ∀ (ν : Measure (ℕ → ℂ)), IsFiniteMeasure ν →
    (∀ᵐ f ∂ν, (∀ r : ℕ, 0 < r → ‖f r‖ = 1) ∧
      (∀ r s : ℕ, 0 < r → 0 < s → f (r * s) = f r * f s) ∧
      ¬ (∀ q : ℕ, 0 < q → ∀ a : ℕ,
          Tendsto (fun N : ℕ => (∑ k ∈ Finset.Icc 1 N, f (q * k + a)) / (N : ℂ))
            atTop (nhds 0)) ∧
      ¬ (∃ t : ℝ, ∀ r : ℕ, 0 < r → f r = (r : ℂ) ^ (Complex.I * (t : ℂ)))) →
    ∀ (δ ε : ℝ), 0 < δ → δ < 1 / 2 → 0 < ε →
      ∃ S : Finset ℕ, S.Nonempty ∧ (∀ Q ∈ S, 1 ≤ Q) ∧ ∀ᶠ N : ℕ in atTop,
        ‖∫ f, ((S.card : ℂ)⁻¹ * ∑ Q ∈ S,
          ((N : ℂ) ^ 2)⁻¹ * ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
            ((if 0 < n ∧ n < m then
                max 0 (1 - |((m ^ 2 - n ^ 2 : ℕ) : ℝ) - 2 * (m : ℝ) * (n : ℝ)| /
                  (δ * (2 * (m : ℝ) * (n : ℝ))))
              else 0 : ℝ) : ℂ) *
              f ((Q * m + 1) ^ 2 - (Q * n) ^ 2) * star (f (2 * (Q * m + 1) * (Q * n)))) ∂ν‖ ≤ ε

/-- Uniform Archimedean positivity near the Pell ray `m / n = 1 + sqrt 2`
(Frantzikinakis-Klurman-Moreira 2025, Lemma 3.3). -/
def H4 : Prop :=
  ∀ (μ : Measure (ℕ → ℂ)), IsFiniteMeasure μ → 0 < μ {fun _ => (1 : ℂ)} →
    (∀ᵐ f ∂μ, ∃ t : ℝ, ∀ r : ℕ, 0 < r → f r = (r : ℂ) ^ (Complex.I * (t : ℂ))) →
    ∃ δ ρ : ℝ, 0 < δ ∧ δ < 1 / 2 ∧ 0 < ρ ∧
      ∀ Q : ℕ, 1 ≤ Q → ∀ᶠ N : ℕ in atTop,
        ρ ≤ (∫ f, (((N : ℂ) ^ 2)⁻¹ * ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
          ((if 0 < n ∧ n < m then
              max 0 (1 - |((m ^ 2 - n ^ 2 : ℕ) : ℝ) - 2 * (m : ℝ) * (n : ℝ)| /
                (δ * (2 * (m : ℝ) * (n : ℝ))))
            else 0 : ℝ) : ℂ) *
            f ((Q * m + 1) ^ 2 - (Q * n) ^ 2) * star (f (2 * (Q * m + 1) * (Q * n)))) ∂μ).re

/- ### Part III: Assembly of `main` -/

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green23_green_23_R3.H2 := by
  intro h_corr h_aper h_pret h_arch k c hk
  have hk_pos : 0 < k := by omega
  obtain ⟨j₀, Φ, hΦ_ne, hΦ_pos, hΦ_folner, hΦ_dense⟩ := colouring_exists_mult_dense hk_pos c
  let A : ℕ → Bool := fun n => c n == j₀
  obtain ⟨σ, hfin, hatom, hchars, K, hK, hhit⟩ :=
    h_corr A Φ ((1 : ℝ) / (k : ℝ)) (by positivity) hΦ_ne hΦ_pos hΦ_folner hΦ_dense
  let S_aper : Set (ℕ → ℂ) := {f | isAper f}
  let S_arch : Set (ℕ → ℂ) := {f | isArch f}
  let S_mid : Set (ℕ → ℂ) := S_aperᶜ \ S_arch
  let S_ap : Set (ℕ → ℂ) := S_aper \ S_arch
  have hm_aper : MeasurableSet S_aper := measurableSet_aper
  have hm_arch : MeasurableSet S_arch := measurableSet_arch
  have hm_mid : MeasurableSet S_mid := hm_aper.compl.diff hm_arch
  let μ_arch := σ.restrict S_arch
  let ν_mid := σ.restrict S_mid
  have hatom_arch : 0 < μ_arch {fun _ => (1 : ℂ)} := by
    have hone_arch : (fun _ : ℕ => (1 : ℂ)) ∈ S_arch := ⟨0, fun r _ => by simp⟩
    have hsub : ({fun _ : ℕ => (1 : ℂ)} : Set (ℕ → ℂ)) ⊆ S_arch :=
      Set.singleton_subset_iff.mpr hone_arch
    have hm1 : MeasurableSet ({fun _ : ℕ => (1 : ℂ)} : Set (ℕ → ℂ)) := by
      have heq1 : ({fun _ : ℕ => (1 : ℂ)} : Set (ℕ → ℂ)) =
          ⋂ n : ℕ, (fun f : ℕ → ℂ => f n) ⁻¹' {(1 : ℂ)} := by
        ext f
        simp [funext_iff]
      rw [heq1]
      exact MeasurableSet.iInter (fun n => measurable_pi_apply n (measurableSet_singleton _))
    rw [Measure.restrict_apply hm1, Set.inter_eq_left.mpr hsub]
    exact hatom
  have hae_arch : ∀ᵐ f ∂μ_arch, isArch f := ae_restrict_mem hm_arch
  obtain ⟨δ, ρ, hδ0, hδ1, hρ, harch_pos⟩ := h_arch μ_arch inferInstance hatom_arch hae_arch
  have hae_mid : ∀ᵐ f ∂ν_mid, (∀ r : ℕ, 0 < r → ‖f r‖ = 1) ∧
      (∀ r s : ℕ, 0 < r → 0 < s → f (r * s) = f r * f s) ∧
      ¬ isAper f ∧ ¬ isArch f := by
    filter_upwards [ae_restrict_of_ae hchars, ae_restrict_mem hm_mid] with f hf hfm
    exact ⟨hf.1, hf.2, hfm.1, hfm.2⟩
  obtain ⟨S, hS_ne, hS_pos, hmid_small⟩ :=
    h_pret ν_mid inferInstance hae_mid δ (ρ / 3) hδ0 hδ1 (by positivity)
  have haper_zero :=
    aper_box_integral_tendsto_zero hchars hδ0 hS_ne hS_pos
      (fun f hf1 hf2 hfa Q hQ => h_aper f hf1 hf2 hfa Q hQ δ hδ0 hδ1)
  have haper_small : ∀ᶠ N : ℕ in atTop,
      ‖∫ f in S_ap, pythBoxAvg δ S N f ∂σ‖ < ρ / 3 := by
    obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp haper_zero) (ρ / 3) (by positivity)
    filter_upwards [eventually_ge_atTop M] with N hN
    simpa [dist_zero_right] using hM N hN
  have harch_all : ∀ᶠ N : ℕ in atTop,
      ∀ Q ∈ S, ρ ≤ (∫ f, pythAvg δ Q N f ∂μ_arch).re :=
    eventually_all_finset S (fun Q hQ => harch_pos Q (hS_pos Q hQ))
  have hall_ev := (eventually_ge_atTop 1).and (harch_all.and (hmid_small.and haper_small))
  obtain ⟨N, hN1, hN_arch, hN_mid, hN_aper⟩ := hall_ev.exists
  have hint_Q : ∀ Q ∈ S, Integrable (pythAvg δ Q N) σ := by
    intro Q hQ
    refine Integrable.mono' (integrable_const (1 : ℝ))
      (pythAvg_measurable δ Q N).aestronglyMeasurable ?_
    filter_upwards [hchars] with f hf
    exact pythAvg_norm_le_one hδ0 (hS_pos Q hQ) hN1 hf.1
  have hint_full : Integrable (pythBoxAvg δ S N) σ := by
    refine Integrable.mono' (integrable_const (1 : ℝ))
      (pythBoxAvg_measurable δ S N).aestronglyMeasurable ?_
    filter_upwards [hchars] with f hf
    exact pythBoxAvg_norm_le_one hδ0 hS_ne hS_pos hN1 hf.1
  have harch_box : ρ ≤ (∫ f, pythBoxAvg δ S N f ∂μ_arch).re := by
    have hEq : (∫ f, pythBoxAvg δ S N f ∂μ_arch) =
        (S.card : ℂ)⁻¹ * ∑ Q ∈ S, ∫ f, pythAvg δ Q N f ∂μ_arch := by
      unfold pythBoxAvg
      rw [integral_const_mul, integral_finsetSum S (fun Q hQ => (hint_Q Q hQ).restrict)]
    rw [hEq]
    have hre_mul : ((S.card : ℂ)⁻¹ * ∑ Q ∈ S, ∫ f, pythAvg δ Q N f ∂μ_arch).re =
        (S.card : ℝ)⁻¹ * ∑ Q ∈ S, (∫ f, pythAvg δ Q N f ∂μ_arch).re := by
      have hcast : ((S.card : ℂ)⁻¹ : ℂ) = (((S.card : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, Complex.re_ofReal_mul, Complex.re_sum]
    rw [hre_mul]
    have hSc : 0 < (S.card : ℝ) := by exact_mod_cast hS_ne.card_pos
    calc
      ρ = (S.card : ℝ)⁻¹ * ∑ _Q ∈ S, ρ := by
        simp [hSc.ne']
      _ ≤ (S.card : ℝ)⁻¹ * ∑ Q ∈ S, (∫ f, pythAvg δ Q N f ∂μ_arch).re :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun Q hQ => hN_arch Q hQ))
          (inv_nonneg.mpr hSc.le)
  have hsplit1 := (integral_add_compl hm_arch hint_full).symm
  have hcompl_eq : S_archᶜ = S_ap ∪ S_mid := by
    ext f
    simp only [S_ap, S_mid, Set.mem_union, Set.mem_sdiff, Set.mem_compl_iff]
    tauto
  have hdisj : Disjoint S_ap S_mid :=
    disjoint_compl_right.mono Set.sdiff_subset Set.sdiff_subset
  have hsplit2 : ∫ f in S_archᶜ, pythBoxAvg δ S N f ∂σ =
      (∫ f in S_ap, pythBoxAvg δ S N f ∂σ) + (∫ f, pythBoxAvg δ S N f ∂ν_mid) := by
    rw [hcompl_eq, setIntegral_union hdisj hm_mid hint_full.integrableOn hint_full.integrableOn]
  have hre_total : 0 < (∫ f, pythBoxAvg δ S N f ∂σ).re := by
    rw [hsplit1, hsplit2, Complex.add_re, Complex.add_re]
    change ‖∫ f, pythBoxAvg δ S N f ∂ν_mid‖ ≤ ρ / 3 at hN_mid
    have h1 := Complex.abs_re_le_norm (∫ f in S_ap, pythBoxAvg δ S N f ∂σ)
    have h2 := Complex.abs_re_le_norm (∫ f, pythBoxAvg δ S N f ∂ν_mid)
    rw [abs_le] at h1 h2
    linarith
  have hint_pair : ∀ Q ∈ S, ∀ m n : ℕ, 0 < n → n < m →
      Integrable (fun f : ℕ → ℂ =>
        f ((Q * m + 1) ^ 2 - (Q * n) ^ 2) * star (f (2 * (Q * m + 1) * (Q * n)))) σ := by
    intro Q hQ m n hn hnm
    have hQ1 : 1 ≤ Q := hS_pos Q hQ
    have hlt_q : Q * n < Q * m + 1 := by nlinarith
    have hsq_lt : (Q * n) ^ 2 < (Q * m + 1) ^ 2 := Nat.pow_lt_pow_left hlt_q (by decide)
    have hr1 : 0 < (Q * m + 1) ^ 2 - (Q * n) ^ 2 := Nat.sub_pos_of_lt hsq_lt
    have hr2 : 0 < 2 * (Q * m + 1) * (Q * n) := by positivity
    refine Integrable.mono' (integrable_const (1 : ℝ))
      (((measurable_pi_apply _).mul
        (Complex.continuous_conj.measurable.comp (measurable_pi_apply _))).aestronglyMeasurable) ?_
    filter_upwards [hchars] with f hf
    rw [norm_mul, hf.1 _ hr1, norm_star, hf.1 _ hr2, mul_one]
  have hint_term : ∀ Q ∈ S, ∀ m n : ℕ,
      Integrable (fun f : ℕ → ℂ =>
        (wTent δ m n : ℂ) * f ((Q * m + 1) ^ 2 - (Q * n) ^ 2) *
          star (f (2 * (Q * m + 1) * (Q * n)))) σ := by
    intro Q hQ m n
    by_cases hmn : 0 < n ∧ n < m
    · have hassoc : (fun f : ℕ → ℂ =>
          (wTent δ m n : ℂ) * f ((Q * m + 1) ^ 2 - (Q * n) ^ 2) *
            star (f (2 * (Q * m + 1) * (Q * n)))) =
          fun f => (wTent δ m n : ℂ) *
            (f ((Q * m + 1) ^ 2 - (Q * n) ^ 2) * star (f (2 * (Q * m + 1) * (Q * n)))) := by
        ext f; ring
      rw [hassoc]
      exact (hint_pair Q hQ m n hmn.1 hmn.2).const_mul _
    · have hw0 : wTent δ m n = 0 := by simp [wTent, hmn]
      simp [hw0]
  have hsum_eq : (∫ f, pythBoxAvg δ S N f ∂σ) =
      (S.card : ℂ)⁻¹ * ∑ Q ∈ S, ((N : ℂ) ^ 2)⁻¹ *
        ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
          (wTent δ m n : ℂ) *
            (K ((Q * m + 1) ^ 2 - (Q * n) ^ 2) (2 * (Q * m + 1) * (Q * n)) : ℂ) := by
    unfold pythBoxAvg
    rw [integral_const_mul, integral_finsetSum S (fun Q hQ => hint_Q Q hQ)]
    congr 1
    refine Finset.sum_congr rfl (fun Q hQ => ?_)
    have hQ1 : 1 ≤ Q := hS_pos Q hQ
    unfold pythAvg
    rw [integral_const_mul, integral_finsetSum]
    · congr 1
      refine Finset.sum_congr rfl (fun m _ => ?_)
      rw [integral_finsetSum _ (fun n _ => hint_term Q hQ m n)]
      refine Finset.sum_congr rfl (fun n _ => ?_)
      by_cases hmn : 0 < n ∧ n < m
      · obtain ⟨hn, hnm⟩ := hmn
        have hlt_q : Q * n < Q * m + 1 := by nlinarith
        have hsq_lt : (Q * n) ^ 2 < (Q * m + 1) ^ 2 := Nat.pow_lt_pow_left hlt_q (by decide)
        have hr1 : 0 < (Q * m + 1) ^ 2 - (Q * n) ^ 2 := Nat.sub_pos_of_lt hsq_lt
        have hr2 : 0 < 2 * (Q * m + 1) * (Q * n) := by positivity
        have hassoc : (fun f : ℕ → ℂ =>
            (wTent δ m n : ℂ) * f ((Q * m + 1) ^ 2 - (Q * n) ^ 2) *
              star (f (2 * (Q * m + 1) * (Q * n)))) =
            fun f => (wTent δ m n : ℂ) *
              (f ((Q * m + 1) ^ 2 - (Q * n) ^ 2) * star (f (2 * (Q * m + 1) * (Q * n)))) := by
          ext f; ring
        rw [hassoc, integral_const_mul, (hK _ _ hr1 hr2).1]
      · have hw0 : wTent δ m n = 0 := by simp [wTent, hmn]
        simp [hw0]
    · intro m _
      exact integrable_finsetSum _ (fun n _ => hint_term Q hQ m n)
  have hcast_real : (S.card : ℂ)⁻¹ * ∑ Q ∈ S, ((N : ℂ) ^ 2)⁻¹ *
      ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
        (wTent δ m n : ℂ) *
          (K ((Q * m + 1) ^ 2 - (Q * n) ^ 2) (2 * (Q * m + 1) * (Q * n)) : ℂ) =
      ((((S.card : ℝ)⁻¹ * ∑ Q ∈ S, ((N : ℝ) ^ 2)⁻¹ *
        ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
          wTent δ m n *
            K ((Q * m + 1) ^ 2 - (Q * n) ^ 2) (2 * (Q * m + 1) * (Q * n))) : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hsum_eq, hcast_real, Complex.ofReal_re] at hre_total
  have hSc_inv : 0 < (S.card : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast hS_ne.card_pos)
  have hN2_inv : 0 < ((N : ℝ) ^ 2)⁻¹ := by positivity
  have hsumQ_pos : 0 < ∑ Q ∈ S, ((N : ℝ) ^ 2)⁻¹ *
      ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
        wTent δ m n * K ((Q * m + 1) ^ 2 - (Q * n) ^ 2) (2 * (Q * m + 1) * (Q * n)) := by
    by_contra hle0
    push Not at hle0
    have := mul_nonpos_of_nonneg_of_nonpos hSc_inv.le hle0
    linarith
  have hexQ : ∃ Q ∈ S, 0 < ((N : ℝ) ^ 2)⁻¹ *
      ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
        wTent δ m n * K ((Q * m + 1) ^ 2 - (Q * n) ^ 2) (2 * (Q * m + 1) * (Q * n)) := by
    by_contra hall_le
    push Not at hall_le
    have := Finset.sum_nonpos (fun Q hQ => hall_le Q hQ)
    linarith
  obtain ⟨Q, hQ_mem, hQ_pos_sum⟩ := hexQ
  have hQ1 : 1 ≤ Q := hS_pos Q hQ_mem
  have hsum_pos : 0 < ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
      wTent δ m n * K ((Q * m + 1) ^ 2 - (Q * n) ^ 2) (2 * (Q * m + 1) * (Q * n)) := by
    by_contra hle0
    push Not at hle0
    have := mul_nonpos_of_nonneg_of_nonpos hN2_inv.le hle0
    linarith
  have hex_mn : ∃ m ∈ Finset.Icc 1 N, ∃ n ∈ Finset.Icc 1 N,
      0 < wTent δ m n * K ((Q * m + 1) ^ 2 - (Q * n) ^ 2) (2 * (Q * m + 1) * (Q * n)) := by
    by_contra hall_le
    push Not at hall_le
    have := Finset.sum_nonpos (fun m hm => Finset.sum_nonpos (fun n hn => hall_le m hm n hn))
    linarith
  obtain ⟨m, _, n, _, hpos_mn⟩ := hex_mn
  have hmn : 0 < n ∧ n < m := by
    by_contra hnot
    have hw0 : wTent δ m n = 0 := by simp [wTent, hnot]
    rw [hw0, zero_mul] at hpos_mn
    exact lt_irrefl 0 hpos_mn
  have hK_pos : 0 < K ((Q * m + 1) ^ 2 - (Q * n) ^ 2) (2 * (Q * m + 1) * (Q * n)) := by
    by_contra hKle
    push Not at hKle
    have := mul_nonpos_of_nonneg_of_nonpos (wTent_bounds hδ0 m n).1 hKle
    linarith
  have hlt_q : Q * n < Q * m + 1 := by nlinarith [hmn.1, hmn.2]
  have hsq_lt : (Q * n) ^ 2 < (Q * m + 1) ^ 2 := Nat.pow_lt_pow_left hlt_q (by decide)
  have hr1 : 0 < (Q * m + 1) ^ 2 - (Q * n) ^ 2 := Nat.sub_pos_of_lt hsq_lt
  have hr2 : 0 < 2 * (Q * m + 1) * (Q * n) := by have := hmn.1; positivity
  obtain ⟨d, hd, hA1, hA2⟩ := hhit _ _ hr1 hr2 hK_pos
  have hc1 : c (d * ((Q * m + 1) ^ 2 - (Q * n) ^ 2)) = j₀ := by
    simpa [A, beq_iff_eq] using hA1
  have hc2 : c (d * (2 * (Q * m + 1) * (Q * n))) = j₀ := by
    simpa [A, beq_iff_eq] using hA2
  refine ⟨d * ((Q * m + 1) ^ 2 - (Q * n) ^ 2), d * (2 * (Q * m + 1) * (Q * n)),
    Nat.mul_pos hd hr1, Nat.mul_pos hd hr2, hc1.trans hc2.symm,
    d * ((Q * m + 1) ^ 2 + (Q * n) ^ 2), ?_⟩
  zify [hsq_lt.le]
  ring

end OMA.R_Green23_green_23_R3_H2_R1
