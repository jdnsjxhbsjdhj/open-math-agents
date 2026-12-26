import OMAReductions.R_Green23_green_23_R3_H2_R1
import Mathlib.MeasureTheory.Measure.Prokhorov

-- Step Green23.green_23.R3.H2.R1.H1: hypothesis H1 of reduction Green23.green_23.R3.H2.R1
-- Credit: @justinehler

/-
Proof of the multiplicative Furstenberg-Bochner correspondence (`H1`):
Given a subset `A : ℕ → Bool` with uniform density at least `δ > 0` along a multiplicative
Folner sequence `Φ : ℕ → Finset ℕ` of nonempty positive finite sets, we construct a finite Borel
measure `σ` on `ℕ → ℂ` supported on the compact set `MultChars` of completely multiplicative
unit-modulus functions (extended by `f 0 = 1`) such that:
1. `0 < σ {fun _ => 1}` (with mass at least `(δ / 2) ^ 2`),
2. For all `r, s > 0`, `∫ f, f r * star (f s) ∂σ = (K r s : ℂ)` with `0 ≤ K r s`,
3. Whenever `0 < K r s`, there exists `d > 0` with `A (d * r) = true` and `A (d * s) = true`.

Method:
For each `M ≥ 3`, we build a finite empirical measure `μ M` supported on the finite group of
periodic multiplicative characters `charOf M θ ∈ MultChars` indexed by `θ : primesLT M → Fin M`,
weighted by the normalized squared Fourier sums of `1_A` over the prime-power box `evalExp M`
averaged over a sufficiently invariant Folner set `Φ (N M)`. By finite Fourier orthogonality,
each `μ M` has total mass at most `1`, atom mass at `fun _ => 1` at least `(δ / 2) ^ 2` by
Cauchy-Schwarz and Folner invariance, and nonnegative real correlations `∫ f r * star (f s) d(μ M)`
whose interior pairs factor as `(d * s, d * r)` and whose boundary fraction is `O((Ω(r) + Ω(s)) / M)`.
By compactness of `{ν : FiniteMeasure (ℕ → ℂ) | ν.mass ≤ 1 ∧ ν MultCharsᶜ = 0}` (Prokhorov),
extracting a weak cluster point `σ` immediately yields all conclusions without invoking
Pontryagin duality or Stone-Weierstrass.
-/

open MeasureTheory Filter BoundedContinuousFunction
open scoped BigOperators Topology ENNReal NNReal

namespace OMA.H1_Green23_R3_H2_R1

/- ### Part I: Compactness of the Multiplicative Character Space -/

private def MultChars : Set (ℕ → ℂ) :=
  {f : ℕ → ℂ | f 0 = 1 ∧ (∀ r : ℕ, 0 < r → ‖f r‖ = 1) ∧
    (∀ r s : ℕ, 0 < r → 0 < s → f (r * s) = f r * f s)}

private lemma isClosed_multChars : IsClosed MultChars := by
  have heq : MultChars =
      {f : ℕ → ℂ | f 0 = 1} ∩
      (⋂ r : ℕ, ⋂ (_ : 0 < r), {f : ℕ → ℂ | ‖f r‖ = 1}) ∩
      (⋂ r : ℕ, ⋂ s : ℕ, ⋂ (_ : 0 < r), ⋂ (_ : 0 < s),
        {f : ℕ → ℂ | f (r * s) = f r * f s}) := by
    ext f
    simp [MultChars, and_assoc]
  rw [heq]
  refine ((isClosed_eq (continuous_apply 0) continuous_const).inter ?_).inter ?_
  · exact isClosed_iInter fun r => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply r).norm continuous_const
  · exact isClosed_iInter fun r => isClosed_iInter fun s =>
      isClosed_iInter fun _ => isClosed_iInter fun _ =>
        isClosed_eq (continuous_apply (r * s)) ((continuous_apply r).mul (continuous_apply s))

private lemma isCompact_multChars : IsCompact MultChars := by
  refine IsCompact.of_isClosed_subset
    (isCompact_univ_pi fun _ : ℕ => isCompact_sphere (0 : ℂ) 1)
    isClosed_multChars ?_
  intro f hf r _
  rw [Metric.mem_sphere, dist_zero_right]
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · rw [hf.1, norm_one]
  · exact hf.2.1 r hr

/- ### Part II: Prime-Power Boxes, Modular Shifts, and Boundary Bounds -/

private def primesLT (M : ℕ) : Finset ℕ :=
  (Finset.range M).filter Nat.Prime

private lemma primesLT_card_pos {M : ℕ} (hM : 3 ≤ M) : 1 ≤ (primesLT M).card := by
  have h2 : 2 ∈ primesLT M :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.prime_two⟩
  exact Finset.card_pos.mpr ⟨2, h2⟩

private noncomputable def evalExp (M : ℕ) (e : primesLT M → Fin M) : ℕ :=
  ∏ p : primesLT M, p.1 ^ (e p).val

private lemma evalExp_pos (M : ℕ) (e : primesLT M → Fin M) : 0 < evalExp M e := by
  unfold evalExp
  refine Finset.prod_pos fun p _ => ?_
  have hp : p.1.Prime := (Finset.mem_filter.mp p.2).2
  exact pow_pos hp.pos _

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
    refine Finset.sum_eq_zero fun p _ => ?_
    have hp : p.1.Prime := (Finset.mem_filter.mp p.2).2
    have hne_val : p.1 ≠ q := fun h => hq (h ▸ p.2)
    rw [hp.factorization, Finsupp.single_eq_of_ne hne_val.symm, mul_zero]

private noncomputable def shiftExp {M : ℕ} (hM : 0 < M) (r s : ℕ)
    (b : primesLT M → Fin M) : primesLT M → Fin M :=
  fun p =>
    ⟨((((b p).val : ℤ) + (r.factorization p.1 : ℤ) - (s.factorization p.1 : ℤ)) % (M : ℤ)).toNat,
      by
        have hM_pos : (0 : ℤ) < (M : ℤ) := by exact_mod_cast hM
        have h0 : 0 ≤ (((b p).val : ℤ) + (r.factorization p.1 : ℤ) -
            (s.factorization p.1 : ℤ)) % (M : ℤ) :=
          Int.emod_nonneg _ hM_pos.ne'
        have hlt : (((b p).val : ℤ) + (r.factorization p.1 : ℤ) -
            (s.factorization p.1 : ℤ)) % (M : ℤ) < (M : ℤ) :=
          Int.emod_lt_of_pos _ hM_pos
        omega⟩

private lemma shiftExp_val_int {M : ℕ} (hM : 0 < M) (r s : ℕ)
    (b : primesLT M → Fin M) (p : primesLT M) :
    ((shiftExp hM r s b p).val : ℤ) =
      (((b p).val : ℤ) + (r.factorization p.1 : ℤ) - (s.factorization p.1 : ℤ)) % (M : ℤ) := by
  have hM_ne : (M : ℤ) ≠ 0 := by exact_mod_cast hM.ne'
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ hM_ne)

private lemma shiftExp_iff_dvd {M : ℕ} (hM : 0 < M) (r s : ℕ)
    (b b' : primesLT M → Fin M) :
    (∀ p : primesLT M, (M : ℤ) ∣
      ((r.factorization p.1 : ℤ) - (s.factorization p.1 : ℤ) +
        ((b p).val : ℤ) - ((b' p).val : ℤ))) ↔
      b' = shiftExp hM r s b := by
  constructor
  · intro hdvd
    funext p
    apply Fin.ext
    have hp := hdvd p
    set a : ℤ := ((b p).val : ℤ) + (r.factorization p.1 : ℤ) - (s.factorization p.1 : ℤ)
    have hsub : (M : ℤ) ∣ (a - ((b' p).val : ℤ)) := by
      have heq : a - ((b' p).val : ℤ) =
          (r.factorization p.1 : ℤ) - (s.factorization p.1 : ℤ) +
            ((b p).val : ℤ) - ((b' p).val : ℤ) := by ring
      rwa [heq]
    have hmod : a % (M : ℤ) = ((b' p).val : ℤ) % (M : ℤ) :=
      Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hsub)
    have hb'_mod : ((b' p).val : ℤ) % (M : ℤ) = ((b' p).val : ℤ) :=
      Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast (b' p).isLt)
    have hsh : ((shiftExp hM r s b p).val : ℤ) = a % (M : ℤ) := shiftExp_val_int hM r s b p
    have hint : ((b' p).val : ℤ) = ((shiftExp hM r s b p).val : ℤ) := by
      rw [hsh, hmod, hb'_mod]
    exact_mod_cast hint
  · rintro rfl p
    set a : ℤ := ((b p).val : ℤ) + (r.factorization p.1 : ℤ) - (s.factorization p.1 : ℤ)
    have hsh : ((shiftExp hM r s b p).val : ℤ) = a % (M : ℤ) := shiftExp_val_int hM r s b p
    have heq : (r.factorization p.1 : ℤ) - (s.factorization p.1 : ℤ) +
        ((b p).val : ℤ) - ((shiftExp hM r s b p).val : ℤ) = (M : ℤ) * (a / (M : ℤ)) := by
      rw [hsh]
      have hdiv := Int.emod_add_mul_ediv a (M : ℤ)
      linarith
    rw [heq]
    exact dvd_mul_right (M : ℤ) _

private lemma interior_evalExp_factor {M r s : ℕ} (hM : 0 < M) (hr : 0 < r) (hs : 0 < s)
    (hrM : r < M) (hsM : s < M) (b : primesLT M → Fin M)
    (hlo : ∀ p : primesLT M, s.factorization p.1 ≤ (b p).val)
    (hhi : ∀ p : primesLT M, (b p).val + r.factorization p.1 < M) :
    ∃ w : ℕ, 0 < w ∧ evalExp M b = w * s ∧ evalExp M (shiftExp hM r s b) = w * r := by
  let w : ℕ := ∏ p : primesLT M, p.1 ^ ((b p).val - s.factorization p.1)
  have hw_pos : 0 < w := by
    refine Finset.prod_pos fun p _ => ?_
    have hp : p.1.Prime := (Finset.mem_filter.mp p.2).2
    exact pow_pos hp.pos _
  have hw_fac : ∀ q : ℕ, w.factorization q =
      if hq : q ∈ primesLT M then (b ⟨q, hq⟩).val - s.factorization q else 0 := by
    intro q
    have hne : ∀ p ∈ (Finset.univ : Finset (primesLT M)),
        p.1 ^ ((b p).val - s.factorization p.1) ≠ 0 := by
      intro p _
      have hp : p.1.Prime := (Finset.mem_filter.mp p.2).2
      exact (pow_pos hp.pos _).ne'
    have hw_eq : w = ∏ p ∈ (Finset.univ : Finset (primesLT M)),
        p.1 ^ ((b p).val - s.factorization p.1) := rfl
    rw [hw_eq, Nat.factorization_prod hne]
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
      refine Finset.sum_eq_zero fun p _ => ?_
      have hp : p.1.Prime := (Finset.mem_filter.mp p.2).2
      have hne_val : p.1 ≠ q := fun h => hq (h ▸ p.2)
      rw [hp.factorization, Finsupp.single_eq_of_ne hne_val.symm, mul_zero]
  have hfac_zero_of_not_mem : ∀ {x q : ℕ}, 0 < x → x < M → q ∉ primesLT M →
      x.factorization q = 0 := by
    intro x q hx hxM hq
    by_cases hqp : q.Prime
    · have hq_ge : M ≤ q := by
        by_contra hlt
        push Not at hlt
        exact hq (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hqp⟩)
      have hndvd : ¬ q ∣ x := fun hd =>
        (not_le_of_gt (lt_of_lt_of_le hxM hq_ge)) (Nat.le_of_dvd hx hd)
      exact Nat.factorization_eq_zero_of_not_dvd hndvd
    · exact Nat.factorization_eq_zero_of_not_prime x hqp
  refine ⟨w, hw_pos, ?_, ?_⟩
  · apply Nat.eq_of_factorization_eq (evalExp_pos M b).ne' (Nat.mul_pos hw_pos hs).ne'
    intro q
    rw [Nat.factorization_mul hw_pos.ne' hs.ne', Finsupp.add_apply,
      factorization_evalExp, hw_fac]
    by_cases hq : q ∈ primesLT M
    · rw [dif_pos hq, dif_pos hq]
      have hle : s.factorization q ≤ (b ⟨q, hq⟩).val := hlo ⟨q, hq⟩
      omega
    · rw [dif_neg hq, dif_neg hq, zero_add]
      exact (hfac_zero_of_not_mem hs hsM hq).symm
  · apply Nat.eq_of_factorization_eq (evalExp_pos M _).ne' (Nat.mul_pos hw_pos hr).ne'
    intro q
    rw [Nat.factorization_mul hw_pos.ne' hr.ne', Finsupp.add_apply,
      factorization_evalExp, hw_fac]
    by_cases hq : q ∈ primesLT M
    · rw [dif_pos hq, dif_pos hq]
      have hle : s.factorization q ≤ (b ⟨q, hq⟩).val := hlo ⟨q, hq⟩
      have hlt : (b ⟨q, hq⟩).val + r.factorization q < M := hhi ⟨q, hq⟩
      have hsh : ((shiftExp hM r s b ⟨q, hq⟩).val : ℤ) =
          (((b ⟨q, hq⟩).val : ℤ) + (r.factorization q : ℤ) - (s.factorization q : ℤ)) % (M : ℤ) :=
        shiftExp_val_int hM r s b ⟨q, hq⟩
      have ha_nn : (0 : ℤ) ≤ ((b ⟨q, hq⟩).val : ℤ) + (r.factorization q : ℤ) -
          (s.factorization q : ℤ) := by omega
      have ha_lt : ((b ⟨q, hq⟩).val : ℤ) + (r.factorization q : ℤ) -
          (s.factorization q : ℤ) < (M : ℤ) := by omega
      rw [Int.emod_eq_of_lt ha_nn ha_lt] at hsh
      omega
    · rw [dif_neg hq, dif_neg hq, zero_add]
      exact (hfac_zero_of_not_mem hr hrM hq).symm

private lemma card_fin_lt_le (M k : ℕ) :
    ((Finset.univ : Finset (Fin M)).filter (fun z : Fin M => z.val < k)).card ≤ k := by
  calc
    ((Finset.univ : Finset (Fin M)).filter (fun z : Fin M => z.val < k)).card ≤
        (Finset.range k).card := by
      refine Finset.card_le_card_of_injOn (fun z : Fin M => z.val) ?_ ?_
      · intro z hz
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hz).2
      · intro z₁ _ z₂ _ heq
        exact Fin.ext heq
    _ = k := Finset.card_range k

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

private lemma card_bad_coord_le (P : Finset ℕ) (M : ℕ) (p : P) (k l : ℕ) :
    ((Finset.univ : Finset (P → Fin M)).filter
      (fun e => (e p).val < k ∨ M ≤ (e p).val + l)).card ≤ (k + l) * M ^ (P.card - 1) := by
  let B : Finset (Fin M) := Finset.univ.filter (fun z : Fin M => z.val < k ∨ M ≤ z.val + l)
  let C : P → Finset (Fin M) := fun q => if q = p then B else Finset.univ
  have hC : (Finset.univ.filter (fun e : P → Fin M => (e p).val < k ∨ M ≤ (e p).val + l)) =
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
        refine Finset.prod_congr rfl fun q hq => ?_
        simp [C, (Finset.mem_erase.mp hq).1]
      _ = M ^ ((Finset.univ : Finset P).erase p).card := by simp
      _ = M ^ (P.card - 1) := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_univ, Fintype.card_coe]
  have hB : B.card ≤ k + l := by
    have hsub : B ⊆ (Finset.univ.filter (fun z : Fin M => z.val < k)) ∪
        (Finset.univ.filter (fun z : Fin M => M ≤ z.val + l)) := by
      intro z hz
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      rcases (Finset.mem_filter.mp hz).2 with h1 | h2
      · exact Or.inl ⟨Finset.mem_univ _, h1⟩
      · exact Or.inr ⟨Finset.mem_univ _, h2⟩
    calc
      B.card ≤ ((Finset.univ.filter (fun z : Fin M => z.val < k)) ∪
          (Finset.univ.filter (fun z : Fin M => M ≤ z.val + l))).card :=
        Finset.card_le_card hsub
      _ ≤ (Finset.univ.filter (fun z : Fin M => z.val < k)).card +
          (Finset.univ.filter (fun z : Fin M => M ≤ z.val + l)).card :=
        Finset.card_union_le _ _
      _ ≤ k + l := Nat.add_le_add (card_fin_lt_le M k) (card_fin_ge_sub_le M l)
  rw [hC, Fintype.card_piFinset,
    ← Finset.mul_prod_erase Finset.univ (fun q => (C q).card) (Finset.mem_univ p), hprod]
  simpa [C] using Nat.mul_le_mul_right (M ^ (P.card - 1)) hB

private lemma sum_factorization_primesLT_le {M x : ℕ} (hx : 0 < x) (hxM : x < M) :
    (∑ p : primesLT M, x.factorization p.1) ≤ ∑ p ∈ x.factorization.support, x.factorization p := by
  rw [Finset.univ_eq_attach, Finset.sum_attach (primesLT M) (fun p => x.factorization p)]
  have hsupp_sub : x.factorization.support ⊆ primesLT M := by
    intro p hp
    have hpos : 0 < x.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors (by simpa using hp)
    have hdvd : p ∣ x := Nat.dvd_of_factorization_pos hpos.ne'
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ((Nat.le_of_dvd hx hdvd).trans_lt hxM), hprime⟩
  have heq : ∑ p ∈ primesLT M, x.factorization p =
      ∑ p ∈ x.factorization.support, x.factorization p := by
    symm
    refine Finset.sum_subset hsupp_sub fun p _ hpnot => ?_
    exact Finsupp.notMem_support_iff.mp hpnot
  exact heq.le

private lemma card_boundary_div_le {M r s : ℕ} (hM : 3 ≤ M) (hr : 0 < r) (hs : 0 < s)
    (hrM : r < M) (hsM : s < M) :
    (((Finset.univ : Finset (primesLT M → Fin M)).filter
      (fun b => ¬ ((∀ p : primesLT M, s.factorization p.1 ≤ (b p).val) ∧
        (∀ p : primesLT M, (b p).val + r.factorization p.1 < M)))).card : ℝ) /
      ((M : ℝ) ^ (primesLT M).card) ≤
    (((∑ p ∈ s.factorization.support, s.factorization p) +
      (∑ p ∈ r.factorization.support, r.factorization p) : ℕ) : ℝ) / (M : ℝ) := by
  let Bad : Finset (primesLT M → Fin M) :=
    Finset.univ.filter (fun b => ¬ ((∀ p : primesLT M, s.factorization p.1 ≤ (b p).val) ∧
      (∀ p : primesLT M, (b p).val + r.factorization p.1 < M)))
  let F : primesLT M → Finset (primesLT M → Fin M) :=
    fun p => Finset.univ.filter
      (fun b => (b p).val < s.factorization p.1 ∨ M ≤ (b p).val + r.factorization p.1)
  have hsub : Bad ⊆ Finset.univ.biUnion F := by
    intro b hb
    have hnot := (Finset.mem_filter.mp hb).2
    rw [not_and_or] at hnot
    push Not at hnot
    rcases hnot with ⟨p, hp⟩ | ⟨p, hp⟩
    · exact Finset.mem_biUnion.mpr
        ⟨p, Finset.mem_univ p, Finset.mem_filter.mpr ⟨Finset.mem_univ b, Or.inl hp⟩⟩
    · exact Finset.mem_biUnion.mpr
        ⟨p, Finset.mem_univ p, Finset.mem_filter.mpr ⟨Finset.mem_univ b, Or.inr hp⟩⟩
  have hbad_le : Bad.card ≤
      ((∑ p ∈ s.factorization.support, s.factorization p) +
        (∑ p ∈ r.factorization.support, r.factorization p)) * M ^ ((primesLT M).card - 1) := by
    calc
      Bad.card ≤ (Finset.univ.biUnion F).card := Finset.card_le_card hsub
      _ ≤ ∑ p : primesLT M, (F p).card := Finset.card_biUnion_le
      _ ≤ ∑ p : primesLT M, (s.factorization p.1 + r.factorization p.1) *
            M ^ ((primesLT M).card - 1) :=
        Finset.sum_le_sum fun p _ =>
          card_bad_coord_le (primesLT M) M p (s.factorization p.1) (r.factorization p.1)
      _ = (∑ p : primesLT M, (s.factorization p.1 + r.factorization p.1)) *
            M ^ ((primesLT M).card - 1) := by rw [Finset.sum_mul]
      _ = ((∑ p : primesLT M, s.factorization p.1) +
            (∑ p : primesLT M, r.factorization p.1)) * M ^ ((primesLT M).card - 1) := by
        rw [Finset.sum_add_distrib]
      _ ≤ ((∑ p ∈ s.factorization.support, s.factorization p) +
            (∑ p ∈ r.factorization.support, r.factorization p)) * M ^ ((primesLT M).card - 1) :=
        Nat.mul_le_mul_right _
          (Nat.add_le_add (sum_factorization_primesLT_le hs hsM)
            (sum_factorization_primesLT_le hr hrM))
  have hc_pos : 1 ≤ (primesLT M).card := primesLT_card_pos hM
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hpow_pos : (0 : ℝ) < (M : ℝ) ^ ((primesLT M).card - 1) := pow_pos hM_pos _
  have hpow_eq : (M : ℝ) ^ (primesLT M).card =
      (M : ℝ) ^ ((primesLT M).card - 1) * (M : ℝ) := by
    rw [← pow_succ, Nat.sub_add_cancel hc_pos]
  have hnum_le : (Bad.card : ℝ) ≤
      (((∑ p ∈ s.factorization.support, s.factorization p) +
        (∑ p ∈ r.factorization.support, r.factorization p) : ℕ) : ℝ) *
        (M : ℝ) ^ ((primesLT M).card - 1) := by
    exact_mod_cast hbad_le
  change (Bad.card : ℝ) / ((M : ℝ) ^ (primesLT M).card) ≤ _
  rw [hpow_eq]
  calc
    (Bad.card : ℝ) / ((M : ℝ) ^ ((primesLT M).card - 1) * (M : ℝ)) ≤
        ((((∑ p ∈ s.factorization.support, s.factorization p) +
          (∑ p ∈ r.factorization.support, r.factorization p) : ℕ) : ℝ) *
          (M : ℝ) ^ ((primesLT M).card - 1)) /
          ((M : ℝ) ^ ((primesLT M).card - 1) * (M : ℝ)) :=
      div_le_div_of_nonneg_right hnum_le (mul_pos hpow_pos hM_pos).le
    _ = (((∑ p ∈ s.factorization.support, s.factorization p) +
          (∑ p ∈ r.factorization.support, r.factorization p) : ℕ) : ℝ) / (M : ℝ) := by
      field_simp [hpow_pos.ne', hM_pos.ne']

/- ### Part III: Discrete Multiplicative Characters and Finite Fourier Orthogonality -/

private noncomputable def rootUnity (M : ℕ) (a : ℤ) : ℂ :=
  Complex.exp (((2 * Real.pi * (a : ℝ) / (M : ℝ) : ℝ) : ℂ) * Complex.I)

private lemma norm_rootUnity (M : ℕ) (a : ℤ) : ‖rootUnity M a‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private lemma rootUnity_zero (M : ℕ) : rootUnity M 0 = 1 := by
  simp [rootUnity]

private lemma rootUnity_add (M : ℕ) (a b : ℤ) :
    rootUnity M (a + b) = rootUnity M a * rootUnity M b := by
  unfold rootUnity
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma star_rootUnity (M : ℕ) (a : ℤ) : star (rootUnity M a) = rootUnity M (-a) := by
  unfold rootUnity
  rw [RCLike.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, Int.cast_neg]
  push_cast
  ring

private lemma rootUnity_nat_mul (M : ℕ) (t : ℕ) (d : ℤ) :
    rootUnity M ((t : ℤ) * d) = (rootUnity M d) ^ t := by
  unfold rootUnity
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private lemma rootUnity_pow_eq_one {M : ℕ} (hM : 0 < M) (d : ℤ) :
    (rootUnity M d) ^ M = 1 := by
  unfold rootUnity
  rw [← Complex.exp_nat_mul]
  have hM_ne : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have hexp : (M : ℂ) * ((((2 * Real.pi * (d : ℝ) / (M : ℝ) : ℝ) : ℂ)) * Complex.I) =
      (d : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    field_simp [hM_ne]
  rw [hexp]
  exact Complex.exp_int_mul_two_pi_mul_I d

private lemma rootUnity_eq_one_iff {M : ℕ} (hM : 0 < M) (d : ℤ) :
    rootUnity M d = 1 ↔ (M : ℤ) ∣ d := by
  unfold rootUnity
  rw [Complex.exp_eq_one_iff]
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hpi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  constructor
  · rintro ⟨k, hk⟩
    have hre : 2 * Real.pi * (d : ℝ) / (M : ℝ) = (k : ℝ) * (2 * Real.pi) := by
      have him := congrArg Complex.im hk
      simp at him
      linarith
    have hd_real : (d : ℝ) = ((M : ℤ) * k : ℤ) := by
      have h1 : 2 * Real.pi * (d : ℝ) = (k : ℝ) * (2 * Real.pi) * (M : ℝ) := by
        exact (div_eq_iff hM_pos.ne').mp hre
      have h2 : (d : ℝ) = (M : ℝ) * (k : ℝ) := by
        apply mul_left_cancel₀ hpi_pos.ne'
        linarith
      push_cast
      exact h2
    exact ⟨k, by exact_mod_cast hd_real⟩
  · rintro ⟨k, rfl⟩
    refine ⟨k, ?_⟩
    have hM_ne : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
    push_cast
    field_simp [hM_ne]

private lemma sum_fin_rootUnity {M : ℕ} (hM : 0 < M) (d : ℤ) :
    (∑ t : Fin M, rootUnity M ((t.val : ℤ) * d)) =
      if (M : ℤ) ∣ d then (M : ℂ) else 0 := by
  have hsum : (∑ t : Fin M, rootUnity M ((t.val : ℤ) * d)) =
      ∑ t ∈ Finset.range M, (rootUnity M d) ^ t := by
    rw [Fin.sum_univ_eq_sum_range (fun t : ℕ => rootUnity M ((t : ℤ) * d)) M]
    refine Finset.sum_congr rfl fun t _ => rootUnity_nat_mul M t d
  rw [hsum]
  by_cases hd : (M : ℤ) ∣ d
  · rw [if_pos hd, (rootUnity_eq_one_iff hM d).mpr hd]
    simp
  · rw [if_neg hd]
    have hne : rootUnity M d ≠ 1 := fun h => hd ((rootUnity_eq_one_iff hM d).mp h)
    rw [geom_sum_eq hne, rootUnity_pow_eq_one hM d, sub_self, zero_div]

private noncomputable def charOf (M : ℕ) (θ : primesLT M → Fin M) (n : ℕ) : ℂ :=
  if n = 0 then 1
  else ∏ p : primesLT M, rootUnity M (((θ p).val : ℤ) * (n.factorization p.1 : ℤ))

private lemma charOf_mem_multChars (M : ℕ) (θ : primesLT M → Fin M) :
    charOf M θ ∈ MultChars := by
  refine ⟨by simp [charOf], ?_, ?_⟩
  · intro r hr
    simp only [charOf, hr.ne', ite_false, norm_prod]
    exact Finset.prod_eq_one fun p _ => norm_rootUnity M _
  · intro r s hr hs
    simp only [charOf, (Nat.mul_pos hr hs).ne', hr.ne', hs.ne', ite_false]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [Nat.factorization_mul hr.ne' hs.ne', Finsupp.add_apply, ← rootUnity_add]
    congr 1
    push_cast
    ring

private lemma charOf_zero_eq_one {M : ℕ} (hM : 0 < M) :
    charOf M (fun _ => ⟨0, hM⟩) = fun _ => (1 : ℂ) := by
  funext n
  unfold charOf
  split_ifs
  · rfl
  · exact Finset.prod_eq_one fun p _ => by simp [rootUnity_zero]

private lemma charOf_one (M : ℕ) (θ : primesLT M → Fin M) : charOf M θ 1 = 1 := by
  unfold charOf
  simp [rootUnity_zero]

private lemma charOf_evalExp (M : ℕ) (θ b : primesLT M → Fin M) :
    charOf M θ (evalExp M b) =
      ∏ p : primesLT M, rootUnity M (((θ p).val : ℤ) * ((b p).val : ℤ)) := by
  unfold charOf
  rw [if_neg (evalExp_pos M b).ne']
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [factorization_evalExp, dif_pos p.2]

private lemma sum_charOf_ortho {M : ℕ} (hM : 0 < M) {r s : ℕ} (hr : 0 < r) (hs : 0 < s)
    (b b' : primesLT M → Fin M) :
    (∑ θ : primesLT M → Fin M,
      charOf M θ r * star (charOf M θ s) *
      charOf M θ (evalExp M b) * star (charOf M θ (evalExp M b'))) =
    if b' = shiftExp hM r s b then (M : ℂ) ^ (primesLT M).card else 0 := by
  let d : primesLT M → ℤ := fun p =>
    (r.factorization p.1 : ℤ) - (s.factorization p.1 : ℤ) +
      ((b p).val : ℤ) - ((b' p).val : ℤ)
  have hterm : ∀ θ : primesLT M → Fin M,
      charOf M θ r * star (charOf M θ s) *
        charOf M θ (evalExp M b) * star (charOf M θ (evalExp M b')) =
      ∏ p : primesLT M, rootUnity M (((θ p).val : ℤ) * d p) := by
    intro θ
    rw [charOf_evalExp, charOf_evalExp]
    unfold charOf
    rw [if_neg hr.ne', if_neg hs.ne']
    rw [star_prod, star_prod]
    simp only [star_rootUnity]
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [← rootUnity_add, ← rootUnity_add, ← rootUnity_add]
    congr 1
    dsimp [d]
    ring
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun (p : primesLT M) (t : Fin M) => rootUnity M ((t.val : ℤ) * d p))]
  simp_rw [sum_fin_rootUnity hM]
  by_cases h : ∀ p : primesLT M, (M : ℤ) ∣ d p
  · have hb' : b' = shiftExp hM r s b := (shiftExp_iff_dvd hM r s b b').mp h
    rw [if_pos hb']
    calc
      (∏ p : primesLT M, if (M : ℤ) ∣ d p then (M : ℂ) else 0) =
          ∏ _p : primesLT M, (M : ℂ) := Finset.prod_congr rfl fun p _ => if_pos (h p)
      _ = (M : ℂ) ^ (primesLT M).card := by simp
  · have hb' : b' ≠ shiftExp hM r s b := fun heq => h ((shiftExp_iff_dvd hM r s b b').mpr heq)
    rw [if_neg hb']
    push Not at h
    obtain ⟨p₀, hp₀⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ p₀) (if_neg hp₀)

/- ### Part IV: Empirical Weights, Correlations, and Folner Lower Bound -/

private def indA (A : ℕ → Bool) (x : ℕ) : ℝ :=
  if A x = true then 1 else 0

private lemma indA_nonneg (A : ℕ → Bool) (x : ℕ) : 0 ≤ indA A x := by
  unfold indA
  split_ifs <;> norm_num

private lemma indA_le_one (A : ℕ → Bool) (x : ℕ) : indA A x ≤ 1 := by
  unfold indA
  split_ifs <;> norm_num

private noncomputable def fourierSum (A : ℕ → Bool) (M : ℕ) (n : ℕ)
    (θ : primesLT M → Fin M) : ℂ :=
  ∑ b : primesLT M → Fin M, (indA A (n * evalExp M b) : ℂ) * charOf M θ (evalExp M b)

private noncomputable def empWeight (A : ℕ → Bool) (M : ℕ) (S : Finset ℕ)
    (θ : primesLT M → Fin M) : ℝ :=
  ((S.card : ℝ) * ((M : ℝ) ^ (primesLT M).card) ^ 2)⁻¹ *
    ∑ n ∈ S, ‖fourierSum A M n θ‖ ^ 2

private lemma empWeight_nonneg (A : ℕ → Bool) (M : ℕ) (S : Finset ℕ)
    (θ : primesLT M → Fin M) : 0 ≤ empWeight A M S θ := by
  unfold empWeight
  positivity

private lemma norm_sq_eq_mul_star (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
  rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma sum_empWeight_mul_char (A : ℕ → Bool) {M : ℕ} (hM : 0 < M)
    {S : Finset ℕ} (hS : S.Nonempty) {r s : ℕ} (hr : 0 < r) (hs : 0 < s) :
    (∑ θ : primesLT M → Fin M, (empWeight A M S θ : ℂ) * charOf M θ r * star (charOf M θ s)) =
      ((((S.card : ℝ) * (M : ℝ) ^ (primesLT M).card)⁻¹ *
        ∑ n ∈ S, ∑ b : primesLT M → Fin M,
          indA A (n * evalExp M b) * indA A (n * evalExp M (shiftExp hM r s b)) : ℝ) : ℂ) := by
  have hCM_ne : ((M : ℂ) ^ (primesLT M).card) ≠ 0 := by
    have hM_ne : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
    exact pow_ne_zero _ hM_ne
  have hSc_ne : (S.card : ℂ) ≠ 0 := by exact_mod_cast hS.card_pos.ne'
  have hinner : ∀ n ∈ S,
      (∑ θ : primesLT M → Fin M,
        ((‖fourierSum A M n θ‖ ^ 2 : ℝ) : ℂ) * charOf M θ r * star (charOf M θ s)) =
      ((M : ℂ) ^ (primesLT M).card) *
        ∑ b : primesLT M → Fin M,
          ((indA A (n * evalExp M b) *
            indA A (n * evalExp M (shiftExp hM r s b)) : ℝ) : ℂ) := by
    intro n _
    have hexp : ∀ θ : primesLT M → Fin M,
        ((‖fourierSum A M n θ‖ ^ 2 : ℝ) : ℂ) * charOf M θ r * star (charOf M θ s) =
        ∑ b : primesLT M → Fin M, ∑ b' : primesLT M → Fin M,
          ((indA A (n * evalExp M b) * indA A (n * evalExp M b') : ℝ) : ℂ) *
            (charOf M θ r * star (charOf M θ s) *
              charOf M θ (evalExp M b) * star (charOf M θ (evalExp M b'))) := by
      intro θ
      rw [norm_sq_eq_mul_star]
      unfold fourierSum
      rw [star_sum, Finset.sum_mul_sum, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b' _ => ?_
      simp only [star_mul', RCLike.star_def, Complex.conj_ofReal, Complex.ofReal_mul]
      ring
    simp_rw [hexp]
    rw [Finset.sum_comm]
    calc
      (∑ b : primesLT M → Fin M, ∑ θ : primesLT M → Fin M, ∑ b' : primesLT M → Fin M,
          ((indA A (n * evalExp M b) * indA A (n * evalExp M b') : ℝ) : ℂ) *
            (charOf M θ r * star (charOf M θ s) *
              charOf M θ (evalExp M b) * star (charOf M θ (evalExp M b')))) =
        ∑ b : primesLT M → Fin M, ∑ b' : primesLT M → Fin M,
          ((indA A (n * evalExp M b) * indA A (n * evalExp M b') : ℝ) : ℂ) *
            (∑ θ : primesLT M → Fin M,
              charOf M θ r * star (charOf M θ s) *
                charOf M θ (evalExp M b) * star (charOf M θ (evalExp M b'))) := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b' _ => ?_
        rw [← Finset.mul_sum]
      _ = ∑ b : primesLT M → Fin M, ∑ b' : primesLT M → Fin M,
            ((indA A (n * evalExp M b) * indA A (n * evalExp M b') : ℝ) : ℂ) *
              (if b' = shiftExp hM r s b then (M : ℂ) ^ (primesLT M).card else 0) := by
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => ?_
        rw [sum_charOf_ortho hM hr hs b b']
      _ = ∑ b : primesLT M → Fin M,
            ((indA A (n * evalExp M b) *
              indA A (n * evalExp M (shiftExp hM r s b)) : ℝ) : ℂ) *
              ((M : ℂ) ^ (primesLT M).card) := by
        refine Finset.sum_congr rfl fun b _ => ?_
        simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      _ = ((M : ℂ) ^ (primesLT M).card) *
            ∑ b : primesLT M → Fin M,
              ((indA A (n * evalExp M b) *
                indA A (n * evalExp M (shiftExp hM r s b)) : ℝ) : ℂ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => mul_comm _ _
  unfold empWeight
  have hrewrite :
      (∑ θ : primesLT M → Fin M,
        ((((S.card : ℝ) * ((M : ℝ) ^ (primesLT M).card) ^ 2)⁻¹ *
          ∑ n ∈ S, ‖fourierSum A M n θ‖ ^ 2 : ℝ) : ℂ) *
          charOf M θ r * star (charOf M θ s)) =
      (((S.card : ℂ) * ((M : ℂ) ^ (primesLT M).card) ^ 2)⁻¹) *
        ∑ n ∈ S, ∑ θ : primesLT M → Fin M,
          ((‖fourierSum A M n θ‖ ^ 2 : ℝ) : ℂ) * charOf M θ r * star (charOf M θ s) := by
    calc
      (∑ θ : primesLT M → Fin M,
          ((((S.card : ℝ) * ((M : ℝ) ^ (primesLT M).card) ^ 2)⁻¹ *
            ∑ n ∈ S, ‖fourierSum A M n θ‖ ^ 2 : ℝ) : ℂ) *
            charOf M θ r * star (charOf M θ s)) =
        ∑ θ : primesLT M → Fin M, ∑ n ∈ S,
          ((S.card : ℂ) * ((M : ℂ) ^ (primesLT M).card) ^ 2)⁻¹ *
            (((‖fourierSum A M n θ‖ ^ 2 : ℝ) : ℂ) * charOf M θ r * star (charOf M θ s)) := by
        refine Finset.sum_congr rfl fun θ _ => ?_
        simp only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow,
          Complex.ofReal_natCast, Complex.ofReal_sum]
        rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun n _ => by ring
      _ = ∑ n ∈ S, ∑ θ : primesLT M → Fin M,
            ((S.card : ℂ) * ((M : ℂ) ^ (primesLT M).card) ^ 2)⁻¹ *
              (((‖fourierSum A M n θ‖ ^ 2 : ℝ) : ℂ) * charOf M θ r * star (charOf M θ s)) :=
        Finset.sum_comm
      _ = (((S.card : ℂ) * ((M : ℂ) ^ (primesLT M).card) ^ 2)⁻¹) *
            ∑ n ∈ S, ∑ θ : primesLT M → Fin M,
              ((‖fourierSum A M n θ‖ ^ 2 : ℝ) : ℂ) * charOf M θ r * star (charOf M θ s) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => (Finset.mul_sum ..).symm
  rw [hrewrite]
  have hsum_eq :
      (∑ n ∈ S, ∑ θ : primesLT M → Fin M,
        ((‖fourierSum A M n θ‖ ^ 2 : ℝ) : ℂ) * charOf M θ r * star (charOf M θ s)) =
      ((M : ℂ) ^ (primesLT M).card) *
        ∑ n ∈ S, ∑ b : primesLT M → Fin M,
          ((indA A (n * evalExp M b) *
            indA A (n * evalExp M (shiftExp hM r s b)) : ℝ) : ℂ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl hinner
  rw [hsum_eq]
  push_cast
  have hcancel :
      ((S.card : ℂ) * ((M : ℂ) ^ (primesLT M).card) ^ 2)⁻¹ * ((M : ℂ) ^ (primesLT M).card) =
        ((S.card : ℂ) * (M : ℂ) ^ (primesLT M).card)⁻¹ := by
    field_simp [hSc_ne, hCM_ne]
  rw [← mul_assoc, hcancel]

private lemma sum_empWeight_le_one (A : ℕ → Bool) {M : ℕ} (hM : 0 < M)
    {S : Finset ℕ} (hS : S.Nonempty) :
    (∑ θ : primesLT M → Fin M, empWeight A M S θ) ≤ 1 := by
  have h := congrArg Complex.re (sum_empWeight_mul_char A hM hS Nat.one_pos Nat.one_pos)
  simp only [charOf_one, star_one, mul_one, ← Complex.ofReal_sum, Complex.ofReal_re] at h
  rw [h]
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hCM_pos : (0 : ℝ) < (M : ℝ) ^ (primesLT M).card := pow_pos hM_pos _
  have hSc_pos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hS.card_pos
  have hden_pos : (0 : ℝ) < (S.card : ℝ) * (M : ℝ) ^ (primesLT M).card :=
    mul_pos hSc_pos hCM_pos
  rw [inv_mul_le_iff₀ hden_pos, mul_one]
  calc
    (∑ n ∈ S, ∑ b : primesLT M → Fin M,
        indA A (n * evalExp M b) * indA A (n * evalExp M (shiftExp hM 1 1 b))) ≤
      ∑ _n ∈ S, ∑ _b : primesLT M → Fin M, (1 : ℝ) := by
      refine Finset.sum_le_sum fun n _ => Finset.sum_le_sum fun b _ => ?_
      have h1 := indA_nonneg A (n * evalExp M b)
      have h2 := indA_le_one A (n * evalExp M b)
      have h3 := indA_nonneg A (n * evalExp M (shiftExp hM 1 1 b))
      have h4 := indA_le_one A (n * evalExp M (shiftExp hM 1 1 b))
      nlinarith
    _ = (S.card : ℝ) * (M : ℝ) ^ (primesLT M).card := by
      simp [Fintype.card_pi]

private lemma folner_mul_density_ge (A : ℕ → Bool) {S : Finset ℕ} (hS : S.Nonempty)
    {u : ℕ} (hu : 0 < u) :
    ((S.filter (fun n => A n = true)).card : ℝ) / (S.card : ℝ) -
      ((S.filter (fun n => u * n ∉ S)).card : ℝ) / (S.card : ℝ) ≤
    (S.card : ℝ)⁻¹ * ∑ n ∈ S, indA A (n * u) := by
  have hSc_pos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hS.card_pos
  have hsum_eq : (∑ n ∈ S, indA A (n * u)) =
      ((S.filter (fun n => A (n * u) = true)).card : ℝ) := by
    simp [indA]
  rw [hsum_eq, ← sub_div, inv_mul_eq_div]
  refine div_le_div_of_nonneg_right ?_ hSc_pos.le
  have hnat : (S.filter (fun n => A n = true)).card ≤
      (S.filter (fun n => A (n * u) = true)).card +
        (S.filter (fun n => u * n ∉ S)).card := by
    let T : Finset ℕ := S.image (fun n => u * n)
    have hinj : Function.Injective (fun n : ℕ => u * n) := mul_right_injective₀ hu.ne'
    have hT_card : T.card = S.card := Finset.card_image_of_injective S hinj
    have hA_eq : (S.filter (fun n => A (n * u) = true)).card =
        (T.filter (fun m => A m = true)).card := by
      have himg : T.filter (fun m => A m = true) =
          (S.filter (fun n => A (n * u) = true)).image (fun n => u * n) := by
        ext m
        simp only [T, Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨⟨n, hnS, rfl⟩, hA⟩
          exact ⟨n, ⟨hnS, by simpa [mul_comm] using hA⟩, rfl⟩
        · rintro ⟨n, ⟨hnS, hA⟩, rfl⟩
          exact ⟨⟨n, hnS, rfl⟩, by simpa [mul_comm] using hA⟩
      rw [himg, Finset.card_image_of_injective _ hinj]
    have hsdiff_eq : (S.filter (fun n => u * n ∉ S)).card = (T \ S).card := by
      have himg : T \ S = (S.filter (fun n => u * n ∉ S)).image (fun n => u * n) := by
        ext m
        simp only [T, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨⟨n, hnS, rfl⟩, hnot⟩
          exact ⟨n, ⟨hnS, hnot⟩, rfl⟩
        · rintro ⟨n, ⟨hnS, hnot⟩, rfl⟩
          exact ⟨⟨n, hnS, rfl⟩, hnot⟩
      rw [himg, Finset.card_image_of_injective _ hinj]
    have hsym_sdiff : (S \ T).card = (T \ S).card := by
      have h1 := Finset.card_sdiff_add_card_inter S T
      have h2 := Finset.card_sdiff_add_card_inter T S
      rw [Finset.inter_comm] at h2
      omega
    have hsub : S.filter (fun n => A n = true) ⊆
        (T.filter (fun m => A m = true)) ∪ (S \ T) := by
      intro m hm
      obtain ⟨hmS, hmA⟩ := Finset.mem_filter.mp hm
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
      by_cases hmT : m ∈ T
      · exact Or.inl ⟨hmT, hmA⟩
      · exact Or.inr ⟨hmS, hmT⟩
    calc
      (S.filter (fun n => A n = true)).card ≤
          ((T.filter (fun m => A m = true)) ∪ (S \ T)).card := Finset.card_le_card hsub
      _ ≤ (T.filter (fun m => A m = true)).card + (S \ T).card := Finset.card_union_le _ _
      _ = (S.filter (fun n => A (n * u) = true)).card +
            (S.filter (fun n => u * n ∉ S)).card := by rw [hA_eq, hsym_sdiff, hsdiff_eq]
  have hcast : ((S.filter (fun n => A n = true)).card : ℝ) ≤
      ((S.filter (fun n => A (n * u) = true)).card : ℝ) +
        ((S.filter (fun n => u * n ∉ S)).card : ℝ) := by
    exact_mod_cast hnat
  linarith

private lemma empWeight_zero_ge (A : ℕ → Bool) {M : ℕ} (hM : 0 < M)
    {S : Finset ℕ} (hS : S.Nonempty) {δ : ℝ} (hδ : 0 < δ)
    (hdens : δ ≤ ((S.filter (fun n => A n = true)).card : ℝ) / (S.card : ℝ))
    (hfol : ∀ b : primesLT M → Fin M,
      ((S.filter (fun n => evalExp M b * n ∉ S)).card : ℝ) / (S.card : ℝ) ≤ δ / 2) :
    (δ / 2) ^ 2 ≤ empWeight A M S (fun _ => ⟨0, hM⟩) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hCM_pos : (0 : ℝ) < (M : ℝ) ^ (primesLT M).card := pow_pos hM_pos _
  have hSc_pos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hS.card_pos
  let X : ℕ → ℝ := fun n => ∑ b : primesLT M → Fin M, indA A (n * evalExp M b)
  have hnorm_eq : ∀ n : ℕ, ‖fourierSum A M n (fun _ => ⟨0, hM⟩)‖ = X n := by
    intro n
    have hf_eq : fourierSum A M n (fun _ => ⟨0, hM⟩) = (X n : ℂ) := by
      unfold fourierSum X
      rw [charOf_zero_eq_one hM]
      simp
    rw [hf_eq, Complex.norm_real, Real.norm_of_nonneg
      (Finset.sum_nonneg fun b _ => indA_nonneg A _)]
  have havg_ge : δ / 2 ≤ ((S.card : ℝ) * (M : ℝ) ^ (primesLT M).card)⁻¹ * ∑ n ∈ S, X n := by
    have hswap : ((S.card : ℝ) * (M : ℝ) ^ (primesLT M).card)⁻¹ * ∑ n ∈ S, X n =
        ((M : ℝ) ^ (primesLT M).card)⁻¹ *
          ∑ b : primesLT M → Fin M, ((S.card : ℝ)⁻¹ * ∑ n ∈ S, indA A (n * evalExp M b)) := by
      dsimp [X]
      rw [Finset.sum_comm, ← Finset.mul_sum, mul_inv, mul_comm ((S.card : ℝ)⁻¹), mul_assoc]
    rw [hswap, le_inv_mul_iff₀ hCM_pos]
    calc
      (M : ℝ) ^ (primesLT M).card * (δ / 2) =
          ∑ _b : primesLT M → Fin M, (δ / 2) := by
        simp [Fintype.card_pi]
      _ ≤ ∑ b : primesLT M → Fin M, ((S.card : ℝ)⁻¹ * ∑ n ∈ S, indA A (n * evalExp M b)) := by
        refine Finset.sum_le_sum fun b _ => ?_
        have hf1 := folner_mul_density_ge A hS (evalExp_pos M b)
        have hf2 := hfol b
        linarith
  have hcs : ((S.card : ℝ)⁻¹ * ∑ n ∈ S, X n) ^ 2 ≤ (S.card : ℝ)⁻¹ * ∑ n ∈ S, (X n) ^ 2 := by
    have hsq : (∑ n ∈ S, X n) ^ 2 ≤ (S.card : ℝ) * ∑ n ∈ S, (X n) ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    rw [mul_pow, inv_pow]
    have h1 : ((S.card : ℝ) ^ 2)⁻¹ * (∑ n ∈ S, X n) ^ 2 ≤
        ((S.card : ℝ) ^ 2)⁻¹ * ((S.card : ℝ) * ∑ n ∈ S, (X n) ^ 2) :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    have h2 : ((S.card : ℝ) ^ 2)⁻¹ * ((S.card : ℝ) * ∑ n ∈ S, (X n) ^ 2) =
        (S.card : ℝ)⁻¹ * ∑ n ∈ S, (X n) ^ 2 := by
      field_simp [hSc_pos.ne']
    linarith
  calc
    (δ / 2) ^ 2 ≤ (((S.card : ℝ) * (M : ℝ) ^ (primesLT M).card)⁻¹ * ∑ n ∈ S, X n) ^ 2 :=
      pow_le_pow_left₀ (by positivity) havg_ge 2
    _ = (((M : ℝ) ^ (primesLT M).card) ^ 2)⁻¹ * ((S.card : ℝ)⁻¹ * ∑ n ∈ S, X n) ^ 2 := by
      rw [mul_inv, mul_comm ((S.card : ℝ)⁻¹), mul_assoc, mul_pow, inv_pow]
    _ ≤ (((M : ℝ) ^ (primesLT M).card) ^ 2)⁻¹ * ((S.card : ℝ)⁻¹ * ∑ n ∈ S, (X n) ^ 2) :=
      mul_le_mul_of_nonneg_left hcs (by positivity)
    _ = empWeight A M S (fun _ => ⟨0, hM⟩) := by
      unfold empWeight
      simp_rw [hnorm_eq]
      rw [mul_inv]
      ring

/- ### Part V: Empirical Finite Measures and Bounded Continuous Test Functions -/

private noncomputable def empMeasureRaw (A : ℕ → Bool) (M : ℕ) (S : Finset ℕ) :
    Measure (ℕ → ℂ) :=
  ∑ θ : primesLT M → Fin M,
    ENNReal.ofReal (empWeight A M S θ) • Measure.dirac (charOf M θ)

private lemma empMeasureRaw_univ_le_one (A : ℕ → Bool) {M : ℕ} (hM : 0 < M)
    {S : Finset ℕ} (hS : S.Nonempty) :
    empMeasureRaw A M S Set.univ ≤ 1 := by
  unfold empMeasureRaw
  rw [Measure.finsetSum_apply]
  simp only [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun θ _ => empWeight_nonneg A M S θ)]
  exact (ENNReal.ofReal_le_ofReal (sum_empWeight_le_one A hM hS)).trans_eq ENNReal.ofReal_one

private lemma empMeasureRaw_compl_multChars (A : ℕ → Bool) (M : ℕ) (S : Finset ℕ) :
    empMeasureRaw A M S MultCharsᶜ = 0 := by
  unfold empMeasureRaw
  rw [Measure.finsetSum_apply]
  refine Finset.sum_eq_zero fun θ _ => ?_
  simp only [Measure.smul_apply, smul_eq_mul]
  have hmem : charOf M θ ∉ MultCharsᶜ := Set.notMem_compl_iff.mpr (charOf_mem_multChars M θ)
  rw [Measure.dirac_apply' _ isClosed_multChars.measurableSet.compl,
    Set.indicator_of_notMem hmem, mul_zero]

private noncomputable def empFiniteMeasure (A : ℕ → Bool) {M : ℕ} (hM : 0 < M)
    {S : Finset ℕ} (hS : S.Nonempty) : FiniteMeasure (ℕ → ℂ) :=
  ⟨empMeasureRaw A M S, ⟨(empMeasureRaw_univ_le_one A hM hS).trans_lt ENNReal.one_lt_top⟩⟩

private lemma empFiniteMeasure_mem_compact (A : ℕ → Bool) {M : ℕ} (hM : 0 < M)
    {S : Finset ℕ} (hS : S.Nonempty) :
    empFiniteMeasure A hM hS ∈ {ν : FiniteMeasure (ℕ → ℂ) | ν.mass ≤ 1 ∧ ν MultCharsᶜ = 0} := by
  refine ⟨?_, ?_⟩
  · change (empMeasureRaw A M S Set.univ).toNNReal ≤ 1
    rw [← ENNReal.toNNReal_one]
    exact ENNReal.toNNReal_mono ENNReal.one_ne_top (empMeasureRaw_univ_le_one A hM hS)
  · rw [FiniteMeasure.null_iff_toMeasure_null]
    exact empMeasureRaw_compl_multChars A M S

private lemma integral_empMeasureRaw {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (A : ℕ → Bool) (M : ℕ) (S : Finset ℕ) (F : (ℕ → ℂ) → E) :
    ∫ f, F f ∂(empMeasureRaw A M S) =
      ∑ θ : primesLT M → Fin M, empWeight A M S θ • F (charOf M θ) := by
  unfold empMeasureRaw
  rw [integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun θ _ => ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (empWeight_nonneg A M S θ)]
  · intro θ _
    exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

private noncomputable def clampC (z : ℂ) : ℂ :=
  ((max (1 : ℝ) ‖z‖)⁻¹ : ℝ) • z

private lemma continuous_clampC : Continuous clampC := by
  unfold clampC
  have hmax : Continuous (fun z : ℂ => max (1 : ℝ) ‖z‖) :=
    continuous_const.max continuous_norm
  refine Continuous.smul (Continuous.inv₀ hmax fun z => ?_) continuous_id
  have h1 : (1 : ℝ) ≤ max (1 : ℝ) ‖z‖ := le_max_left _ _
  linarith

private lemma norm_clampC_le_one (z : ℂ) : ‖clampC z‖ ≤ 1 := by
  unfold clampC
  have hpos : (0 : ℝ) < max (1 : ℝ) ‖z‖ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_le_iff₀ hpos, mul_one]
  exact le_max_right _ _

private lemma clampC_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) : clampC z = z := by
  simp [clampC, hz]

private noncomputable def corrClamped (r s : ℕ) (f : ℕ → ℂ) : ℂ :=
  clampC (f r) * star (clampC (f s))

private lemma continuous_corrClamped (r s : ℕ) : Continuous (corrClamped r s) :=
  (continuous_clampC.comp (continuous_apply r)).mul
    (continuous_star.comp (continuous_clampC.comp (continuous_apply s)))

private lemma norm_corrClamped_le_one (r s : ℕ) (f : ℕ → ℂ) : ‖corrClamped r s f‖ ≤ 1 := by
  unfold corrClamped
  rw [norm_mul, norm_star]
  have h1 := norm_clampC_le_one (f r)
  have h2 := norm_clampC_le_one (f s)
  nlinarith [norm_nonneg (clampC (f r)), norm_nonneg (clampC (f s))]

private noncomputable def corrReBCF (r s : ℕ) : (ℕ → ℂ) →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun f => (corrClamped r s f).re, Complex.continuous_re.comp (continuous_corrClamped r s)⟩
    2 (fun f g => by
      dsimp only [ContinuousMap.coe_mk]
      have hf : |(corrClamped r s f).re| ≤ 1 :=
        (Complex.abs_re_le_norm _).trans (norm_corrClamped_le_one r s f)
      have hg : |(corrClamped r s g).re| ≤ 1 :=
        (Complex.abs_re_le_norm _).trans (norm_corrClamped_le_one r s g)
      rw [Real.dist_eq]
      exact (abs_sub _ _).trans (by linarith))

private noncomputable def corrImBCF (r s : ℕ) : (ℕ → ℂ) →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun f => (corrClamped r s f).im, Complex.continuous_im.comp (continuous_corrClamped r s)⟩
    2 (fun f g => by
      dsimp only [ContinuousMap.coe_mk]
      have hf : |(corrClamped r s f).im| ≤ 1 :=
        (Complex.abs_im_le_norm _).trans (norm_corrClamped_le_one r s f)
      have hg : |(corrClamped r s g).im| ≤ 1 :=
        (Complex.abs_im_le_norm _).trans (norm_corrClamped_le_one r s g)
      rw [Real.dist_eq]
      exact (abs_sub _ _).trans (by linarith))

private lemma integral_corr_eq_clamped (ν : Measure (ℕ → ℂ)) [IsFiniteMeasure ν]
    (hsupp : ν MultCharsᶜ = 0) {r s : ℕ} (hr : 0 < r) (hs : 0 < s) :
    (∫ f, f r * star (f s) ∂ν) = ∫ f, corrClamped r s f ∂ν := by
  refine integral_congr_ae ?_
  have hae : ∀ᵐ f ∂ν, f ∈ MultChars := ae_iff.mpr hsupp
  filter_upwards [hae] with f hf
  unfold corrClamped
  rw [clampC_of_norm_eq_one (hf.2.1 r hr), clampC_of_norm_eq_one (hf.2.1 s hs)]

private lemma integrable_corrClamped (ν : Measure (ℕ → ℂ)) [IsFiniteMeasure ν] (r s : ℕ) :
    Integrable (corrClamped r s) ν := by
  refine Integrable.mono' (integrable_const (1 : ℝ))
    (continuous_corrClamped r s).aestronglyMeasurable ?_
  filter_upwards with f
  exact norm_corrClamped_le_one r s f

private lemma integral_corr_re_eq (ν : Measure (ℕ → ℂ)) [IsFiniteMeasure ν]
    (hsupp : ν MultCharsᶜ = 0) {r s : ℕ} (hr : 0 < r) (hs : 0 < s) :
    (∫ f, f r * star (f s) ∂ν).re = ∫ f, corrReBCF r s f ∂ν := by
  rw [integral_corr_eq_clamped ν hsupp hr hs]
  exact (integral_re (integrable_corrClamped ν r s)).symm

private lemma integral_corr_im_eq (ν : Measure (ℕ → ℂ)) [IsFiniteMeasure ν]
    (hsupp : ν MultCharsᶜ = 0) {r s : ℕ} (hr : 0 < r) (hs : 0 < s) :
    (∫ f, f r * star (f s) ∂ν).im = ∫ f, corrImBCF r s f ∂ν := by
  rw [integral_corr_eq_clamped ν hsupp hr hs]
  exact (integral_im (integrable_corrClamped ν r s)).symm

private noncomputable def bumpOneFun (k : ℕ) (f : ℕ → ℂ) : ℝ :=
  max 0 (1 - (k : ℝ) * ∑ r ∈ Finset.range k, min (1 : ℝ) ‖f r - 1‖)

private lemma bumpOneFun_bounds (k : ℕ) (f : ℕ → ℂ) :
    0 ≤ bumpOneFun k f ∧ bumpOneFun k f ≤ 1 := by
  unfold bumpOneFun
  have hsum_nn : 0 ≤ (k : ℝ) * ∑ r ∈ Finset.range k, min (1 : ℝ) ‖f r - 1‖ :=
    mul_nonneg (Nat.cast_nonneg k) (Finset.sum_nonneg fun _ _ => le_min zero_le_one (norm_nonneg _))
  exact ⟨le_max_left _ _, max_le zero_le_one (by linarith)⟩

private lemma continuous_bumpOneFun (k : ℕ) : Continuous (bumpOneFun k) := by
  unfold bumpOneFun
  refine continuous_const.max (continuous_const.sub (continuous_const.mul ?_))
  exact continuous_finsetSum _ fun r _ =>
    continuous_const.min ((continuous_apply r).sub continuous_const).norm

private noncomputable def bumpOneBCF (k : ℕ) : (ℕ → ℂ) →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨bumpOneFun k, continuous_bumpOneFun k⟩ 1 (fun f g => by
    dsimp only [ContinuousMap.coe_mk]
    have hf := bumpOneFun_bounds k f
    have hg := bumpOneFun_bounds k g
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith)

private lemma bumpOneFun_at_one (k : ℕ) : bumpOneFun k (fun _ => (1 : ℂ)) = 1 := by
  simp [bumpOneFun]

private lemma bumpOneFun_tendsto_indicator (f : ℕ → ℂ) :
    Tendsto (fun k : ℕ => bumpOneFun k f) atTop
      (nhds (Set.indicator {fun _ : ℕ => (1 : ℂ)} (fun _ => (1 : ℝ)) f)) := by
  by_cases hf : f = fun _ => (1 : ℂ)
  · subst hf
    simp [bumpOneFun_at_one]
  · rw [Set.indicator_of_notMem (by simpa using hf)]
    have hex : ∃ r : ℕ, f r ≠ 1 := by
      by_contra hall
      push Not at hall
      exact hf (funext hall)
    obtain ⟨r, hr⟩ := hex
    have hpos : 0 < min (1 : ℝ) ‖f r - 1‖ :=
      lt_min zero_lt_one (norm_pos_iff.mpr (sub_ne_zero.mpr hr))
    obtain ⟨K, hK⟩ := exists_nat_gt (1 / min (1 : ℝ) ‖f r - 1‖)
    refine tendsto_atTop_of_eventually_const (i₀ := max (r + 1) K) fun k hk => ?_
    have hrk : r ∈ Finset.range k := Finset.mem_range.mpr (by omega)
    have hterm : min (1 : ℝ) ‖f r - 1‖ ≤ ∑ j ∈ Finset.range k, min (1 : ℝ) ‖f j - 1‖ :=
      Finset.single_le_sum
        (f := fun j => min (1 : ℝ) ‖f j - 1‖)
        (fun _ _ => le_min zero_le_one (norm_nonneg _)) hrk
    have hKk : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast (le_trans (le_max_right _ _) hk)
    have h1 : (1 : ℝ) < (K : ℝ) * min (1 : ℝ) ‖f r - 1‖ := (div_lt_iff₀ hpos).mp hK
    have h2 : (K : ℝ) * min (1 : ℝ) ‖f r - 1‖ ≤
        (k : ℝ) * ∑ j ∈ Finset.range k, min (1 : ℝ) ‖f j - 1‖ :=
      mul_le_mul hKk hterm hpos.le (Nat.cast_nonneg k)
    unfold bumpOneFun
    exact max_eq_left (by linarith)

private lemma eventually_all_fintype {ι : Type*} [Fintype ι] {p : ι → ℕ → Prop}
    (hp : ∀ i : ι, ∀ᶠ N : ℕ in atTop, p i N) :
    ∀ᶠ N : ℕ in atTop, ∀ i : ι, p i N := by
  classical
  have hfin : ∀ s : Finset ι, ∀ᶠ N : ℕ in atTop, ∀ i ∈ s, p i N := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      filter_upwards with N i hi
      exact (Finset.notMem_empty i hi).elim
    | insert a s _ ih =>
      filter_upwards [hp a, ih] with N ha hs i hi
      rcases Finset.mem_insert.mp hi with rfl | his
      · exact ha
      · exact hs i his
  filter_upwards [hfin Finset.univ] with N hN i
  exact hN i (Finset.mem_univ i)

end OMA.H1_Green23_R3_H2_R1

/- ### Part VI: Proof of `OMA.R_Green23_green_23_R3_H2_R1.H1` -/

theorem OMA.solution : OMA.R_Green23_green_23_R3_H2_R1.H1 := by
  open OMA.H1_Green23_R3_H2_R1 in
  intro A Φ δ hδ hΦ_ne hΦ_pos hΦ_folner hΦ_dens
  have hchoose : ∀ m : ℕ, ∃ N : ℕ, ∀ b : primesLT (m + 3) → Fin (m + 3),
      (((Φ N).filter (fun n => evalExp (m + 3) b * n ∉ Φ N)).card : ℝ) / ((Φ N).card : ℝ) ≤
        δ / 2 := by
    intro m
    have hev : ∀ b : primesLT (m + 3) → Fin (m + 3), ∀ᶠ N : ℕ in atTop,
        (((Φ N).filter (fun n => evalExp (m + 3) b * n ∉ Φ N)).card : ℝ) / ((Φ N).card : ℝ) ≤
          δ / 2 := by
      intro b
      have ht := hΦ_folner (evalExp (m + 3) b) (evalExp_pos (m + 3) b)
      exact (tendsto_order.mp ht).2 (δ / 2) (by positivity) |>.mono fun N hN => hN.le
    exact (eventually_all_fintype hev).exists
  choose Nseq hNseq using hchoose
  let μseq : ℕ → FiniteMeasure (ℕ → ℂ) :=
    fun m => empFiniteMeasure A (by omega : 0 < m + 3) (hΦ_ne (Nseq m))
  let Kset : Set (FiniteMeasure (ℕ → ℂ)) :=
    {ν : FiniteMeasure (ℕ → ℂ) | ν.mass ≤ 1 ∧ ν MultCharsᶜ = 0}
  have hKset_compact : IsCompact Kset :=
    isCompact_setOfPred_finiteMeasure_le_of_isCompact (1 : ℝ≥0) isCompact_multChars
  have hmem : ∀ m : ℕ, μseq m ∈ Kset :=
    fun m => empFiniteMeasure_mem_compact A (by omega : 0 < m + 3) (hΦ_ne (Nseq m))
  have hle_princ : Filter.map μseq atTop ≤ Filter.principal Kset := by
    rw [Filter.le_principal_iff, Filter.mem_map]
    exact Filter.univ_mem' hmem
  obtain ⟨σ', hσ'_mem, hσ'_cl⟩ := hKset_compact.exists_clusterPt hle_princ
  let L : Filter ℕ := atTop ⊓ Filter.comap μseq (𝓝 σ')
  have hL_neBot : L.NeBot := by
    rw [← Filter.map_neBot_iff μseq, Filter.push_pull, inf_comm]
    exact hσ'_cl
  have hL_tendsto : Tendsto μseq L (𝓝 σ') := Filter.tendsto_comap.mono_left inf_le_right
  have hL_atTop : L ≤ atTop := inf_le_left
  let σ : Measure (ℕ → ℂ) := (σ' : Measure (ℕ → ℂ))
  have hσ_supp : σ MultCharsᶜ = 0 :=
    (FiniteMeasure.null_iff_toMeasure_null σ' MultCharsᶜ).mp hσ'_mem.2
  have hσ_chars : ∀ᵐ f ∂σ, (∀ r : ℕ, 0 < r → ‖f r‖ = 1) ∧
      ∀ r s : ℕ, 0 < r → 0 < s → f (r * s) = f r * f s := by
    have hae : ∀ᵐ f ∂σ, f ∈ MultChars := ae_iff.mpr hσ_supp
    filter_upwards [hae] with f hf
    exact hf.2
  have hσ_one_pos : 0 < σ {fun _ => (1 : ℂ)} := by
    have hbump_ge : ∀ k : ℕ, (δ / 2) ^ 2 ≤ ∫ f, bumpOneFun k f ∂σ := by
      intro k
      have ht := FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hL_tendsto (bumpOneBCF k)
      have hge_m : ∀ m : ℕ, (δ / 2) ^ 2 ≤ ∫ f, bumpOneBCF k f ∂(μseq m) := by
        intro m
        change (δ / 2) ^ 2 ≤ ∫ f, bumpOneFun k f ∂(empMeasureRaw A (m + 3) (Φ (Nseq m)))
        rw [integral_empMeasureRaw]
        let θ₀ : primesLT (m + 3) → Fin (m + 3) := fun _ => ⟨0, by omega⟩
        have hterm_ge : empWeight A (m + 3) (Φ (Nseq m)) θ₀ * bumpOneFun k (charOf (m + 3) θ₀) ≤
            ∑ θ : primesLT (m + 3) → Fin (m + 3),
              empWeight A (m + 3) (Φ (Nseq m)) θ * bumpOneFun k (charOf (m + 3) θ) := by
          refine Finset.single_le_sum
            (f := fun θ => empWeight A (m + 3) (Φ (Nseq m)) θ * bumpOneFun k (charOf (m + 3) θ))
            (fun θ _ => mul_nonneg (empWeight_nonneg _ _ _ _) (bumpOneFun_bounds k _).1)
            (Finset.mem_univ θ₀)
        have hval0 : bumpOneFun k (charOf (m + 3) θ₀) = 1 := by
          rw [charOf_zero_eq_one (by omega : 0 < m + 3), bumpOneFun_at_one]
        rw [hval0, mul_one] at hterm_ge
        have hw0 : (δ / 2) ^ 2 ≤ empWeight A (m + 3) (Φ (Nseq m)) θ₀ :=
          empWeight_zero_ge A (by omega : 0 < m + 3) (hΦ_ne (Nseq m)) hδ
            (hΦ_dens (Nseq m)) (hNseq m)
        simpa [smul_eq_mul] using hw0.trans hterm_ge
      exact ge_of_tendsto ht (Filter.Eventually.of_forall hge_m)
    have hdom : Tendsto (fun k : ℕ => ∫ f, bumpOneFun k f ∂σ) atTop
        (nhds (∫ f, Set.indicator {fun _ : ℕ => (1 : ℂ)} (fun _ => (1 : ℝ)) f ∂σ)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
        (fun k => (continuous_bumpOneFun k).aestronglyMeasurable)
        (integrable_const (1 : ℝ))
        (fun k => Filter.Eventually.of_forall fun f => by
          rw [Real.norm_of_nonneg (bumpOneFun_bounds k f).1]
          exact (bumpOneFun_bounds k f).2)
        (Filter.Eventually.of_forall bumpOneFun_tendsto_indicator)
    have hind_eq : (∫ f, Set.indicator {fun _ : ℕ => (1 : ℂ)} (fun _ => (1 : ℝ)) f ∂σ) =
        (σ {fun _ => (1 : ℂ)}).toReal := by
      rw [integral_indicator (isClosed_singleton.measurableSet)]
      simp [Measure.real_def]
    rw [hind_eq] at hdom
    have htoReal_ge : (δ / 2) ^ 2 ≤ (σ {fun _ => (1 : ℂ)}).toReal :=
      ge_of_tendsto hdom (Filter.Eventually.of_forall hbump_ge)
    have htoReal_pos : 0 < (σ {fun _ => (1 : ℂ)}).toReal :=
      lt_of_lt_of_le (by positivity) htoReal_ge
    exact (ENNReal.toReal_pos_iff.mp htoReal_pos).1
  let K : ℕ → ℕ → ℝ := fun r s => (∫ f, f r * star (f s) ∂σ).re
  have hcorr_real : ∀ (r s : ℕ) (hr : 0 < r) (hs : 0 < s) (m : ℕ),
      (∫ f, f r * star (f s) ∂(μseq m : Measure (ℕ → ℂ))) =
        ((((Φ (Nseq m)).card : ℝ) * ((m + 3 : ℕ) : ℝ) ^ (primesLT (m + 3)).card)⁻¹ *
          ∑ n ∈ Φ (Nseq m), ∑ b : primesLT (m + 3) → Fin (m + 3),
            indA A (n * evalExp (m + 3) b) *
              indA A (n * evalExp (m + 3) (shiftExp (by omega : 0 < m + 3) r s b)) : ℝ) := by
    intro r s hr hs m
    change ∫ f, f r * star (f s) ∂(empMeasureRaw A (m + 3) (Φ (Nseq m))) = _
    rw [integral_empMeasureRaw]
    have hsmul : (∑ θ : primesLT (m + 3) → Fin (m + 3),
        empWeight A (m + 3) (Φ (Nseq m)) θ •
          (charOf (m + 3) θ r * star (charOf (m + 3) θ s))) =
      ∑ θ : primesLT (m + 3) → Fin (m + 3),
        (empWeight A (m + 3) (Φ (Nseq m)) θ : ℂ) *
          charOf (m + 3) θ r * star (charOf (m + 3) θ s) := by
      refine Finset.sum_congr rfl fun θ _ => ?_
      rw [Complex.real_smul, mul_assoc]
    rw [hsmul]
    exact sum_empWeight_mul_char A (by omega : 0 < m + 3) (hΦ_ne (Nseq m)) hr hs
  have hre_tendsto : ∀ r s : ℕ, 0 < r → 0 < s →
      Tendsto (fun m : ℕ => (∫ f, f r * star (f s) ∂(μseq m : Measure (ℕ → ℂ))).re) L
        (nhds (K r s)) := by
    intro r s hr hs
    have ht : Tendsto (fun m : ℕ => ∫ f, corrReBCF r s f ∂(μseq m : Measure (ℕ → ℂ))) L
        (nhds (∫ f, corrReBCF r s f ∂σ)) :=
      FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hL_tendsto (corrReBCF r s)
    have hL_eq : (fun m : ℕ => ∫ f, corrReBCF r s f ∂(μseq m : Measure (ℕ → ℂ))) =
        fun m : ℕ => (∫ f, f r * star (f s) ∂(μseq m : Measure (ℕ → ℂ))).re := by
      funext m
      exact (integral_corr_re_eq (μseq m : Measure (ℕ → ℂ))
        (empMeasureRaw_compl_multChars A (m + 3) (Φ (Nseq m))) hr hs).symm
    have hR_eq : (∫ f, corrReBCF r s f ∂σ) = K r s :=
      (integral_corr_re_eq σ hσ_supp hr hs).symm
    rw [hL_eq, hR_eq] at ht
    exact ht
  have him_tendsto : ∀ r s : ℕ, 0 < r → 0 < s →
      Tendsto (fun m : ℕ => (∫ f, f r * star (f s) ∂(μseq m : Measure (ℕ → ℂ))).im) L
        (nhds (∫ f, f r * star (f s) ∂σ).im) := by
    intro r s hr hs
    have ht : Tendsto (fun m : ℕ => ∫ f, corrImBCF r s f ∂(μseq m : Measure (ℕ → ℂ))) L
        (nhds (∫ f, corrImBCF r s f ∂σ)) :=
      FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hL_tendsto (corrImBCF r s)
    have hL_eq : (fun m : ℕ => ∫ f, corrImBCF r s f ∂(μseq m : Measure (ℕ → ℂ))) =
        fun m : ℕ => (∫ f, f r * star (f s) ∂(μseq m : Measure (ℕ → ℂ))).im := by
      funext m
      exact (integral_corr_im_eq (μseq m : Measure (ℕ → ℂ))
        (empMeasureRaw_compl_multChars A (m + 3) (Φ (Nseq m))) hr hs).symm
    have hR_eq : (∫ f, corrImBCF r s f ∂σ) = (∫ f, f r * star (f s) ∂σ).im :=
      (integral_corr_im_eq σ hσ_supp hr hs).symm
    rw [hL_eq, hR_eq] at ht
    exact ht
  refine ⟨σ, inferInstance, hσ_one_pos, hσ_chars, K, ?_, ?_⟩
  · intro r s hr hs
    have him0 : (∫ f, f r * star (f s) ∂σ).im = 0 := by
      have ht := him_tendsto r s hr hs
      have hconst : (fun m : ℕ => (∫ f, f r * star (f s) ∂(μseq m : Measure (ℕ → ℂ))).im) =
          fun _ => (0 : ℝ) := by
        funext m
        rw [hcorr_real r s hr hs m, Complex.ofReal_im]
      rw [hconst] at ht
      exact (tendsto_nhds_unique ht tendsto_const_nhds)
    have hK_nn : 0 ≤ K r s := by
      have ht := hre_tendsto r s hr hs
      refine ge_of_tendsto ht (Filter.Eventually.of_forall fun m => ?_)
      rw [hcorr_real r s hr hs m, Complex.ofReal_re]
      refine mul_nonneg (by positivity) (Finset.sum_nonneg fun n _ =>
        Finset.sum_nonneg fun b _ => mul_nonneg (indA_nonneg A _) (indA_nonneg A _))
    refine ⟨?_, hK_nn⟩
    apply Complex.ext
    · simp [K]
    · rw [Complex.ofReal_im]
      exact him0
  · intro r s hr hs hKpos
    by_contra hno
    have hbound : ∀ᶠ m : ℕ in atTop,
        (∫ f, f r * star (f s) ∂(μseq m : Measure (ℕ → ℂ))).re ≤
          (((∑ p ∈ s.factorization.support, s.factorization p) +
            (∑ p ∈ r.factorization.support, r.factorization p) : ℕ) : ℝ) / ((m + 3 : ℕ) : ℝ) := by
      filter_upwards [eventually_gt_atTop (max r s)] with m hm
      have hrM : r < m + 3 := by omega
      have hsM : s < m + 3 := by omega
      rw [hcorr_real r s hr hs m, Complex.ofReal_re]
      let Bad : Finset (primesLT (m + 3) → Fin (m + 3)) :=
        Finset.univ.filter (fun b => ¬ ((∀ p : primesLT (m + 3),
          s.factorization p.1 ≤ (b p).val) ∧
          (∀ p : primesLT (m + 3), (b p).val + r.factorization p.1 < m + 3)))
      have hinner_le : ∀ n ∈ Φ (Nseq m),
          (∑ b : primesLT (m + 3) → Fin (m + 3),
            indA A (n * evalExp (m + 3) b) *
              indA A (n * evalExp (m + 3) (shiftExp (by omega : 0 < m + 3) r s b))) ≤
          (Bad.card : ℝ) := by
        intro n hn
        have hzero : ∀ b : primesLT (m + 3) → Fin (m + 3), b ∉ Bad →
            indA A (n * evalExp (m + 3) b) *
              indA A (n * evalExp (m + 3) (shiftExp (by omega : 0 < m + 3) r s b)) = 0 := by
          intro b hb
          have hint : (∀ p : primesLT (m + 3), s.factorization p.1 ≤ (b p).val) ∧
              (∀ p : primesLT (m + 3), (b p).val + r.factorization p.1 < m + 3) := by
            by_contra hbad
            exact hb (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hbad⟩)
          obtain ⟨w, hw_pos, heval_b, heval_sh⟩ :=
            interior_evalExp_factor (by omega : 0 < m + 3) hr hs hrM hsM b hint.1 hint.2
          have hn_pos : 0 < n := hΦ_pos (Nseq m) n hn
          have hd_pos : 0 < n * w := Nat.mul_pos hn_pos hw_pos
          have hnot_both : ¬ (A (n * w * r) = true ∧ A (n * w * s) = true) :=
            fun h => hno ⟨n * w, hd_pos, h.1, h.2⟩
          rw [heval_b, heval_sh, ← mul_assoc, ← mul_assoc]
          unfold indA
          by_cases hAs : A (n * w * s) = true
          · have hAr : A (n * w * r) ≠ true := fun h => hnot_both ⟨h, hAs⟩
            simp [hAs, hAr]
          · simp [hAs]
        calc
          (∑ b : primesLT (m + 3) → Fin (m + 3),
              indA A (n * evalExp (m + 3) b) *
                indA A (n * evalExp (m + 3) (shiftExp (by omega : 0 < m + 3) r s b))) =
            ∑ b ∈ Bad,
              indA A (n * evalExp (m + 3) b) *
                indA A (n * evalExp (m + 3) (shiftExp (by omega : 0 < m + 3) r s b)) := by
            symm
            refine Finset.sum_subset (Finset.subset_univ Bad) fun b _ hb => hzero b hb
          _ ≤ ∑ _b ∈ Bad, (1 : ℝ) := by
            refine Finset.sum_le_sum fun b _ => ?_
            have h1 := indA_nonneg A (n * evalExp (m + 3) b)
            have h2 := indA_le_one A (n * evalExp (m + 3) b)
            have h3 := indA_nonneg A (n * evalExp (m + 3) (shiftExp (by omega : 0 < m + 3) r s b))
            have h4 := indA_le_one A (n * evalExp (m + 3) (shiftExp (by omega : 0 < m + 3) r s b))
            nlinarith
          _ = (Bad.card : ℝ) := by simp
      have hSc_pos : (0 : ℝ) < ((Φ (Nseq m)).card : ℝ) := by
        exact_mod_cast (hΦ_ne (Nseq m)).card_pos
      have hCM_pos : (0 : ℝ) < ((m + 3 : ℕ) : ℝ) ^ (primesLT (m + 3)).card := by positivity
      calc
        (((Φ (Nseq m)).card : ℝ) * ((m + 3 : ℕ) : ℝ) ^ (primesLT (m + 3)).card)⁻¹ *
            ∑ n ∈ Φ (Nseq m), ∑ b : primesLT (m + 3) → Fin (m + 3),
              indA A (n * evalExp (m + 3) b) *
                indA A (n * evalExp (m + 3) (shiftExp (by omega : 0 < m + 3) r s b)) ≤
          (((Φ (Nseq m)).card : ℝ) * ((m + 3 : ℕ) : ℝ) ^ (primesLT (m + 3)).card)⁻¹ *
            ∑ _n ∈ Φ (Nseq m), (Bad.card : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hinner_le) (by positivity)
        _ = (Bad.card : ℝ) / (((m + 3 : ℕ) : ℝ) ^ (primesLT (m + 3)).card) := by
          simp only [Finset.sum_const, nsmul_eq_mul]
          field_simp [hSc_pos.ne', hCM_pos.ne']
        _ ≤ (((∑ p ∈ s.factorization.support, s.factorization p) +
              (∑ p ∈ r.factorization.support, r.factorization p) : ℕ) : ℝ) / ((m + 3 : ℕ) : ℝ) :=
          card_boundary_div_le (by omega : 3 ≤ m + 3) hr hs hrM hsM
    have hupper_tendsto : Tendsto (fun m : ℕ =>
        (((∑ p ∈ s.factorization.support, s.factorization p) +
          (∑ p ∈ r.factorization.support, r.factorization p) : ℕ) : ℝ) / ((m + 3 : ℕ) : ℝ))
        L (nhds 0) := by
      have ht_atTop : Tendsto (fun m : ℕ =>
          (((∑ p ∈ s.factorization.support, s.factorization p) +
            (∑ p ∈ r.factorization.support, r.factorization p) : ℕ) : ℝ) / ((m + 3 : ℕ) : ℝ))
          atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 3))
      exact ht_atTop.mono_left hL_atTop
    have hK_le : K r s ≤ 0 :=
      le_of_tendsto_of_tendsto (hre_tendsto r s hr hs) hupper_tendsto (hL_atTop hbound)
    linarith
