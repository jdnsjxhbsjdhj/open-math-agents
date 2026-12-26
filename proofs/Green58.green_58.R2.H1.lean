import OMAReductions.R_Green58_green_58_R2
import Mathlib

open Finset
open scoped Classical

namespace OMA.P_Green58_green_58_R2_H1

-- ============================================================
-- Part 1: Pollard's Theorem in ZMod p
-- ============================================================

private def repr {p : ℕ} (U V : Finset (ZMod p)) (t : ZMod p) : ℕ :=
  (U.filter fun u => t - u ∈ V).card

private lemma repr_comm {p : ℕ} (U V : Finset (ZMod p)) (t : ZMod p) :
    repr U V t = repr V U t := by
  unfold repr
  refine Finset.card_bij (fun u _ => t - u) ?_ ?_ ?_
  · intro u hu
    rw [mem_filter] at hu ⊢
    exact ⟨hu.2, by simpa using hu.1⟩
  · intro u₁ _ u₂ _ h
    exact sub_right_injective h
  · intro v hv
    rw [mem_filter] at hv
    exact ⟨t - v, mem_filter.mpr ⟨hv.2, by simpa using hv.1⟩, by abel⟩

private lemma repr_le_left {p : ℕ} (U V : Finset (ZMod p)) (t : ZMod p) :
    repr U V t ≤ U.card :=
  Finset.card_filter_le _ _

private lemma repr_le_right {p : ℕ} (U V : Finset (ZMod p)) (t : ZMod p) :
    repr U V t ≤ V.card := by
  rw [repr_comm]; exact repr_le_left V U t

private lemma sum_repr {p : ℕ} [NeZero p] (U V : Finset (ZMod p)) :
    ∑ t : ZMod p, repr U V t = U.card * V.card := by
  unfold repr
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  have hinner : ∀ u ∈ U, (∑ t : ZMod p, if t - u ∈ V then (1 : ℕ) else 0) = V.card := by
    intro u _
    rw [← Finset.card_filter]
    refine Finset.card_bij (fun t _ => t - u) ?_ ?_ ?_
    · intro t ht; exact (mem_filter.mp ht).2
    · intro t₁ _ t₂ _ h; exact sub_left_injective h
    · intro v hv; exact ⟨v + u, mem_filter.mpr ⟨mem_univ _, by simpa using hv⟩, by abel⟩
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul]

private lemma repr_dyson_partition {p : ℕ} (U V : Finset (ZMod p)) (e t : ZMod p) :
    let U₁ := U.filter fun u => u + e ∈ V
    let U₂ := U.filter fun u => u + e ∉ V
    let V₁ := V ∪ U.image (· + e)
    let V₂ := V.filter fun v => v - e ∉ U
    repr U V t = repr U₁ V₁ t + repr U₂ V₂ t := by
  intro U₁ U₂ V₁ V₂
  unfold repr
  have hU_split : U.filter (fun u => t - u ∈ V) =
      U₁.filter (fun u => t - u ∈ V) ∪ U₂.filter (fun u => t - u ∈ V) := by
    ext u; simp only [mem_union, mem_filter, U₁, U₂]; tauto
  have hU_disj : Disjoint (U₁.filter fun u => t - u ∈ V) (U₂.filter fun u => t - u ∈ V) := by
    rw [Finset.disjoint_left]; intro u h1 h2
    simp only [mem_filter, U₁, U₂] at h1 h2; exact h2.1.2 h1.1.2
  have hV1_split : U₁.filter (fun u => t - u ∈ V₁) =
      U₁.filter (fun u => t - u ∈ V) ∪ U₁.filter (fun u => t - u ∉ V ∧ t - u ∈ U.image (· + e)) := by
    ext u; simp only [mem_union, mem_filter, V₁]; tauto
  have hV1_disj : Disjoint (U₁.filter fun u => t - u ∈ V)
      (U₁.filter fun u => t - u ∉ V ∧ t - u ∈ U.image (· + e)) := by
    rw [Finset.disjoint_left]; intro u h1 h2
    simp only [mem_filter] at h1 h2; exact h2.2.1 h1.2
  have hU2_split : U₂.filter (fun u => t - u ∈ V) =
      U₂.filter (fun u => t - u ∈ V₂) ∪ U₂.filter (fun u => t - u ∈ V ∧ t - u - e ∈ U) := by
    ext u; simp only [mem_union, mem_filter, V₂]; tauto
  have hU2_disj : Disjoint (U₂.filter fun u => t - u ∈ V₂)
      (U₂.filter fun u => t - u ∈ V ∧ t - u - e ∈ U) := by
    rw [Finset.disjoint_left]; intro u h1 h2
    simp only [mem_filter, V₂] at h1 h2; exact h1.2.2 h2.2.2
  have hbij : (U₁.filter fun u => t - u ∉ V ∧ t - u ∈ U.image (· + e)).card =
      (U₂.filter fun u => t - u ∈ V ∧ t - u - e ∈ U).card := by
    refine Finset.card_bij (fun u _ => t - u - e) ?_ ?_ ?_
    · intro u hu
      simp only [mem_filter, mem_image, U₁, U₂] at hu ⊢
      rcases hu with ⟨⟨huU, hueV⟩, hnotV, ⟨w, hwU, hwe⟩⟩
      have hwu : t - u - e = w := by rw [← hwe]; abel
      refine ⟨⟨hwu ▸ hwU, ?_⟩, ?_, ?_⟩
      · simpa [sub_add_cancel] using hnotV
      · have hte : t - (t - u - e) = u + e := by abel
        rwa [hte]
      · have hte : t - (t - u - e) - e = u := by abel
        rwa [hte]
    · intro u₁ _ u₂ _ h
      have h1 : t - u₁ = t - u₂ := by
        have := congrArg (· + e) h; simpa [sub_add_cancel] using this
      exact sub_right_injective h1
    · intro w hw
      simp only [mem_filter, mem_image, U₁, U₂] at hw ⊢
      rcases hw with ⟨⟨hwU, hweV⟩, htwV, htwU⟩
      refine ⟨t - w - e, ⟨⟨htwU, ?_⟩, ?_, ⟨w, hwU, ?_⟩⟩, ?_⟩
      · simpa [sub_add_cancel] using htwV
      · have hte : t - (t - w - e) = w + e := by abel
        rwa [hte]
      · abel
      · abel
  rw [hU_split, Finset.card_union_of_disjoint hU_disj,
    hV1_split, Finset.card_union_of_disjoint hV1_disj,
    hU2_split, Finset.card_union_of_disjoint hU2_disj, hbij]
  omega

private lemma dyson_cards {p : ℕ} (U V : Finset (ZMod p)) (e : ZMod p) :
    let U₁ := U.filter fun u => u + e ∈ V
    let U₂ := U.filter fun u => u + e ∉ V
    let V₁ := V ∪ U.image (· + e)
    let V₂ := V.filter fun v => v - e ∉ U
    U₁.card + U₂.card = U.card ∧
    V₁.card = V.card + U₂.card ∧
    V₂.card + U₁.card = V.card := by
  intro U₁ U₂ V₁ V₂
  have hU : U₁.card + U₂.card = U.card := by
    have hd : Disjoint U₁ U₂ := by
      rw [Finset.disjoint_left]; intro u h1 h2
      exact (mem_filter.mp h2).2 (mem_filter.mp h1).2
    rw [← Finset.card_union_of_disjoint hd]
    congr 1; ext u; simp only [mem_union, mem_filter, U₁, U₂]; tauto
  have hV1 : V₁.card = V.card + U₂.card := by
    have hEq : V₁ = V ∪ U₂.image (· + e) := by
      ext x; simp only [mem_union, mem_image, mem_filter, V₁, U₂]
      constructor
      · rintro (hx | ⟨u, hu, rfl⟩)
        · exact Or.inl hx
        · by_cases h : u + e ∈ V
          · exact Or.inl h
          · exact Or.inr ⟨u, ⟨hu, h⟩, rfl⟩
      · rintro (hx | ⟨u, ⟨hu, _⟩, rfl⟩)
        · exact Or.inl hx
        · exact Or.inr ⟨u, hu, rfl⟩
    have hd : Disjoint V (U₂.image (· + e)) := by
      rw [Finset.disjoint_left]; intro x hxV hxI
      rcases mem_image.mp hxI with ⟨u, hu, rfl⟩
      exact (mem_filter.mp hu).2 hxV
    rw [hEq, Finset.card_union_of_disjoint hd, Finset.card_image_of_injective _ (add_left_injective e)]
  have hV2 : V₂.card + U₁.card = V.card := by
    have hV2_other : (V.filter fun v => v - e ∈ U).card = U₁.card := by
      refine Finset.card_bij (fun v _ => v - e) ?_ ?_ ?_
      · intro v hv
        rcases mem_filter.mp hv with ⟨hvV, hvU⟩
        exact mem_filter.mpr ⟨hvU, by simpa [sub_add_cancel] using hvV⟩
      · intro v₁ _ v₂ _ h; exact sub_left_injective h
      · intro u hu
        rcases mem_filter.mp hu with ⟨huU, hueV⟩
        exact ⟨u + e, mem_filter.mpr ⟨hueV, by simpa using huU⟩, by abel⟩
    have hd : Disjoint V₂ (V.filter fun v => v - e ∈ U) := by
      rw [Finset.disjoint_left]; intro v h1 h2
      exact (mem_filter.mp h1).2 (mem_filter.mp h2).2
    rw [← hV2_other, ← Finset.card_union_of_disjoint hd]
    congr 1; ext v; simp only [mem_union, mem_filter, V₂]; tauto
  exact ⟨hU, hV1, hV2⟩

private lemma exists_dyson_shift {p : ℕ} [NeZero p] (hp : p.Prime)
    {U V : Finset (ZMod p)} (hU : 1 < U.card) (hVne : V.Nonempty) (hVtop : V ≠ Finset.univ) :
    ∃ e : ZMod p, 1 ≤ (U.filter fun u => u + e ∈ V).card ∧
      (U.filter fun u => u + e ∈ V).card < U.card := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨u₀, hu₀, u₁, hu₁, hune⟩ := Finset.one_lt_card.mp hU
  obtain ⟨v₀, hv₀⟩ := hVne
  have hnotall : ∃ w : ZMod p, w ∉ V := by
    by_contra! hall
    exact hVtop (Finset.eq_univ_iff_forall.mpr hall)
  obtain ⟨w₀, hw₀⟩ := hnotall
  let d : ZMod p := u₁ - u₀
  have hd : d ≠ 0 := sub_ne_zero.mpr hune.symm
  -- Since ZMod p is a field, (w₀ - v₀) / d = (k : ZMod p) for some k < p
  let m : ZMod p := (w₀ - v₀) * d⁻¹
  have hm_eq : v₀ + (m.val : ZMod p) * d = w₀ := by
    rw [ZMod.natCast_zmod_val]
    simp [m, mul_assoc, inv_mul_cancel₀ hd]
  -- Find smallest j < m.val such that v₀ + j * d ∈ V and v₀ + (j + 1) * d ∉ V
  have hex : ∃ j : ℕ, v₀ + (j : ZMod p) * d ∉ V := ⟨m.val, hm_eq.symm ▸ hw₀⟩
  let j₀ := Nat.find hex
  have hj₀_not : v₀ + (j₀ : ZMod p) * d ∉ V := Nat.find_spec hex
  have hj₀_pos : 0 < j₀ := by
    by_contra! h0
    have : j₀ = 0 := by omega
    rw [this] at hj₀_not
    simp [hv₀] at hj₀_not
  have hj₀_prev : v₀ + ((j₀ - 1 : ℕ) : ZMod p) * d ∈ V := by
    by_contra hnot
    exact Nat.find_min hex (by omega : j₀ - 1 < j₀) hnot
  let e : ZMod p := v₀ + ((j₀ - 1 : ℕ) : ZMod p) * d - u₀
  refine ⟨e, ?_, ?_⟩
  · refine Finset.card_pos.mpr ⟨u₀, mem_filter.mpr ⟨hu₀, ?_⟩⟩
    simpa [e] using hj₀_prev
  · refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩)
    intro heq
    have hmem : u₁ ∈ U.filter (fun u => u + e ∈ V) := heq.symm ▸ hu₁
    have h1 : u₁ + e ∈ V := (mem_filter.mp hmem).2
    have hstep : u₁ + e = v₀ + (j₀ : ZMod p) * d := by
      have hjcast : ((j₀ : ℕ) : ZMod p) = ((j₀ - 1 : ℕ) : ZMod p) + 1 := by
        have h := congrArg (Nat.cast (R := ZMod p)) (Nat.sub_add_cancel hj₀_pos).symm
        simpa [Nat.cast_add] using h
      rw [hjcast]
      dsimp only [e, d]
      ring
    rw [hstep] at h1
    exact hj₀_not h1

private lemma pollard_aux {p : ℕ} [NeZero p] (hp : p.Prime) :
    ∀ k : ℕ, 1 ≤ k → ∀ m : ℕ, ∀ U V : Finset (ZMod p),
      U.card = m → k ≤ U.card → k ≤ V.card →
      k * min p (U.card + V.card - k) ≤ ∑ t : ZMod p, min (repr U V t) k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ihk =>
    intro hk m
    induction m using Nat.strong_induction_on with
    | h m ihm =>
      intro U V hUm hUk hVk
      by_cases hswap : V.card < U.card
      · have hcomm : (∑ t : ZMod p, min (repr U V t) k) = ∑ t : ZMod p, min (repr V U t) k :=
          Finset.sum_congr rfl fun t _ => by rw [repr_comm]
        rw [hcomm, add_comm U.card V.card]
        exact ihm V.card (by omega) V U rfl hVk hUk
      · push Not at hswap
        by_cases hbase : U.card = k
        · have hmin : ∀ t : ZMod p, min (repr U V t) k = repr U V t := fun t =>
            Nat.min_eq_left (hbase ▸ repr_le_left U V t)
          simp_rw [hmin]
          rw [sum_repr, hbase]
          have hle : min p (k + V.card - k) ≤ V.card := by
            have := Nat.min_le_right p (k + V.card - k); omega
          exact Nat.mul_le_mul_left k hle
        · by_cases hVtop : V = Finset.univ
          · have hrep : ∀ t : ZMod p, repr U V t = U.card := by
              intro t; unfold repr; simp [hVtop]
            have hmin : ∀ t : ZMod p, min (repr U V t) k = k := fun t => by
              rw [hrep t]; exact Nat.min_eq_right hUk
            simp_rw [hmin]
            rw [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul, mul_comm]
            exact Nat.mul_le_mul_right k (Nat.min_le_left _ _)
          · have hU1 : 1 < U.card := by omega
            have hVne : V.Nonempty := Finset.card_pos.mp (by omega)
            obtain ⟨e, hU1_pos, hU1_lt⟩ := exists_dyson_shift hp hU1 hVne hVtop
            let U₁ := U.filter fun u => u + e ∈ V
            let U₂ := U.filter fun u => u + e ∉ V
            let V₁ := V ∪ U.image (· + e)
            let V₂ := V.filter fun v => v - e ∉ U
            obtain ⟨hcU, hcV1, hcV2⟩ := dyson_cards U V e
            change U₁.card + U₂.card = U.card at hcU
            change V₁.card = V.card + U₂.card at hcV1
            change V₂.card + U₁.card = V.card at hcV2
            have hU1_pos' : 1 ≤ U₁.card := hU1_pos
            have hU1_lt' : U₁.card < U.card := hU1_lt
            have hpart : ∀ t : ZMod p, repr U V t = repr U₁ V₁ t + repr U₂ V₂ t :=
              repr_dyson_partition U V e
            by_cases hge : k ≤ U₁.card
            · have hsum_le : ∑ t : ZMod p, min (repr U₁ V₁ t) k ≤
                  ∑ t : ZMod p, min (repr U V t) k := by
                refine Finset.sum_le_sum fun t _ => ?_
                have : repr U₁ V₁ t ≤ repr U V t := by rw [hpart t]; omega
                omega
              have hih := ihm U₁.card (by omega) U₁ V₁ rfl hge (by omega)
              have hcards : U₁.card + V₁.card = U.card + V.card := by omega
              rw [hcards] at hih
              exact hih.trans hsum_le
            · push Not at hge
              set r := U₁.card
              have hpoint : ∀ t : ZMod p,
                  min (repr U₁ V₁ t) r + min (repr U₂ V₂ t) (k - r) ≤ min (repr U V t) k := by
                intro t; rw [hpart t]; omega
              have hsum1 : ∑ t : ZMod p, min (repr U₁ V₁ t) r = r * V₁.card := by
                have hmin1 : ∀ t : ZMod p, min (repr U₁ V₁ t) r = repr U₁ V₁ t := fun t =>
                  Nat.min_eq_left (repr_le_left U₁ V₁ t)
                simp_rw [hmin1]
                exact sum_repr U₁ V₁
              have hih2 := ihk (k - r) (by omega) (by omega) U₂.card U₂ V₂ rfl (by omega) (by omega)
              have hV1_le_p : V₁.card ≤ p := by
                have := Finset.card_le_univ V₁; rwa [ZMod.card] at this
              have hmin2 : min p (U₂.card + V₂.card - (k - r)) = U.card + V.card - k - r := by
                have h1 : U₂.card + V₂.card - (k - r) = U.card + V.card - k - r := by omega
                rw [h1]
                exact Nat.min_eq_right (by omega)
              rw [hmin2] at hih2
              have htot : k * min p (U.card + V.card - k) ≤
                  r * V₁.card + (k - r) * (U.card + V.card - k - r) := by
                have hle : min p (U.card + V.card - k) ≤ U.card + V.card - k := Nat.min_le_right _ _
                have hmul := Nat.mul_le_mul_left k hle
                have hV1_eq : V₁.card = U.card + V.card - r := by omega
                rw [hV1_eq]
                have hkey : k * (U.card + V.card - k) ≤
                    r * (U.card + V.card - r) + (k - r) * (U.card + V.card - k - r) := by
                  zify [show k ≤ U.card + V.card by omega, show r ≤ U.card + V.card by omega,
                    show r ≤ k by omega, show r ≤ U.card + V.card - k by omega]
                  nlinarith
                exact hmul.trans hkey
              calc
                k * min p (U.card + V.card - k)
                  ≤ r * V₁.card + (k - r) * (U.card + V.card - k - r) := htot
                _ ≤ (∑ t : ZMod p, min (repr U₁ V₁ t) r) +
                    (∑ t : ZMod p, min (repr U₂ V₂ t) (k - r)) := by
                  rw [hsum1]; exact Nat.add_le_add_left hih2 _
                _ = ∑ t : ZMod p, (min (repr U₁ V₁ t) r + min (repr U₂ V₂ t) (k - r)) :=
                  (Finset.sum_add_distrib).symm
                _ ≤ ∑ t : ZMod p, min (repr U V t) k := Finset.sum_le_sum fun t _ => hpoint t

private lemma pollard {p : ℕ} [NeZero p] (hp : p.Prime) (U V : Finset (ZMod p)) (k : ℕ)
    (hk : 1 ≤ k) (hU : k ≤ U.card) (hV : k ≤ V.card) :
    k * min p (U.card + V.card - k) ≤ ∑ t : ZMod p, min (repr U V t) k :=
  pollard_aux hp k hk U.card U V rfl hU hV

-- ============================================================
-- Part 2: Pollard → Sum of Square Roots Bound
-- ============================================================

private lemma sqrt_diff_antitone (j : ℕ) (hj : 1 ≤ j) :
    Real.sqrt ((j + 1 : ℕ) : ℝ) - Real.sqrt (j : ℝ) ≤
      Real.sqrt (j : ℝ) - Real.sqrt ((j - 1 : ℕ) : ℝ) := by
  have hj1 : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
  have hj0 : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
    rw [Nat.cast_sub hj]; simp
  rw [hj1, hj0]
  have h0 : (0 : ℝ) ≤ (j : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    linarith
  have h1 : (0 : ℝ) ≤ (j : ℝ) := by positivity
  have h2 : (0 : ℝ) ≤ (j : ℝ) + 1 := by positivity
  have hprod : Real.sqrt ((j : ℝ) + 1) * Real.sqrt ((j : ℝ) - 1) ≤ (j : ℝ) := by
    rw [← Real.sqrt_mul h2]
    have : ((j : ℝ) + 1) * ((j : ℝ) - 1) ≤ (j : ℝ) ^ 2 := by nlinarith
    exact (Real.sqrt_le_sqrt this).trans (by rw [Real.sqrt_sq h1])
  have hsq : (Real.sqrt ((j : ℝ) + 1) + Real.sqrt ((j : ℝ) - 1)) ^ 2 ≤ (2 * Real.sqrt (j : ℝ)) ^ 2 := by
    nlinarith [Real.sq_sqrt h0, Real.sq_sqrt h1, Real.sq_sqrt h2]
  have hnonneg : 0 ≤ 2 * Real.sqrt (j : ℝ) := by positivity
  have hle : Real.sqrt ((j : ℝ) + 1) + Real.sqrt ((j : ℝ) - 1) ≤ 2 * Real.sqrt (j : ℝ) := by
    nlinarith [Real.sqrt_nonneg ((j : ℝ) + 1), Real.sqrt_nonneg ((j : ℝ) - 1)]
  linarith

private lemma sqrt_telescope_step (j : ℕ) (hj : 1 ≤ j) :
    ((j : ℝ) + 1 / 2) * Real.sqrt ((j : ℝ) + 1 / 2) -
      ((j : ℝ) - 1 / 2) * Real.sqrt ((j : ℝ) - 1 / 2) ≤ (3 / 2 : ℝ) * Real.sqrt (j : ℝ) := by
  have hjR : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  set u := Real.sqrt ((j : ℝ) + 1 / 2)
  set v := Real.sqrt ((j : ℝ) - 1 / 2)
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hv0 : 0 ≤ v := Real.sqrt_nonneg _
  have hu2 : u ^ 2 = (j : ℝ) + 1 / 2 := Real.sq_sqrt (by linarith)
  have hv2 : v ^ 2 = (j : ℝ) - 1 / 2 := Real.sq_sqrt (by linarith)
  have huv_pos : 0 < u + v := by
    have : 0 < u := Real.sqrt_pos.mpr (by linarith)
    linarith
  have huv_eq : (u - v) * (u + v) = 1 := by nlinarith
  have hcube : (u ^ 3 - v ^ 3) * (u + v) = 2 * (j : ℝ) + u * v := by
    have : u ^ 3 - v ^ 3 = (u - v) * (u ^ 2 + u * v + v ^ 2) := by ring
    rw [this]
    calc
      (u - v) * (u ^ 2 + u * v + v ^ 2) * (u + v)
        = ((u - v) * (u + v)) * (u ^ 2 + u * v + v ^ 2) := by ring
      _ = 1 * (u ^ 2 + u * v + v ^ 2) := by rw [huv_eq]
      _ = 2 * (j : ℝ) + u * v := by linarith
  have hsq_uv : (u * v) ^ 2 = (j : ℝ) ^ 2 - 1 / 4 := by nlinarith
  have huv_ge : (j : ℝ) ^ 2 - 1 / 2 ≤ (j : ℝ) * (u * v) := by
    have h1 : ((j : ℝ) ^ 2 - 1 / 2) ^ 2 ≤ ((j : ℝ) * (u * v)) ^ 2 := by
      have : ((j : ℝ) * (u * v)) ^ 2 = (j : ℝ) ^ 2 * ((j : ℝ) ^ 2 - 1 / 4) := by
        rw [mul_pow, hsq_uv]
      nlinarith
    have h2 : 0 ≤ (j : ℝ) * (u * v) := by positivity
    nlinarith
  have hmain_sq : (2 * (j : ℝ) + u * v) ^ 2 ≤
      ((3 / 2 : ℝ) * Real.sqrt (j : ℝ) * (u + v)) ^ 2 := by
    have hsq_j : Real.sqrt (j : ℝ) ^ 2 = (j : ℝ) := Real.sq_sqrt (by linarith)
    have hsum_sq : (u + v) ^ 2 = 2 * (j : ℝ) + 2 * (u * v) := by nlinarith
    have hrhs : ((3 / 2 : ℝ) * Real.sqrt (j : ℝ) * (u + v)) ^ 2 =
        (9 / 4 : ℝ) * (j : ℝ) * (2 * (j : ℝ) + 2 * (u * v)) := by
      rw [mul_pow, mul_pow, hsq_j, hsum_sq]; ring
    rw [hrhs]
    nlinarith
  have hprod_le : (u ^ 3 - v ^ 3) * (u + v) ≤ (3 / 2 : ℝ) * Real.sqrt (j : ℝ) * (u + v) := by
    rw [hcube]
    have hnonneg : 0 ≤ (3 / 2 : ℝ) * Real.sqrt (j : ℝ) * (u + v) := by positivity
    nlinarith
  have hle : u ^ 3 - v ^ 3 ≤ (3 / 2 : ℝ) * Real.sqrt (j : ℝ) :=
    le_of_mul_le_mul_right hprod_le huv_pos
  have hu3 : ((j : ℝ) + 1 / 2) * u = u ^ 3 := by rw [← hu2]; ring
  have hv3 : ((j : ℝ) - 1 / 2) * v = v ^ 3 := by rw [← hv2]; ring
  linarith

private lemma sum_sqrt_ge (a : ℕ) (ha : 1 ≤ a) :
    (4 / 3 : ℝ) * (a : ℝ) * Real.sqrt (a : ℝ) - 1 / 2 ≤
      2 * (∑ j ∈ Finset.Ico 1 a, Real.sqrt (j : ℝ)) + Real.sqrt (a : ℝ) := by
  have htel : (a : ℝ) - 1 / 2 ≥ 1 / 2 := by
    have : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    linarith
  -- Telescoping sum of sqrt_telescope_step for j = 1 .. a - 1
  have hsum : ∀ n : ℕ, 1 ≤ n →
      (4 / 3 : ℝ) * (((n : ℝ) - 1 / 2) * Real.sqrt ((n : ℝ) - 1 / 2) -
        (1 / 2 : ℝ) * Real.sqrt (1 / 2 : ℝ)) ≤
      2 * (∑ j ∈ Finset.Ico 1 n, Real.sqrt (j : ℝ)) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      simp only [Finset.Ico_self, Finset.sum_empty, mul_zero, Nat.cast_one]
      have h1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
      rw [h1]; linarith
    | succ m hm ih =>
      rw [Finset.sum_Ico_succ_top hm, mul_add]
      have hstep := sqrt_telescope_step m hm
      have hcast : ((m + 1 : ℕ) : ℝ) - 1 / 2 = (m : ℝ) + 1 / 2 := by push_cast; ring
      rw [hcast]
      linarith
  have h1 := hsum a ha
  -- Show (4/3) * (a - 1/2) * √(a - 1/2) + √a ≥ (4/3) * a * √a
  have hlast : (4 / 3 : ℝ) * (a : ℝ) * Real.sqrt (a : ℝ) ≤
      (4 / 3 : ℝ) * ((a : ℝ) - 1 / 2) * Real.sqrt ((a : ℝ) - 1 / 2) + Real.sqrt (a : ℝ) := by
    have haR : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    set x := Real.sqrt (a : ℝ)
    set y := Real.sqrt ((a : ℝ) - 1 / 2)
    have hx0 : 0 ≤ x := Real.sqrt_nonneg _
    have hy0 : 0 ≤ y := Real.sqrt_nonneg _
    have hx2 : x ^ 2 = (a : ℝ) := Real.sq_sqrt (by linarith)
    have hy2 : y ^ 2 = (a : ℝ) - 1 / 2 := Real.sq_sqrt (by linarith)
    -- Need 4 * (x^3 - y^3) <= 3 * x, i.e., 4 * (x - y) * (x^2 + xy + y^2) <= 3 * x
    -- Since (x - y)(x + y) = 1/2, multiply by (x + y) > 0:
    -- 2 * (x^2 + xy + y^2) <= 3 * x * (x + y) <=> 2*(2a - 1/2 + xy) <= 3*a + 3*x*y <=> a - 1 <= x*y
    have hxy_ge : (a : ℝ) - 1 ≤ x * y := by
      have : ((a : ℝ) - 1) ^ 2 ≤ (x * y) ^ 2 := by
        have hxy2 : (x * y) ^ 2 = (a : ℝ) * ((a : ℝ) - 1 / 2) := by
          rw [mul_pow, hx2, hy2]
        nlinarith
      have h0 : 0 ≤ x * y := by positivity
      nlinarith
    have hxy_pos : 0 < x + y := by
      have : 0 < x := Real.sqrt_pos.mpr (by linarith)
      linarith
    have hprod : (4 * (x ^ 3 - y ^ 3)) * (x + y) ≤ (3 * x) * (x + y) := by
      have hid : (x ^ 3 - y ^ 3) * (x + y) = (1 / 2 : ℝ) * (x ^ 2 + x * y + y ^ 2) := by
        have : x ^ 2 - y ^ 2 = 1 / 2 := by linarith
        nlinarith
      nlinarith
    have hle : 4 * (x ^ 3 - y ^ 3) ≤ 3 * x := le_of_mul_le_mul_right hprod hxy_pos
    have hx3 : (a : ℝ) * x = x ^ 3 := by rw [← hx2]; ring
    have hy3 : ((a : ℝ) - 1 / 2) * y = y ^ 3 := by rw [← hy2]; ring
    linarith
  have hconst : (4 / 3 : ℝ) * ((1 / 2 : ℝ) * Real.sqrt (1 / 2 : ℝ)) ≤ 1 / 2 := by
    have hsq : Real.sqrt (1 / 2 : ℝ) ≤ 3 / 4 := by
      have : (1 / 2 : ℝ) ≤ (3 / 4 : ℝ) ^ 2 := by norm_num
      exact (Real.sqrt_le_sqrt this).trans (by rw [Real.sqrt_sq (by norm_num)])
    linarith
  linarith

private lemma abel_sum_ge {a : ℕ} (ha : 1 ≤ a) (Δ q q' : ℕ → ℝ)
    (hΔ_nonneg : 0 ≤ Δ a)
    (hΔ_anti : ∀ j, 1 ≤ j → j < a → Δ (j + 1) ≤ Δ j)
    (hpart : ∀ k, 1 ≤ k → k ≤ a → ∑ j ∈ Finset.Icc 1 k, q' j ≤ ∑ j ∈ Finset.Icc 1 k, q j) :
    ∑ j ∈ Finset.Icc 1 a, Δ j * q' j ≤ ∑ j ∈ Finset.Icc 1 a, Δ j * q j := by
  have habel : ∀ m : ℕ, 1 ≤ m → ∀ f : ℕ → ℝ,
      ∑ j ∈ Finset.Icc 1 m, Δ j * f j =
        Δ m * (∑ i ∈ Finset.Icc 1 m, f i) +
        ∑ k ∈ Finset.Ico 1 m, (Δ k - Δ (k + 1)) * (∑ i ∈ Finset.Icc 1 k, f i) := by
    intro m hm f
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ r hr ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ r + 1),
        Finset.sum_Ico_succ_top hr, ih]
      have hsplit : ∑ i ∈ Finset.Icc 1 (r + 1), f i =
          (∑ i ∈ Finset.Icc 1 r, f i) + f (r + 1) :=
        Finset.sum_Icc_succ_top (by omega : 1 ≤ r + 1) f
      rw [hsplit]
      ring
  rw [habel a ha q', habel a ha q]
  refine add_le_add ?_ ?_
  · exact mul_le_mul_of_nonneg_left (hpart a ha le_rfl) hΔ_nonneg
  · refine Finset.sum_le_sum fun k hk => ?_
    rcases Finset.mem_Ico.mp hk with ⟨hk1, hka⟩
    exact mul_le_mul_of_nonneg_left (hpart k hk1 hka.le) (sub_nonneg.mpr (hΔ_anti k hk1 hka))

private lemma sum_sqrt_repr_ge {p : ℕ} [NeZero p] (hp : p.Prime)
    {U V : Finset (ZMod p)} (hU : 1 ≤ U.card) (hV : 1 ≤ V.card)
    (hUV : U.card + V.card ≤ p) :
    let a := (min U.card V.card : ℝ)
    let b := (max U.card V.card : ℝ)
    (8 / 9 : ℝ) * (a + b) + (a - b) ^ 2 / (9 * b) - 2 ≤
      (∑ t : ZMod p, Real.sqrt (repr U V t : ℝ)) ^ 2 / (a * b) := by
  intro a b
  set an := min U.card V.card
  set bn := max U.card V.card
  have ha1 : 1 ≤ an := le_min hU hV
  have hab : an ≤ bn := min_le_max
  have hsum_ab : an + bn = U.card + V.card := min_add_max U.card V.card
  have ha_eq : (an : ℝ) = a := by simp [an, a]
  have hb_eq : (bn : ℝ) = b := by simp [bn, b]
  have hrep_le : ∀ t : ZMod p, repr U V t ≤ an := fun t =>
    le_min (repr_le_left U V t) (repr_le_right U V t)
  let q (j : ℕ) : ℝ := ((Finset.univ.filter fun t : ZMod p => j ≤ repr U V t).card : ℝ)
  let Δ (j : ℕ) : ℝ := Real.sqrt (j : ℝ) - Real.sqrt ((j - 1 : ℕ) : ℝ)
  -- Express ∑ t, √(repr U V t) = ∑ j ∈ Icc 1 an, Δ j * q j
  have htel_icc : ∀ m : ℕ, Real.sqrt (m : ℝ) = ∑ j ∈ Finset.Icc 1 m, Δ j := by
    intro m
    induction m with
    | zero => simp
    | succ r ihr =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ r + 1), ← ihr]
      simp only [Δ, Nat.add_sub_cancel]
      linarith
  have htel_single : ∀ m : ℕ, m ≤ an →
      Real.sqrt (m : ℝ) = ∑ j ∈ Finset.Icc 1 an, if j ≤ m then Δ j else 0 := by
    intro m hm
    rw [← Finset.sum_filter]
    have hfilt : (Finset.Icc 1 an).filter (· ≤ m) = Finset.Icc 1 m := by
      ext j; simp only [mem_filter, mem_Icc]; omega
    rw [hfilt]
    exact htel_icc m
  have hsum_eq : ∑ t : ZMod p, Real.sqrt (repr U V t : ℝ) =
      ∑ j ∈ Finset.Icc 1 an, Δ j * q j := by
    calc
      ∑ t : ZMod p, Real.sqrt (repr U V t : ℝ)
        = ∑ t : ZMod p, ∑ j ∈ Finset.Icc 1 an, if j ≤ repr U V t then Δ j else 0 :=
          Finset.sum_congr rfl fun t _ => htel_single (repr U V t) (hrep_le t)
      _ = ∑ j ∈ Finset.Icc 1 an, ∑ t : ZMod p, if j ≤ repr U V t then Δ j else 0 :=
          Finset.sum_comm
      _ = ∑ j ∈ Finset.Icc 1 an, Δ j * q j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  -- Partial sums of q equal ∑ t, min (repr U V t) k
  have hq_part : ∀ k : ℕ, 1 ≤ k → k ≤ an →
      (k : ℝ) * ((an : ℝ) + (bn : ℝ) - (k : ℝ)) ≤ ∑ j ∈ Finset.Icc 1 k, q j := by
    intro k hk1 hka
    have hnat : k * (U.card + V.card - k) ≤ ∑ j ∈ Finset.Icc 1 k,
        (Finset.univ.filter fun t : ZMod p => j ≤ repr U V t).card := by
      have hpol := pollard hp U V k hk1 (hka.trans (min_le_left _ _)) (hka.trans (min_le_right _ _))
      have hminp : min p (U.card + V.card - k) = U.card + V.card - k :=
        Nat.min_eq_right (by omega)
      rw [hminp] at hpol
      have hdouble : ∑ j ∈ Finset.Icc 1 k,
          (Finset.univ.filter fun t : ZMod p => j ≤ repr U V t).card =
          ∑ t : ZMod p, min (repr U V t) k := by
        simp_rw [Finset.card_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [← Finset.card_filter]
        have hf : (Finset.Icc 1 k).filter (· ≤ repr U V t) = Finset.Icc 1 (min (repr U V t) k) := by
          ext j; simp only [mem_filter, mem_Icc]; omega
        rw [hf, Nat.card_Icc]; omega
      rw [hdouble]; exact hpol
    have hcast : (k : ℝ) * ((an : ℝ) + (bn : ℝ) - (k : ℝ)) =
        ((k * (U.card + V.card - k) : ℕ) : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_sub (by omega : k ≤ U.card + V.card), ← hsum_ab, Nat.cast_add]
    rw [hcast]
    simpa only [q, Nat.cast_sum] using (Nat.cast_le (α := ℝ).mpr hnat)
  -- Compare with q' j = an + bn + 1 - 2 * j
  let q' (j : ℕ) : ℝ := (an : ℝ) + (bn : ℝ) + 1 - 2 * (j : ℝ)
  have hq'_part : ∀ k : ℕ, 1 ≤ k →
      ∑ j ∈ Finset.Icc 1 k, q' j = (k : ℝ) * ((an : ℝ) + (bn : ℝ) - (k : ℝ)) := by
    intro k hk1
    induction k, hk1 using Nat.le_induction with
    | base => simp [q']; ring
    | succ r hr ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ r + 1), ih]
      simp only [q']; push_cast; ring
  have hΔ_nonneg : 0 ≤ Δ an := by
    simp only [Δ]
    have : ((an - 1 : ℕ) : ℝ) ≤ (an : ℝ) := by exact_mod_cast Nat.sub_le an 1
    linarith [Real.sqrt_le_sqrt this]
  have hΔ_anti : ∀ j, 1 ≤ j → j < an → Δ (j + 1) ≤ Δ j := fun j hj _ => by
    simp only [Δ, Nat.add_sub_cancel]
    exact sqrt_diff_antitone j hj
  have habel := abel_sum_ge ha1 Δ q q' hΔ_nonneg hΔ_anti (fun k hk1 hka => by
    rw [hq'_part k hk1]; exact hq_part k hk1 hka)
  -- Evaluate ∑ j ∈ Icc 1 an, Δ j * q' j = (bn - an) * √an + 2 * ∑_{j=1}^{an-1} √j + √an
  have heval : ∑ j ∈ Finset.Icc 1 an, Δ j * q' j =
      ((bn : ℝ) - (an : ℝ)) * Real.sqrt (an : ℝ) +
      2 * (∑ j ∈ Finset.Ico 1 an, Real.sqrt (j : ℝ)) + Real.sqrt (an : ℝ) := by
    have haux : ∀ m : ℕ, 1 ≤ m →
        ∑ j ∈ Finset.Icc 1 m, Δ j * ((an : ℝ) + (bn : ℝ) + 1 - 2 * (j : ℝ)) =
          ((an : ℝ) + (bn : ℝ) + 1 - 2 * (m : ℝ)) * Real.sqrt (m : ℝ) +
          2 * (∑ j ∈ Finset.Ico 1 m, Real.sqrt (j : ℝ)) := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => simp [Δ]
      | succ r hr ih =>
        rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ r + 1),
          Finset.sum_Ico_succ_top hr, ih]
        simp only [Δ, Nat.add_sub_cancel]
        push_cast; ring
    have h1 := haux an ha1
    simpa only [q'] using h1.trans (by ring)
  have hsqrt_lb : Real.sqrt (an : ℝ) * ((bn : ℝ) + (an : ℝ) / 3) - 1 / 2 ≤
      ∑ t : ZMod p, Real.sqrt (repr U V t : ℝ) := by
    rw [hsum_eq]
    have h2 := sum_sqrt_ge an ha1
    linarith
  -- Square and divide by a * b
  have ha_pos : (0 : ℝ) < a := by rw [← ha_eq]; exact_mod_cast ha1
  have hb_pos : (0 : ℝ) < b := by
    rw [← hb_eq]; exact_mod_cast (ha1.trans hab)
  have ha_ge1 : (1 : ℝ) ≤ a := by rw [← ha_eq]; exact_mod_cast ha1
  have hab_R : a ≤ b := by rw [← ha_eq, ← hb_eq]; exact_mod_cast hab
  have hab_ge1 : (1 : ℝ) ≤ a * b := by nlinarith
  let X := Real.sqrt a * (b + a / 3)
  have hX_le : X ≤ 2 * a * b := by
    have hsq_le : Real.sqrt a ≤ a := by
      have : a ≤ a ^ 2 := by nlinarith
      exact (Real.sqrt_le_sqrt this).trans (by rw [Real.sqrt_sq ha_pos.le])
    have : Real.sqrt a * (b + a / 3) ≤ a * (b + b / 3) :=
      mul_le_mul hsq_le (by linarith) (add_nonneg hb_pos.le (div_nonneg ha_pos.le (by norm_num))) ha_pos.le
    dsimp only [X]
    nlinarith
  have hS_nonneg : 0 ≤ ∑ t : ZMod p, Real.sqrt (repr U V t : ℝ) :=
    Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  have hsq : X ^ 2 - 2 * a * b ≤ (∑ t : ZMod p, Real.sqrt (repr U V t : ℝ)) ^ 2 := by
    have h1 : X - 1 / 2 ≤ ∑ t : ZMod p, Real.sqrt (repr U V t : ℝ) := by
      rw [ha_eq, hb_eq] at hsqrt_lb
      exact hsqrt_lb
    by_cases hX12 : 1 / 2 ≤ X
    · have h2 : (X - 1 / 2) ^ 2 ≤ (∑ t : ZMod p, Real.sqrt (repr U V t : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (by linarith) h1 2
      nlinarith
    · have hX0 : 0 ≤ X := mul_nonneg (Real.sqrt_nonneg _)
        (add_nonneg hb_pos.le (div_nonneg ha_pos.le (by norm_num)))
      have hX2_le : X ^ 2 ≤ 1 / 4 := by nlinarith
      nlinarith [sq_nonneg (∑ t : ZMod p, Real.sqrt (repr U V t : ℝ))]
  have hX2 : X ^ 2 = a * (b + a / 3) ^ 2 := by
    dsimp only [X]; rw [mul_pow, Real.sq_sqrt ha_pos.le]
  rw [le_div_iff₀ (mul_pos ha_pos hb_pos)]
  have hid : ((8 / 9 : ℝ) * (a + b) + (a - b) ^ 2 / (9 * b) - 2) * (a * b) =
      a * (b + a / 3) ^ 2 - 2 * a * b := by
    field_simp [hb_pos.ne']; ring
  rw [hid, ← hX2]
  exact hsq

-- ============================================================
-- Part 3: Superadditivity of Phi(u) = (∑ √u)^2
-- ============================================================

private noncomputable def Phi {ι : Type*} [Fintype ι] (u : ι → ℝ) : ℝ :=
  (∑ t : ι, Real.sqrt (u t)) ^ 2

private lemma Phi_add {ι : Type*} [Fintype ι] {u v : ι → ℝ}
    (hu : ∀ t, 0 ≤ u t) (hv : ∀ t, 0 ≤ v t) :
    Phi u + Phi v ≤ Phi (fun t => u t + v t) := by
  unfold Phi
  simp_rw [sq, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun t' _ => ?_
  have h1 : 0 ≤ Real.sqrt (u t) * Real.sqrt (u t') + Real.sqrt (v t) * Real.sqrt (v t') := by
    positivity
  have h2 : 0 ≤ Real.sqrt (u t + v t) * Real.sqrt (u t' + v t') := by positivity
  have hsq : (Real.sqrt (u t) * Real.sqrt (u t') + Real.sqrt (v t) * Real.sqrt (v t')) ^ 2 ≤
      (Real.sqrt (u t + v t) * Real.sqrt (u t' + v t')) ^ 2 := by
    have hL : (Real.sqrt (u t) * Real.sqrt (u t') + Real.sqrt (v t) * Real.sqrt (v t')) ^ 2 =
        u t * u t' + v t * v t' +
          2 * (Real.sqrt (u t) * Real.sqrt (v t')) * (Real.sqrt (v t) * Real.sqrt (u t')) := by
      have hu1 := Real.sq_sqrt (hu t)
      have hu2 := Real.sq_sqrt (hu t')
      have hv1 := Real.sq_sqrt (hv t)
      have hv2 := Real.sq_sqrt (hv t')
      nlinarith
    have hR : (Real.sqrt (u t + v t) * Real.sqrt (u t' + v t')) ^ 2 =
        (u t + v t) * (u t' + v t') := by
      rw [mul_pow, Real.sq_sqrt (add_nonneg (hu t) (hv t)),
        Real.sq_sqrt (add_nonneg (hu t') (hv t'))]
    rw [hL, hR]
    have hcs : 2 * (Real.sqrt (u t) * Real.sqrt (v t')) * (Real.sqrt (v t) * Real.sqrt (u t')) ≤
        u t * v t' + v t * u t' := by
      have hsq0 : 0 ≤ (Real.sqrt (u t) * Real.sqrt (v t') - Real.sqrt (v t) * Real.sqrt (u t')) ^ 2 :=
        sq_nonneg _
      have hu1 := Real.sq_sqrt (hu t)
      have hu2 := Real.sq_sqrt (hu t')
      have hv1 := Real.sq_sqrt (hv t)
      have hv2 := Real.sq_sqrt (hv t')
      nlinarith
    linarith
  nlinarith

private lemma Phi_smul {ι : Type*} [Fintype ι] {c : ℝ} (hc : 0 ≤ c) (u : ι → ℝ) :
    Phi (fun t => c * u t) = c * Phi u := by
  unfold Phi
  have : (∑ t : ι, Real.sqrt (c * u t)) = Real.sqrt c * ∑ t : ι, Real.sqrt (u t) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => Real.sqrt_mul hc (u t)
  rw [this, mul_pow, Real.sq_sqrt hc]

private lemma Phi_sum {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (s : Finset κ) (f : κ → ι → ℝ) (hf : ∀ k ∈ s, ∀ t, 0 ≤ f k t) :
    ∑ k ∈ s, Phi (f k) ≤ Phi (fun t => ∑ k ∈ s, f k t) := by
  induction s using Finset.induction with
  | empty => simp [Phi]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hfs : ∀ k ∈ s, ∀ t, 0 ≤ f k t := fun k hk t => hf k (mem_insert_of_mem hk) t
    have hsum_nonneg : ∀ t, 0 ≤ ∑ k ∈ s, f k t := fun t =>
      Finset.sum_nonneg fun k hk => hfs k hk t
    have h1 : Phi (f a) + ∑ k ∈ s, Phi (f k) ≤ Phi (f a) + Phi (fun t => ∑ k ∈ s, f k t) :=
      add_le_add (le_refl _) (ih hfs)
    have h2 := Phi_add (hf a (mem_insert_self a s)) hsum_nonneg
    have heq : (fun t => f a t + ∑ k ∈ s, f k t) = (fun t => ∑ k ∈ insert a s, f k t) := by
      ext t; rw [Finset.sum_insert ha]
    rw [heq] at h2
    exact h1.trans h2

-- ============================================================
-- Part 4: Discrete Orthogonal Legendre-Bessel Inequality
-- ============================================================

private lemma sum_odd_pow1 (s : ℕ) :
    ∑ k ∈ Finset.range s, (2 * (k : ℝ) + 1) = (s : ℝ) ^ 2 := by
  induction s with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private lemma sum_odd_pow2 (s : ℕ) :
    ∑ k ∈ Finset.range s, (2 * (k : ℝ) + 1) ^ 2 = (s : ℝ) * (4 * (s : ℝ) ^ 2 - 1) / 3 := by
  induction s with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private lemma sum_odd_pow3 (s : ℕ) :
    ∑ k ∈ Finset.range s, (2 * (k : ℝ) + 1) ^ 3 = (s : ℝ) ^ 2 * (2 * (s : ℝ) ^ 2 - 1) := by
  induction s with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private lemma sum_odd_pow4 (s : ℕ) :
    ∑ k ∈ Finset.range s, (2 * (k : ℝ) + 1) ^ 4 =
      (s : ℝ) * (48 * (s : ℝ) ^ 4 - 40 * (s : ℝ) ^ 2 + 7) / 15 := by
  induction s with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private lemma legendre_moments {s : ℕ} (hs : 1 ≤ s) :
    let u (k : Fin s) : ℝ := (2 * (k : ℝ) + 1) / (s : ℝ) - 1
    (∑ k : Fin s, u k = 0) ∧
    (∑ k : Fin s, (u k) ^ 2 = ((s : ℝ) ^ 2 - 1) / (3 * (s : ℝ))) ∧
    (∑ k : Fin s, (u k) ^ 3 = 0) ∧
    (∑ k : Fin s, (u k) ^ 4 = ((s : ℝ) ^ 2 - 1) * (3 * (s : ℝ) ^ 2 - 7) / (15 * (s : ℝ) ^ 3)) := by
  intro u
  have hs0 : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hp1 : ∑ k : Fin s, (2 * (k : ℝ) + 1) = (s : ℝ) ^ 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => 2 * (k : ℝ) + 1) s]; exact sum_odd_pow1 s
  have hp2 : ∑ k : Fin s, (2 * (k : ℝ) + 1) ^ 2 = (s : ℝ) * (4 * (s : ℝ) ^ 2 - 1) / 3 := by
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => (2 * (k : ℝ) + 1) ^ 2) s]; exact sum_odd_pow2 s
  have hp3 : ∑ k : Fin s, (2 * (k : ℝ) + 1) ^ 3 = (s : ℝ) ^ 2 * (2 * (s : ℝ) ^ 2 - 1) := by
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => (2 * (k : ℝ) + 1) ^ 3) s]; exact sum_odd_pow3 s
  have hp4 : ∑ k : Fin s, (2 * (k : ℝ) + 1) ^ 4 =
      (s : ℝ) * (48 * (s : ℝ) ^ 4 - 40 * (s : ℝ) ^ 2 + 7) / 15 := by
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => (2 * (k : ℝ) + 1) ^ 4) s]; exact sum_odd_pow4 s
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [u, Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, hp1]
    field_simp [hs0.ne']; ring
  · have h : ∀ k : Fin s, (u k) ^ 2 =
        (2 * (k : ℝ) + 1) ^ 2 / (s : ℝ) ^ 2 - 2 * (2 * (k : ℝ) + 1) / (s : ℝ) + 1 := fun k => by
      dsimp only [u]; field_simp [hs0.ne']; ring
    simp_rw [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, hp1, hp2]
    field_simp [hs0.ne']; ring
  · have h : ∀ k : Fin s, (u k) ^ 3 =
        (2 * (k : ℝ) + 1) ^ 3 / (s : ℝ) ^ 3 - 3 * (2 * (k : ℝ) + 1) ^ 2 / (s : ℝ) ^ 2 +
        3 * (2 * (k : ℝ) + 1) / (s : ℝ) - 1 := fun k => by
      dsimp only [u]; field_simp [hs0.ne']; ring
    simp only [h, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, hp1, hp2, hp3]
    field_simp [hs0.ne']; ring
  · have h : ∀ k : Fin s, (u k) ^ 4 =
        (2 * (k : ℝ) + 1) ^ 4 / (s : ℝ) ^ 4 - 4 * (2 * (k : ℝ) + 1) ^ 3 / (s : ℝ) ^ 3 +
        6 * (2 * (k : ℝ) + 1) ^ 2 / (s : ℝ) ^ 2 - 4 * (2 * (k : ℝ) + 1) / (s : ℝ) + 1 := fun k => by
      dsimp only [u]; field_simp [hs0.ne']; ring
    simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, hp1, hp2, hp3, hp4]
    field_simp [hs0.ne']; ring

private lemma discrete_legendre_bessel {s : ℕ} (hs : 3 ≤ s) (x : Fin s → ℝ)
    (hx1 : ∑ k : Fin s, x k = 1) :
    let μ := (∑ k : Fin s, (2 * (k : ℝ) + 1) * x k) / (s : ℝ)
    let ν := (∑ k : Fin s, (3 * (k : ℝ) ^ 2 + 3 * (k : ℝ) + 1) * x k) / (s : ℝ) ^ 2
    (1 : ℝ) / (s : ℝ) + (3 / (s : ℝ)) * (μ - 1) ^ 2 +
      (5 / (s : ℝ)) * (2 * ν - 3 * μ + 1) ^ 2 ≤ ∑ k : Fin s, x k ^ 2 := by
  intro μ ν
  have hs0 : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have hs3 : (3 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  let u (k : Fin s) : ℝ := (2 * (k : ℝ) + 1) / (s : ℝ) - 1
  let L₀ (_ : Fin s) : ℝ := 1
  let L₁ (k : Fin s) : ℝ := u k
  let L₂ (k : Fin s) : ℝ := (3 * (u k) ^ 2 - (1 - 1 / (s : ℝ) ^ 2)) / 2
  obtain ⟨hu1, hu2, hu3, hu4⟩ := legendre_moments (by omega : 1 ≤ s)
  change ∑ k : Fin s, u k = 0 at hu1
  change ∑ k : Fin s, (u k) ^ 2 = ((s : ℝ) ^ 2 - 1) / (3 * (s : ℝ)) at hu2
  change ∑ k : Fin s, (u k) ^ 3 = 0 at hu3
  change ∑ k : Fin s, (u k) ^ 4 =
      ((s : ℝ) ^ 2 - 1) * (3 * (s : ℝ) ^ 2 - 7) / (15 * (s : ℝ) ^ 3) at hu4
  -- Inner products of L₀, L₁, L₂
  have h00 : ∑ k : Fin s, L₀ k * L₀ k = (s : ℝ) := by simp [L₀]
  have h01 : ∑ k : Fin s, L₀ k * L₁ k = 0 := by simpa [L₀, L₁] using hu1
  have h11 : ∑ k : Fin s, L₁ k * L₁ k = ((s : ℝ) ^ 2 - 1) / (3 * (s : ℝ)) := by
    simpa [L₁, sq] using hu2
  have h02 : ∑ k : Fin s, L₀ k * L₂ k = 0 := by
    have h : ∀ k : Fin s, L₀ k * L₂ k = (3 / 2 : ℝ) * (u k) ^ 2 - (1 - 1 / (s : ℝ) ^ 2) / 2 :=
      fun k => by dsimp only [L₀, L₂]; ring
    simp_rw [h, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, hu2]
    field_simp [hs0.ne']; ring
  have h12 : ∑ k : Fin s, L₁ k * L₂ k = 0 := by
    have h : ∀ k : Fin s, L₁ k * L₂ k = (3 / 2 : ℝ) * (u k) ^ 3 - (1 - 1 / (s : ℝ) ^ 2) / 2 * u k :=
      fun k => by dsimp only [L₁, L₂]; ring
    simp_rw [h, Finset.sum_sub_distrib, ← Finset.mul_sum, hu3, hu1]
    ring
  have h22 : ∑ k : Fin s, L₂ k * L₂ k =
      ((s : ℝ) ^ 2 - 1) * ((s : ℝ) ^ 2 - 4) / (5 * (s : ℝ) ^ 3) := by
    have h : ∀ k : Fin s, L₂ k * L₂ k =
        (9 / 4 : ℝ) * (u k) ^ 4 - (3 / 2 : ℝ) * (1 - 1 / (s : ℝ) ^ 2) * (u k) ^ 2 +
        (1 - 1 / (s : ℝ) ^ 2) ^ 2 / 4 := fun k => by dsimp only [L₂]; ring
    simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hu4, hu2]
    field_simp [hs0.ne']; ring
  -- Inner products with x
  have hxL0 : ∑ k : Fin s, x k * L₀ k = 1 := by simpa [L₀] using hx1
  have hxL1 : ∑ k : Fin s, x k * L₁ k = μ - 1 := by
    have h : ∀ k : Fin s, x k * L₁ k = (2 * (k : ℝ) + 1) * x k / (s : ℝ) - x k := fun k => by
      dsimp only [L₁, u]; ring
    simp_rw [h, Finset.sum_sub_distrib, ← Finset.sum_div, hx1]; rfl
  have hxL2 : ∑ k : Fin s, x k * L₂ k = 2 * ν - 3 * μ + 1 := by
    have h : ∀ k : Fin s, x k * L₂ k =
        2 * ((3 * (k : ℝ) ^ 2 + 3 * (k : ℝ) + 1) * x k) / (s : ℝ) ^ 2 -
        3 * ((2 * (k : ℝ) + 1) * x k) / (s : ℝ) + x k := fun k => by
      dsimp only [L₂, u]; field_simp [hs0.ne']; ring
    simp_rw [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div,
      ← Finset.mul_sum, hx1]
    dsimp only [μ, ν]; ring
  -- Bessel's inequality: ∑ (x k - c₀ L₀ k - c₁ L₁ k - c₂ L₂ k)^2 ≥ 0
  set n₀ := ∑ k : Fin s, L₀ k * L₀ k
  set n₁ := ∑ k : Fin s, L₁ k * L₁ k
  set n₂ := ∑ k : Fin s, L₂ k * L₂ k
  have hn₀ : 0 < n₀ := by rw [h00]; exact hs0
  have hn₁ : 0 < n₁ := by
    rw [h11]; exact div_pos (by nlinarith) (by linarith)
  have hn₂ : 0 < n₂ := by
    rw [h22]; exact div_pos (mul_pos (by nlinarith) (by nlinarith)) (by positivity)
  set c₀ := (∑ k : Fin s, x k * L₀ k) / n₀
  set c₁ := (∑ k : Fin s, x k * L₁ k) / n₁
  set c₂ := (∑ k : Fin s, x k * L₂ k) / n₂
  have hbessel : c₀ ^ 2 * n₀ + c₁ ^ 2 * n₁ + c₂ ^ 2 * n₂ ≤ ∑ k : Fin s, x k ^ 2 := by
    have hnn : 0 ≤ ∑ k : Fin s, (x k - c₀ * L₀ k - c₁ * L₁ k - c₂ * L₂ k) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hexp : ∑ k : Fin s, (x k - c₀ * L₀ k - c₁ * L₁ k - c₂ * L₂ k) ^ 2 =
        (∑ k : Fin s, x k ^ 2) - 2 * c₀ * (∑ k : Fin s, x k * L₀ k) -
        2 * c₁ * (∑ k : Fin s, x k * L₁ k) - 2 * c₂ * (∑ k : Fin s, x k * L₂ k) +
        c₀ ^ 2 * n₀ + c₁ ^ 2 * n₁ + c₂ ^ 2 * n₂ +
        2 * c₀ * c₁ * (∑ k : Fin s, L₀ k * L₁ k) +
        2 * c₀ * c₂ * (∑ k : Fin s, L₀ k * L₂ k) +
        2 * c₁ * c₂ * (∑ k : Fin s, L₁ k * L₂ k) := by
      have hterm : ∀ k : Fin s, (x k - c₀ * L₀ k - c₁ * L₁ k - c₂ * L₂ k) ^ 2 =
          x k ^ 2 - 2 * c₀ * (x k * L₀ k) - 2 * c₁ * (x k * L₁ k) - 2 * c₂ * (x k * L₂ k) +
          c₀ ^ 2 * (L₀ k * L₀ k) + c₁ ^ 2 * (L₁ k * L₁ k) + c₂ ^ 2 * (L₂ k * L₂ k) +
          2 * c₀ * c₁ * (L₀ k * L₁ k) + 2 * c₀ * c₂ * (L₀ k * L₂ k) +
          2 * c₁ * c₂ * (L₁ k * L₂ k) := fun k => by ring
      simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rfl
    rw [hexp, h01, h02, h12] at hnn
    have hc0 : c₀ * n₀ = ∑ k : Fin s, x k * L₀ k := div_mul_cancel₀ _ hn₀.ne'
    have hc1 : c₁ * n₁ = ∑ k : Fin s, x k * L₁ k := div_mul_cancel₀ _ hn₁.ne'
    have hc2 : c₂ * n₂ = ∑ k : Fin s, x k * L₂ k := div_mul_cancel₀ _ hn₂.ne'
    rw [← hc0, ← hc1, ← hc2] at hnn
    linarith [show 2 * c₀ * (c₀ * n₀) = 2 * (c₀ ^ 2 * n₀) by ring,
      show 2 * c₁ * (c₁ * n₁) = 2 * (c₁ ^ 2 * n₁) by ring,
      show 2 * c₂ * (c₂ * n₂) = 2 * (c₂ ^ 2 * n₂) by ring]
  have ht0 : c₀ ^ 2 * n₀ = 1 / (s : ℝ) := by
    dsimp only [c₀]; rw [hxL0, h00]; field_simp [hs0.ne']
  have hn1_le : n₁ ≤ (s : ℝ) / 3 := by
    rw [h11, div_le_div_iff₀ (by linarith) (by norm_num)]; nlinarith
  have hn2_le : n₂ ≤ (s : ℝ) / 5 := by
    rw [h22, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have ht1 : (3 / (s : ℝ)) * (μ - 1) ^ 2 ≤ c₁ ^ 2 * n₁ := by
    have h1 : c₁ ^ 2 * n₁ = (μ - 1) ^ 2 / n₁ := by
      dsimp only [c₁]; rw [hxL1]; field_simp [hn₁.ne']
    rw [h1]
    have hdiv : 3 / (s : ℝ) ≤ 1 / n₁ := by
      rw [div_le_div_iff₀ hs0 hn₁]; linarith
    exact (mul_le_mul_of_nonneg_right hdiv (sq_nonneg (μ - 1))).trans_eq (by ring)
  have ht2 : (5 / (s : ℝ)) * (2 * ν - 3 * μ + 1) ^ 2 ≤ c₂ ^ 2 * n₂ := by
    have h1 : c₂ ^ 2 * n₂ = (2 * ν - 3 * μ + 1) ^ 2 / n₂ := by
      dsimp only [c₂]; rw [hxL2]; field_simp [hn₂.ne']
    rw [h1]
    have hdiv : 5 / (s : ℝ) ≤ 1 / n₂ := by
      rw [div_le_div_iff₀ hs0 hn₂]; linarith
    exact (mul_le_mul_of_nonneg_right hdiv (sq_nonneg (2 * ν - 3 * μ + 1))).trans_eq (by ring)
  linarith

-- ============================================================
-- Part 5: 1-Variable Rational Bound F(u) >= 9.020 on [0.18, 0.5]
-- ============================================================

private noncomputable def J_one (s r m : ℝ) : ℝ :=
  let g := 8 / (9 * s * r)
  let a2 := 1 / (9 * s * r * m)
  let d : ℝ := 141 / 100
  (g * s + d / s) -
    (g * s - a2 * s ^ 2 / 2) ^ 2 / (4 * (3 * d / s - a2 * s ^ 2)) -
    (a2 * s ^ 2 / 2) ^ 2 / (20 * d / s)

private lemma J_one_scale {s r m t : ℝ} (hs : 0 < s) (hr : 0 < r) (hm : 0 < m) (ht : 0 < t) :
    J_one (t * s) (t * r) (t * m) = J_one s r m / t := by
  unfold J_one
  have h1 : 8 / (9 * (t * s) * (t * r)) * (t * s) = 8 / (9 * r) / t := by
    field_simp [hs.ne', hr.ne', ht.ne']
  have h2 : 1 / (9 * (t * s) * (t * r) * (t * m)) * (t * s) ^ 2 = s / (9 * r * m) / t := by
    field_simp [hs.ne', hr.ne', hm.ne', ht.ne']
  have h3 : 8 / (9 * s * r) * s = 8 / (9 * r) := by field_simp [hs.ne', hr.ne']
  have h4 : 1 / (9 * s * r * m) * s ^ 2 = s / (9 * r * m) := by
    field_simp [hs.ne', hr.ne', hm.ne']
  dsimp only
  rw [h1, h2, h3, h4]
  have h5 : (141 / 100 : ℝ) / (t * s) = (141 / 100 : ℝ) / s / t := by field_simp [hs.ne', ht.ne']
  have h6 : 3 * (141 / 100 : ℝ) / (t * s) = 3 * (141 / 100 : ℝ) / s / t := by
    field_simp [hs.ne', ht.ne']
  have h7 : 20 * (141 / 100 : ℝ) / (t * s) = 20 * (141 / 100 : ℝ) / s / t := by
    field_simp [hs.ne', ht.ne']
  rw [h5, h6, h7]
  by_cases hd : 3 * (141 / 100 : ℝ) / s - s / (9 * r * m) = 0
  · have hd' : 3 * (141 / 100 : ℝ) / s / t - s / (9 * r * m) / t = 0 := by
      rw [← sub_div, hd, zero_div]
    rw [hd, hd']
    field_simp [hs.ne', hr.ne', hm.ne', ht.ne']; ring
  · field_simp [hs.ne', hr.ne', hm.ne', ht.ne', hd]

private lemma J_one_rewrite {u : ℝ} (hu_pos : 0 < u) (hv_pos : 0 < 1 - u) :
    J_one u (1 - u) (1 - u) + J_one (1 - u) u (1 - u) =
      (8 / 9 + 141 / 100 : ℝ) / (u * (1 - u)) -
      (8 / (9 * (1 - u)) - u / (18 * (1 - u) ^ 2)) ^ 2 /
        (4 * (3 * (141 / 100) / u - u / (9 * (1 - u) ^ 2))) -
      (5 / (6 * u)) ^ 2 / (4 * (3 * (141 / 100) / (1 - u) - 1 / (9 * u))) -
      u ^ 3 / (6480 * (141 / 100) * (1 - u) ^ 4) -
      (1 - u) / (6480 * (141 / 100) * u ^ 2) := by
  set v := 1 - u
  unfold J_one
  have h1 : 8 / (9 * u * v) * u = 8 / (9 * v) := by field_simp [hu_pos.ne', hv_pos.ne']
  have h2 : 1 / (9 * u * v * v) * u ^ 2 = u / (9 * v ^ 2) := by
    field_simp [hu_pos.ne', hv_pos.ne']
  have h3 : 8 / (9 * v * u) * v = 8 / (9 * u) := by field_simp [hu_pos.ne', hv_pos.ne']
  have h4 : 1 / (9 * v * u * v) * v ^ 2 = 1 / (9 * u) := by
    field_simp [hu_pos.ne', hv_pos.ne']
  dsimp only
  rw [h1, h2, h3, h4]
  have hbase : 8 / (9 * v) + 141 / 100 / u + (8 / (9 * u) + 141 / 100 / v) =
      (8 / 9 + 141 / 100 : ℝ) / (u * v) := by
    have huv : u + v = 1 := by dsimp only [v]; ring
    field_simp [hu_pos.ne', hv_pos.ne']
    nlinarith
  have hx1 : 8 / (9 * v) - u / (9 * v ^ 2) / 2 = 8 / (9 * v) - u / (18 * v ^ 2) := by ring
  have hx2 : 8 / (9 * u) - 1 / (9 * u) / 2 = 5 / (6 * u) := by ring
  have hy1 : (u / (9 * v ^ 2) / 2) ^ 2 / (20 * (141 / 100) / u) =
      u ^ 3 / (6480 * (141 / 100) * v ^ 4) := by field_simp [hu_pos.ne', hv_pos.ne']; ring
  have hy2 : (1 / (9 * u) / 2) ^ 2 / (20 * (141 / 100) / v) =
      v / (6480 * (141 / 100) * u ^ 2) := by field_simp [hu_pos.ne', hv_pos.ne']; ring
  rw [hx1, hx2, hy1, hy2]
  linarith

private lemma J_one_interval {u lo hi : ℝ} (hlo : 18 / 100 ≤ lo) (hhi : hi ≤ 1 / 2)
    (hu1 : lo ≤ u) (hu2 : u ≤ hi)
    (hcheck : (8 / 9 + 141 / 100 : ℝ) / (hi * (1 - hi)) -
      (8 / (9 * (1 - hi)) - lo / (18 * (1 - lo) ^ 2)) ^ 2 /
        (4 * (3 * (141 / 100) / hi - hi / (9 * (1 - hi) ^ 2))) -
      (5 / (6 * lo)) ^ 2 / (4 * (3 * (141 / 100) / (1 - lo) - 1 / (9 * lo))) -
      hi ^ 3 / (6480 * (141 / 100) * (1 - hi) ^ 4) -
      (1 - lo) / (6480 * (141 / 100) * lo ^ 2) ≥ 902 / 100) :
    (902 / 100 : ℝ) ≤ J_one u (1 - u) (1 - u) + J_one (1 - u) u (1 - u) := by
  set v := 1 - u
  have hu_pos : 0 < u := by linarith
  have hv_pos : 0 < v := by linarith
  have hlo_pos : 0 < lo := by linarith
  have hhi_pos : 0 < hi := by linarith
  have h1lo : 0 < 1 - lo := by linarith
  have h1hi : 0 < 1 - hi := by linarith
  have hv1 : 1 - hi ≤ v := by linarith
  have hv2 : v ≤ 1 - lo := by linarith
  rw [J_one_rewrite hu_pos hv_pos]
  -- 1. Base lower bound: u * v <= hi * (1 - hi) since u <= hi <= 1/2
  have hbase_le : (8 / 9 + 141 / 100 : ℝ) / (hi * (1 - hi)) ≤
      (8 / 9 + 141 / 100 : ℝ) / (u * v) := by
    apply div_le_div_of_nonneg_left (by norm_num) (mul_pos hu_pos hv_pos)
    have : u * (1 - u) ≤ hi * (1 - hi) := by nlinarith
    simpa only [v] using this
  -- 2. x1 upper bound
  have hden1_pos : 0 < 4 * (3 * (141 / 100 : ℝ) / hi - hi / (9 * (1 - hi) ^ 2)) := by
    have h1 : (282 / 100 : ℝ) ≤ (141 / 100 : ℝ) / hi := by
      rw [le_div_iff₀ hhi_pos]; linarith
    have h1' : 3 * (141 / 100 : ℝ) / hi = 3 * ((141 / 100 : ℝ) / hi) := by ring
    have h2 : hi / (9 * (1 - hi) ^ 2) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    linarith
  have hden1_le : 4 * (3 * (141 / 100 : ℝ) / hi - hi / (9 * (1 - hi) ^ 2)) ≤
      4 * (3 * (141 / 100 : ℝ) / u - u / (9 * v ^ 2)) := by
    have h1 : 3 * (141 / 100 : ℝ) / hi ≤ 3 * (141 / 100 : ℝ) / u :=
      div_le_div_of_nonneg_left (by norm_num) hu_pos hu2
    have h2 : u / (9 * v ^ 2) ≤ hi / (9 * (1 - hi) ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : (1 - hi) ^ 2 ≤ v ^ 2 := by nlinarith
      nlinarith
    linarith
  have hnum1_nn : 0 ≤ 8 / (9 * v) - u / (18 * v ^ 2) := by
    rw [sub_nonneg, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hnum1_le : 8 / (9 * v) - u / (18 * v ^ 2) ≤
      8 / (9 * (1 - hi)) - lo / (18 * (1 - lo) ^ 2) := by
    have h1 : 8 / (9 * v) ≤ 8 / (9 * (1 - hi)) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
    have h2 : lo / (18 * (1 - lo) ^ 2) ≤ u / (18 * v ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : v ^ 2 ≤ (1 - lo) ^ 2 := by nlinarith
      nlinarith
    linarith
  have hx1_le : (8 / (9 * v) - u / (18 * v ^ 2)) ^ 2 /
      (4 * (3 * (141 / 100 : ℝ) / u - u / (9 * v ^ 2))) ≤
      (8 / (9 * (1 - hi)) - lo / (18 * (1 - lo) ^ 2)) ^ 2 /
      (4 * (3 * (141 / 100 : ℝ) / hi - hi / (9 * (1 - hi) ^ 2))) :=
    div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ hnum1_nn hnum1_le 2) hden1_pos hden1_le
  -- 3. x2 upper bound
  have hden2_pos : 0 < 4 * (3 * (141 / 100 : ℝ) / (1 - lo) - 1 / (9 * lo)) := by
    have h1 : (141 / 100 : ℝ) ≤ (141 / 100 : ℝ) / (1 - lo) := by
      rw [le_div_iff₀ h1lo]; nlinarith
    have h1' : 3 * (141 / 100 : ℝ) / (1 - lo) = 3 * ((141 / 100 : ℝ) / (1 - lo)) := by ring
    have h2 : 1 / (9 * lo) ≤ 1 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    linarith
  have hden2_le : 4 * (3 * (141 / 100 : ℝ) / (1 - lo) - 1 / (9 * lo)) ≤
      4 * (3 * (141 / 100 : ℝ) / v - 1 / (9 * u)) := by
    have h1 : 3 * (141 / 100 : ℝ) / (1 - lo) ≤ 3 * (141 / 100 : ℝ) / v :=
      div_le_div_of_nonneg_left (by norm_num) hv_pos hv2
    have h2 : 1 / (9 * u) ≤ 1 / (9 * lo) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
    linarith
  have hnum2_le : 5 / (6 * u) ≤ 5 / (6 * lo) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  have hx2_le : (5 / (6 * u)) ^ 2 / (4 * (3 * (141 / 100 : ℝ) / v - 1 / (9 * u))) ≤
      (5 / (6 * lo)) ^ 2 / (4 * (3 * (141 / 100 : ℝ) / (1 - lo) - 1 / (9 * lo))) :=
    div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ (by positivity) hnum2_le 2) hden2_pos hden2_le
  -- 4. y1 upper bound
  have hy1_le : u ^ 3 / (6480 * (141 / 100 : ℝ) * v ^ 4) ≤
      hi ^ 3 / (6480 * (141 / 100 : ℝ) * (1 - hi) ^ 4) := by
    apply div_le_div₀ (by positivity) (pow_le_pow_left₀ hu_pos.le hu2 3) (by positivity)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h1hi.le hv1 4) (by norm_num)
  -- 5. y2 upper bound
  have hy2_le : v / (6480 * (141 / 100 : ℝ) * u ^ 2) ≤
      (1 - lo) / (6480 * (141 / 100 : ℝ) * lo ^ 2) := by
    apply div_le_div₀ (by linarith) hv2 (by positivity)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlo_pos.le hu1 2) (by norm_num)
  linarith

private lemma F_ge_902 {u : ℝ} (hu1 : 18 / 100 ≤ u) (hu2 : u ≤ 1 / 2) :
    (902 / 100 : ℝ) ≤ J_one u (1 - u) (1 - u) + J_one (1 - u) u (1 - u) := by
  by_cases h1 : u ≤ 25 / 100
  · exact J_one_interval (lo := 18 / 100) (hi := 25 / 100) (by norm_num) (by norm_num) hu1 h1 (by norm_num)
  · by_cases h2 : u ≤ 35 / 100
    · exact J_one_interval (lo := 25 / 100) (hi := 35 / 100) (by norm_num) (by norm_num) (by linarith) h2 (by norm_num)
    · by_cases h3 : u ≤ 42 / 100
      · exact J_one_interval (lo := 35 / 100) (hi := 42 / 100) (by norm_num) (by norm_num) (by linarith) h3 (by norm_num)
      · by_cases h4 : u ≤ 46 / 100
        · exact J_one_interval (lo := 42 / 100) (hi := 46 / 100) (by norm_num) (by norm_num) (by linarith) h4 (by norm_num)
        · by_cases h5 : u ≤ 475 / 1000
          · exact J_one_interval (lo := 46 / 100) (hi := 475 / 1000) (by norm_num) (by norm_num) (by linarith) h5 (by norm_num)
          · by_cases h6 : u ≤ 488 / 1000
            · exact J_one_interval (lo := 475 / 1000) (hi := 488 / 1000) (by norm_num) (by norm_num) (by linarith) h6 (by norm_num)
            · by_cases h7 : u ≤ 492 / 1000
              · exact J_one_interval (lo := 488 / 1000) (hi := 492 / 1000) (by norm_num) (by norm_num) (by linarith) h7 (by norm_num)
              · by_cases h8 : u ≤ 496 / 1000
                · exact J_one_interval (lo := 492 / 1000) (hi := 496 / 1000) (by norm_num) (by norm_num) (by linarith) h8 (by norm_num)
                · exact J_one_interval (lo := 496 / 1000) (hi := 1 / 2) (by norm_num) (by norm_num) (by linarith) hu2 (by norm_num)

private lemma J_bessel_symm_ge {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hsum : α + β ≤ 1) (hsmall : (141 / 100 : ℝ) * (1 / α + 1 / β) < 902 / 100) :
    (902 / 100 : ℝ) ≤ J_one α β (max α β) + J_one β α (max α β) := by
  have haux : ∀ a b : ℝ, 0 < a → a ≤ b → a + b ≤ 1 →
      (141 / 100 : ℝ) * (1 / a + 1 / b) < 902 / 100 →
      (902 / 100 : ℝ) ≤ J_one a b b + J_one b a b := by
    intro a b ha hab hab1 hsm
    have hb : 0 < b := lt_of_lt_of_le ha hab
    set t := a + b
    have ht : 0 < t := by linarith
    set u := a / t
    have hu_eq : t * u = a := mul_div_cancel₀ a ht.ne'
    have hv_eq : t * (1 - u) = b := by dsimp only [u, t]; field_simp [ht.ne']; ring
    have hu_le : u ≤ 1 / 2 := by
      dsimp only [u, t]; rw [div_le_iff₀ ht]; linarith
    have hu_ge : 18 / 100 ≤ u := by
      by_contra! hlt
      have h1 : (141 / 100 : ℝ) * (1 / u + 1 / (1 - u)) ≤ (141 / 100 : ℝ) * (1 / a + 1 / b) := by
        have hpos : 0 < u := div_pos ha ht
        have h1u : 0 < 1 - u := by linarith
        have : 1 / a + 1 / b = (1 / u + 1 / (1 - u)) / t := by
          rw [← hu_eq, ← hv_eq]; field_simp [ht.ne', hpos.ne', h1u.ne']
        rw [this]
        have hsum_pos : 0 ≤ 1 / u + 1 / (1 - u) := by positivity
        have : (1 / u + 1 / (1 - u)) ≤ (1 / u + 1 / (1 - u)) / t := by
          rw [le_div_iff₀ ht]; nlinarith
        linarith
      have h2 : (902 / 100 : ℝ) ≤ (141 / 100 : ℝ) * (1 / u + 1 / (1 - u)) := by
        have hpos : 0 < u := div_pos ha ht
        have h1u : 0 < 1 - u := by linarith
        have hle1 : (1 / (18 / 100 : ℝ)) ≤ 1 / u :=
          div_le_div_of_nonneg_left (by norm_num) hpos hlt.le
        have hle2 : 1 ≤ 1 / (1 - u) := by rw [le_div_iff₀ h1u]; linarith
        linarith
      linarith
    have hF := F_ge_902 hu_ge hu_le
    have hu_pos : 0 < u := by linarith
    have hv_pos : 0 < 1 - u := by linarith
    have hs1 := J_one_scale hu_pos hv_pos hv_pos ht
    have hs2 := J_one_scale hv_pos hu_pos hv_pos ht
    rw [hu_eq, hv_eq] at hs1 hs2
    rw [hs1, hs2, ← add_div]
    rw [le_div_iff₀ ht]
    nlinarith
  rcases le_total α β with h | h
  · rw [max_eq_right h]
    exact haux α β hα h hsum hsmall
  · rw [max_eq_left h, add_comm]
    exact haux β α hβ h (by linarith) (by linarith)

-- ============================================================
-- Part 6: Layer-Cake Decomposition & Main Assembly
-- ============================================================

private lemma one_side_bessel_lower {s : ℕ} (hs : 3 ≤ s) {α β m : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hm : 0 < m)
    (hcX2_pos : 0 < 3 * (141 / 100 : ℝ) / α - (1 / (9 * α * β * m)) * α ^ 2)
    (x : Fin s → ℝ) (hx1 : ∑ k : Fin s, x k = 1) :
    let E1 := (∑ k : Fin s, (2 * (k : ℝ) + 1) * x k) * (α / (s : ℝ))
    let E2 := (∑ k : Fin s, (3 * (k : ℝ) ^ 2 + 3 * (k : ℝ) + 1) * x k) * (α / (s : ℝ)) ^ 2
    J_one α β m ≤ (8 / (9 * α * β)) * E1 + (1 / (9 * α * β * m)) * (E2 - E1 ^ 2) +
      (141 / 100 : ℝ) * ((s : ℝ) / α) * (∑ k : Fin s, x k ^ 2) := by
  intro E1 E2
  have hs0 : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  let μ := (∑ k : Fin s, (2 * (k : ℝ) + 1) * x k) / (s : ℝ)
  let ν := (∑ k : Fin s, (3 * (k : ℝ) ^ 2 + 3 * (k : ℝ) + 1) * x k) / (s : ℝ) ^ 2
  have hE1 : E1 = α * μ := by dsimp only [E1, μ]; ring
  have hE2 : E2 = α ^ 2 * ν := by dsimp only [E2, ν]; ring
  have hbess := discrete_legendre_bessel hs x hx1
  have hmul : (141 / 100 : ℝ) / α * (1 + 3 * (μ - 1) ^ 2 + 5 * (2 * ν - 3 * μ + 1) ^ 2) ≤
      (141 / 100 : ℝ) * ((s : ℝ) / α) * (∑ k : Fin s, x k ^ 2) := by
    have h1 := mul_le_mul_of_nonneg_left hbess (show (0 : ℝ) ≤ (141 / 100 : ℝ) * ((s : ℝ) / α) by positivity)
    have h2 : (141 / 100 : ℝ) / α * (1 + 3 * (μ - 1) ^ 2 + 5 * (2 * ν - 3 * μ + 1) ^ 2) =
        (141 / 100 : ℝ) * ((s : ℝ) / α) *
          ((1 : ℝ) / (s : ℝ) + (3 / (s : ℝ)) * (μ - 1) ^ 2 +
           (5 / (s : ℝ)) * (2 * ν - 3 * μ + 1) ^ 2) := by
      field_simp [hs0.ne', hα.ne']
    rw [h2]; exact h1
  set X := μ - 1
  set Y := 2 * ν - 3 * μ + 1
  have hμ : μ = 1 + X := by dsimp only [X]; ring
  have hν : ν = (Y + 3 * X + 2) / 2 := by dsimp only [X, Y]; ring
  set g := 8 / (9 * α * β)
  set a2 := 1 / (9 * α * β * m)
  set d : ℝ := 141 / 100
  have hquad : g * E1 + a2 * (E2 - E1 ^ 2) +
      d / α * (1 + 3 * X ^ 2 + 5 * Y ^ 2) =
      (g * α + d / α) +
      ((3 * d / α - a2 * α ^ 2) * X ^ 2 + (g * α - a2 * α ^ 2 / 2) * X) +
      ((5 * d / α) * Y ^ 2 + (a2 * α ^ 2 / 2) * Y) := by
    rw [hE1, hE2, hμ, hν]; ring
  have hX_min : -((g * α - a2 * α ^ 2 / 2) ^ 2 / (4 * (3 * d / α - a2 * α ^ 2))) ≤
      (3 * d / α - a2 * α ^ 2) * X ^ 2 + (g * α - a2 * α ^ 2 / 2) * X := by
    set A := 3 * d / α - a2 * α ^ 2
    set B := g * α - a2 * α ^ 2 / 2
    have hA : 0 < A := hcX2_pos
    have : 0 ≤ A * (X + B / (2 * A)) ^ 2 := mul_nonneg hA.le (sq_nonneg _)
    have hexp : A * (X + B / (2 * A)) ^ 2 = A * X ^ 2 + B * X + B ^ 2 / (4 * A) := by
      field_simp [hA.ne']; ring
    linarith
  have hY_min : -((a2 * α ^ 2 / 2) ^ 2 / (20 * d / α)) ≤
      (5 * d / α) * Y ^ 2 + (a2 * α ^ 2 / 2) * Y := by
    set A := 5 * d / α
    set B := a2 * α ^ 2 / 2
    have hA : 0 < A := by positivity
    have : 0 ≤ A * (Y + B / (2 * A)) ^ 2 := mul_nonneg hA.le (sq_nonneg _)
    have hexp : A * (Y + B / (2 * A)) ^ 2 = A * Y ^ 2 + B * Y + B ^ 2 / (4 * A) := by
      field_simp [hA.ne']; ring
    have h4A : 4 * A = 20 * d / α := by dsimp only [A]; ring
    rw [h4A] at hexp
    linarith
  unfold J_one
  dsimp only
  linarith

private lemma layer_cake_decomp {s : ℕ} (x : Fin s → ℝ) (hx : Antitone x)
    (hx_nn : ∀ k, 0 ≤ x k) :
    let lam (j : Fin s) : ℝ :=
      if h : (j : ℕ) + 1 < s then x j - x ⟨(j : ℕ) + 1, h⟩ else x j
    (∀ j : Fin s, 0 ≤ lam j) ∧
    (∀ k : Fin s, x k = ∑ j : Fin s, if (k : ℕ) ≤ (j : ℕ) then lam j else 0) ∧
    (∑ j : Fin s, lam j * ((j : ℝ) + 1) = ∑ k : Fin s, x k) ∧
    (∑ j : Fin s, lam j * ((j : ℝ) + 1) ^ 2 = ∑ k : Fin s, (2 * (k : ℝ) + 1) * x k) ∧
    (∑ j : Fin s, lam j * ((j : ℝ) + 1) ^ 3 =
      ∑ k : Fin s, (3 * (k : ℝ) ^ 2 + 3 * (k : ℝ) + 1) * x k) := by
  intro lam
  have hlam_nn : ∀ j : Fin s, 0 ≤ lam j := by
    intro j; dsimp only [lam]
    split_ifs with h
    · exact sub_nonneg.mpr (hx (show j ≤ ⟨(j : ℕ) + 1, h⟩ by exact Nat.le_succ _))
    · exact hx_nn j
  have htel : ∀ k : Fin s, x k = ∑ j : Fin s, if (k : ℕ) ≤ (j : ℕ) then lam j else 0 := by
    intro k
    have haux : ∀ d : ℕ, ∀ hk : s - 1 - d < s,
        x ⟨s - 1 - d, hk⟩ = ∑ j : Fin s, if s - 1 - d ≤ (j : ℕ) then lam j else 0 := by
      intro d
      induction d with
      | zero =>
        intro hk
        have hsingle : ∀ j : Fin s, (if s - 1 ≤ (j : ℕ) then lam j else 0) =
            if j = ⟨s - 1, hk⟩ then x ⟨s - 1, hk⟩ else 0 := by
          intro j
          by_cases hj : j = ⟨s - 1, hk⟩
          · subst hj
            have hnot : ¬ (s - 1 + 1 < s) := by omega
            simp [lam, hnot]
          · have hlt : (j : ℕ) < s - 1 := by
              have h1 := j.isLt
              have h2 : (j : ℕ) ≠ s - 1 := fun h => hj (Fin.ext h)
              omega
            simp [hj, not_le.mpr hlt]
        simp only [Nat.sub_zero]
        simp_rw [hsingle]
        simp
      | succ d ih =>
        intro hk
        by_cases hd : d + 1 ≤ s - 1
        · have hk' : s - 1 - d < s := by omega
          have hstep : s - 1 - (d + 1) + 1 = s - 1 - d := by omega
          have hih := ih hk'
          have hsplit : ∀ j : Fin s,
              (if s - 1 - (d + 1) ≤ (j : ℕ) then lam j else 0) =
              (if j = ⟨s - 1 - (d + 1), hk⟩ then lam ⟨s - 1 - (d + 1), hk⟩ else 0) +
              (if s - 1 - d ≤ (j : ℕ) then lam j else 0) := by
            intro j
            by_cases hj : j = ⟨s - 1 - (d + 1), hk⟩
            · subst hj; simp [show ¬ (s - 1 - d ≤ s - 1 - (d + 1)) by omega]
            · have hne : (j : ℕ) ≠ s - 1 - (d + 1) := fun h => hj (Fin.ext h)
              have hiff : s - 1 - (d + 1) ≤ (j : ℕ) ↔ s - 1 - d ≤ (j : ℕ) := by omega
              simp [hj, hiff]
          simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
          rw [← hih]
          have hlt : s - 1 - (d + 1) + 1 < s := by omega
          have hlam_eq : lam ⟨s - 1 - (d + 1), hk⟩ =
              x ⟨s - 1 - (d + 1), hk⟩ - x ⟨s - 1 - d, hk'⟩ := by
            simp only [lam, dif_pos hlt]
            congr 2; exact Fin.ext hstep
          rw [hlam_eq]; ring
        · have hsub : s - 1 - (d + 1) = s - 1 - d := by omega
          have hk' : s - 1 - d < s := by omega
          have hih := ih hk'
          simpa [hsub] using hih
    have hk_eq : (k : ℕ) = s - 1 - (s - 1 - (k : ℕ)) := by omega
    have hk_lt : s - 1 - (s - 1 - (k : ℕ)) < s := by omega
    have hres := haux (s - 1 - (k : ℕ)) hk_lt
    have hfin : (⟨s - 1 - (s - 1 - (k : ℕ)), hk_lt⟩ : Fin s) = k := Fin.ext hk_eq.symm
    rw [hfin] at hres
    simpa [hk_eq.symm] using hres
  -- Moment identities by swapping sums
  have hmom : ∀ f : ℕ → ℝ,
      ∑ k : Fin s, f k * x k =
        ∑ j : Fin s, lam j * (∑ k ∈ Finset.range ((j : ℕ) + 1), f k) := by
    intro f
    calc
      ∑ k : Fin s, f k * x k
        = ∑ k : Fin s, f k * (∑ j : Fin s, if (k : ℕ) ≤ (j : ℕ) then lam j else 0) :=
          Finset.sum_congr rfl fun k _ => by rw [htel k]
      _ = ∑ k : Fin s, ∑ j : Fin s, if (k : ℕ) ≤ (j : ℕ) then lam j * f k else 0 := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          split_ifs <;> ring
      _ = ∑ j : Fin s, ∑ k : Fin s, if (k : ℕ) ≤ (j : ℕ) then lam j * f k else 0 :=
          Finset.sum_comm
      _ = ∑ j : Fin s, lam j * (∑ k ∈ Finset.range ((j : ℕ) + 1), f k) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          have h1 : (∑ k : Fin s, if (k : ℕ) ≤ (j : ℕ) then lam j * f k else 0) =
              ∑ k ∈ Finset.range s, if k ≤ (j : ℕ) then lam j * f k else 0 :=
            Fin.sum_univ_eq_sum_range (fun k : ℕ => if k ≤ (j : ℕ) then lam j * f k else 0) s
          rw [h1, ← Finset.sum_filter]
          have hf : (Finset.range s).filter (· ≤ (j : ℕ)) = Finset.range ((j : ℕ) + 1) := by
            ext k; simp only [mem_filter, mem_range]; omega
          rw [hf]
  have hm1 : ∑ j : Fin s, lam j * ((j : ℝ) + 1) = ∑ k : Fin s, x k := by
    have := hmom (fun _ => 1)
    simpa [Finset.sum_const, Finset.card_range] using this.symm
  have hm2 : ∑ j : Fin s, lam j * ((j : ℝ) + 1) ^ 2 = ∑ k : Fin s, (2 * (k : ℝ) + 1) * x k := by
    have := hmom (fun k => 2 * (k : ℝ) + 1)
    rw [this]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [sum_odd_pow1 ((j : ℕ) + 1)]; push_cast; ring
  have hm3 : ∑ j : Fin s, lam j * ((j : ℝ) + 1) ^ 3 =
      ∑ k : Fin s, (3 * (k : ℝ) ^ 2 + 3 * (k : ℝ) + 1) * x k := by
    have hcube : ∀ m : ℕ, ∑ k ∈ Finset.range m, (3 * (k : ℝ) ^ 2 + 3 * (k : ℝ) + 1) = (m : ℝ) ^ 3 := by
      intro m; induction m with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
    have := hmom (fun k => 3 * (k : ℝ) ^ 2 + 3 * (k : ℝ) + 1)
    rw [this]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hcube ((j : ℕ) + 1)]; push_cast; ring
  exact ⟨hlam_nn, htel, hm1, hm2, hm3⟩

private lemma layer_cake_w_decomp {p : ℕ} [NeZero p] {s r : ℕ}
    (eS : Fin s → ZMod p) (heS : Function.Injective eS)
    (eT : Fin r → ZMod p) (heT : Function.Injective eT)
    (x lam : Fin s → ℝ) (hlam_tel : ∀ k : Fin s, x k = ∑ j : Fin s, if (k : ℕ) ≤ (j : ℕ) then lam j else 0)
    (y mu : Fin r → ℝ) (hmu_tel : ∀ k : Fin r, y k = ∑ l : Fin r, if (k : ℕ) ≤ (l : ℕ) then mu l else 0)
    (t : ZMod p) :
    (∑ k : Fin s, ∑ l : Fin r, if eS k + eT l = t then x k * y l else 0) =
    ∑ jl ∈ (Finset.univ : Finset (Fin s × Fin r)),
      lam jl.1 * mu jl.2 *
        (repr ((Finset.univ.filter fun k : Fin s => (k : ℕ) ≤ (jl.1 : ℕ)).image eS)
          ((Finset.univ.filter fun k : Fin r => (k : ℕ) ≤ (jl.2 : ℕ)).image eT) t : ℝ) := by
  let Sj (j : Fin s) : Finset (ZMod p) := (Finset.univ.filter fun k : Fin s => (k : ℕ) ≤ (j : ℕ)).image eS
  let Tl (l : Fin r) : Finset (ZMod p) := (Finset.univ.filter fun k : Fin r => (k : ℕ) ≤ (l : ℕ)).image eT
  have h1 : ∀ k : Fin s, ∀ l : Fin r,
      (if eS k + eT l = t then x k * y l else 0) =
      ∑ j : Fin s, ∑ m : Fin r,
        if (k : ℕ) ≤ (j : ℕ) ∧ (l : ℕ) ≤ (m : ℕ) ∧ eS k + eT l = t
        then lam j * mu m else 0 := by
    intro k l
    by_cases ht : eS k + eT l = t
    · rw [if_pos ht, hlam_tel k, hmu_tel l, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun m _ => ?_
      by_cases hkj : (k : ℕ) ≤ (j : ℕ) <;> by_cases hlm : (l : ℕ) ≤ (m : ℕ) <;>
        simp [hkj, hlm, ht]
    · rw [if_neg ht]
      symm
      refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun m _ => ?_
      simp [ht]
  have h2 : (∑ k : Fin s, ∑ l : Fin r, if eS k + eT l = t then x k * y l else 0) =
      ∑ kl : Fin s × Fin r, ∑ jm : Fin s × Fin r,
        if (kl.1 : ℕ) ≤ (jm.1 : ℕ) ∧ (kl.2 : ℕ) ≤ (jm.2 : ℕ) ∧ eS kl.1 + eT kl.2 = t
        then lam jm.1 * mu jm.2 else 0 := by
    simp_rw [h1]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [Fintype.sum_prod_type]
  rw [h2, Finset.sum_comm]
  refine Finset.sum_congr rfl fun jl _ => ?_
  rw [Fintype.sum_prod_type]
  have hinner : ∀ k : Fin s,
      (∑ l : Fin r, if (k : ℕ) ≤ (jl.1 : ℕ) ∧ (l : ℕ) ≤ (jl.2 : ℕ) ∧ eS k + eT l = t
        then lam jl.1 * mu jl.2 else 0) =
      if (k : ℕ) ≤ (jl.1 : ℕ) ∧ t - eS k ∈ Tl jl.2 then lam jl.1 * mu jl.2 else 0 := by
    intro k
    by_cases hkj : (k : ℕ) ≤ (jl.1 : ℕ)
    · by_cases hmem : t - eS k ∈ Tl jl.2
      · rw [if_pos ⟨hkj, hmem⟩]
        rcases Finset.mem_image.mp hmem with ⟨l₀, hl₀, hl₀eq⟩
        have hl₀le : (l₀ : ℕ) ≤ (jl.2 : ℕ) := (Finset.mem_filter.mp hl₀).2
        have hl₀sum : eS k + eT l₀ = t := by rw [hl₀eq]; abel
        rw [Finset.sum_eq_single l₀]
        · simp [hkj, hl₀le, hl₀sum]
        · intro l _ hlne
          have : eS k + eT l ≠ t := fun h =>
            hlne (heT (add_left_cancel (h.trans hl₀sum.symm)))
          simp [this]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · rw [if_neg (by simp [hmem])]
        refine Finset.sum_eq_zero fun l _ => ?_
        by_cases hlm : (l : ℕ) ≤ (jl.2 : ℕ)
        · have : eS k + eT l ≠ t := fun h => hmem (Finset.mem_image.mpr
            ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlm⟩, by rw [← h]; abel⟩)
          simp [this]
        · simp [hlm]
    · rw [if_neg (by simp [hkj])]
      exact Finset.sum_eq_zero fun l _ => by simp [hkj]
  simp_rw [hinner]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  congr 1
  dsimp only [repr, Sj, Tl]
  have hcard : (Finset.univ.filter fun k : Fin s => (k : ℕ) ≤ (jl.1 : ℕ) ∧ t - eS k ∈ Tl jl.2).card =
      (((Finset.univ.filter fun k : Fin s => (k : ℕ) ≤ (jl.1 : ℕ)).image eS).filter
        fun u => t - u ∈ Tl jl.2).card := by
    refine Finset.card_bij (fun k _ => eS k) ?_ ?_ ?_
    · intro k hk
      rcases Finset.mem_filter.mp hk with ⟨_, hkj, htm⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_image_of_mem eS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkj⟩), htm⟩
    · intro k₁ _ k₂ _ h; exact heS h
    · intro u hu
      rcases Finset.mem_filter.mp hu with ⟨huI, htm⟩
      rcases Finset.mem_image.mp huI with ⟨k, hk, rfl⟩
      exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2, htm⟩, rfl⟩
  rw [hcard]

private lemma layer_cake_lower {p : ℕ} [NeZero p] (hp : p.Prime)
    {s r : ℕ} (hs : 1 ≤ s) (hr : 1 ≤ r) (hsr : s + r ≤ p)
    (eS : Fin s → ZMod p) (heS : Function.Injective eS)
    (eT : Fin r → ZMod p) (heT : Function.Injective eT)
    (x : Fin s → ℝ) (hx_anti : Antitone x) (hx_nn : ∀ k, 0 ≤ x k) (hx_sum : ∑ k : Fin s, x k = 1)
    (y : Fin r → ℝ) (hy_anti : Antitone y) (hy_nn : ∀ l, 0 ≤ y l) (hy_sum : ∑ l : Fin r, y l = 1) :
    let w : ZMod p → ℝ := fun t => ∑ k : Fin s, ∑ l : Fin r, if eS k + eT l = t then x k * y l else 0
    let α : ℝ := (s : ℝ) / (p : ℝ)
    let β : ℝ := (r : ℝ) / (p : ℝ)
    let m : ℝ := max α β
    let E1A := (∑ k : Fin s, (2 * (k : ℝ) + 1) * x k) * (α / (s : ℝ))
    let E2A := (∑ k : Fin s, (3 * (k : ℝ) ^ 2 + 3 * (k : ℝ) + 1) * x k) * (α / (s : ℝ)) ^ 2
    let E1B := (∑ l : Fin r, (2 * (l : ℝ) + 1) * y l) * (β / (r : ℝ))
    let E2B := (∑ l : Fin r, (3 * (l : ℝ) ^ 2 + 3 * (l : ℝ) + 1) * y l) * (β / (r : ℝ)) ^ 2
    (8 / (9 * α * β)) * (E1A + E1B) +
      (1 / (9 * α * β * m)) * ((E2A - E1A ^ 2) + (E2B - E1B ^ 2)) - 2 / (α * β * (p : ℝ)) ≤
      (p : ℝ) * (Phi w / ((s : ℝ) * (r : ℝ))) := by
  intro w α β m E1A E2A E1B E2B
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hα_pos : 0 < α := div_pos hs_pos hp_pos
  have hβ_pos : 0 < β := div_pos hr_pos hp_pos
  have hm_pos : 0 < m := lt_of_lt_of_le hα_pos (le_max_left _ _)
  let lam (j : Fin s) : ℝ :=
    if h : (j : ℕ) + 1 < s then x j - x ⟨(j : ℕ) + 1, h⟩ else x j
  let mu (l : Fin r) : ℝ :=
    if h : (l : ℕ) + 1 < r then y l - y ⟨(l : ℕ) + 1, h⟩ else y l
  obtain ⟨hlam_nn, hlam_tel, hlam1, hlam2, hlam3⟩ := layer_cake_decomp x hx_anti hx_nn
  obtain ⟨hmu_nn, hmu_tel, hmu1, hmu2, hmu3⟩ := layer_cake_decomp y hy_anti hy_nn
  change ∀ j : Fin s, 0 ≤ lam j at hlam_nn
  change ∀ k : Fin s, x k = ∑ j : Fin s, if (k : ℕ) ≤ (j : ℕ) then lam j else 0 at hlam_tel
  change ∑ j : Fin s, lam j * ((j : ℝ) + 1) = ∑ k : Fin s, x k at hlam1
  change ∑ j : Fin s, lam j * ((j : ℝ) + 1) ^ 2 = ∑ k : Fin s, (2 * (k : ℝ) + 1) * x k at hlam2
  change ∑ j : Fin s, lam j * ((j : ℝ) + 1) ^ 3 =
    ∑ k : Fin s, (3 * (k : ℝ) ^ 2 + 3 * (k : ℝ) + 1) * x k at hlam3
  change ∀ l : Fin r, 0 ≤ mu l at hmu_nn
  change ∀ k : Fin r, y k = ∑ l : Fin r, if (k : ℕ) ≤ (l : ℕ) then mu l else 0 at hmu_tel
  change ∑ l : Fin r, mu l * ((l : ℝ) + 1) = ∑ k : Fin r, y k at hmu1
  change ∑ l : Fin r, mu l * ((l : ℝ) + 1) ^ 2 = ∑ k : Fin r, (2 * (k : ℝ) + 1) * y k at hmu2
  change ∑ l : Fin r, mu l * ((l : ℝ) + 1) ^ 3 =
    ∑ k : Fin r, (3 * (k : ℝ) ^ 2 + 3 * (k : ℝ) + 1) * y k at hmu3
  let Sj (j : Fin s) : Finset (ZMod p) := (Finset.univ.filter fun k : Fin s => (k : ℕ) ≤ (j : ℕ)).image eS
  let Tl (l : Fin r) : Finset (ZMod p) := (Finset.univ.filter fun k : Fin r => (k : ℕ) ≤ (l : ℕ)).image eT
  have hSj_card : ∀ j : Fin s, (Sj j).card = (j : ℕ) + 1 := by
    intro j
    have hjlt := j.isLt
    rw [Finset.card_image_of_injective _ heS]
    have hbij : (Finset.univ.filter fun k : Fin s => (k : ℕ) ≤ (j : ℕ)).card =
        (Finset.range ((j : ℕ) + 1)).card := by
      refine Finset.card_bij (fun k _ => (k : ℕ)) ?_ ?_ ?_
      · intro k hk; exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hk).2)
      · intro k₁ _ k₂ _ h; exact Fin.ext h
      · intro n hn
        have hn' := Finset.mem_range.mp hn
        exact ⟨⟨n, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, rfl⟩
    rw [hbij, Finset.card_range]
  have hTl_card : ∀ l : Fin r, (Tl l).card = (l : ℕ) + 1 := by
    intro l
    have hllt := l.isLt
    rw [Finset.card_image_of_injective _ heT]
    have hbij : (Finset.univ.filter fun k : Fin r => (k : ℕ) ≤ (l : ℕ)).card =
        (Finset.range ((l : ℕ) + 1)).card := by
      refine Finset.card_bij (fun k _ => (k : ℕ)) ?_ ?_ ?_
      · intro k hk; exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hk).2)
      · intro k₁ _ k₂ _ h; exact Fin.ext h
      · intro n hn
        have hn' := Finset.mem_range.mp hn
        exact ⟨⟨n, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, rfl⟩
    rw [hbij, Finset.card_range]
  have hw_decomp : ∀ t : ZMod p,
      w t = ∑ jl ∈ (Finset.univ : Finset (Fin s × Fin r)),
        lam jl.1 * mu jl.2 * (repr (Sj jl.1) (Tl jl.2) t : ℝ) :=
    layer_cake_w_decomp eS heS eT heT x lam hlam_tel y mu hmu_tel
  have hPhi_lb : ∑ j : Fin s, ∑ l : Fin r,
      (lam j * ((j : ℝ) + 1)) * (mu l * ((l : ℝ) + 1)) *
        ((8 / 9 : ℝ) * (((j : ℝ) + 1) + ((l : ℝ) + 1)) +
         (((j : ℝ) + 1) - ((l : ℝ) + 1)) ^ 2 / (9 * max (s : ℝ) (r : ℝ)) - 2) ≤
      Phi w := by
    have hps := Phi_sum (Finset.univ : Finset (Fin s × Fin r))
      (fun jl t => lam jl.1 * mu jl.2 * (repr (Sj jl.1) (Tl jl.2) t : ℝ))
      (fun jl _ t => mul_nonneg (mul_nonneg (hlam_nn jl.1) (hmu_nn jl.2)) (Nat.cast_nonneg _))
    have hweq : (fun t => ∑ jl ∈ (Finset.univ : Finset (Fin s × Fin r)),
        lam jl.1 * mu jl.2 * (repr (Sj jl.1) (Tl jl.2) t : ℝ)) = w :=
      funext fun t => (hw_decomp t).symm
    rw [hweq] at hps
    refine le_trans ?_ hps
    rw [Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun l _ => ?_
    rw [Phi_smul (mul_nonneg (hlam_nn j) (hmu_nn l))]
    have hSj_ge : 1 ≤ (Sj j).card := by rw [hSj_card j]; omega
    have hTl_ge : 1 ≤ (Tl l).card := by rw [hTl_card l]; omega
    have hST_le : (Sj j).card + (Tl l).card ≤ p := by
      rw [hSj_card j, hTl_card l]; have := j.isLt; have := l.isLt; omega
    have hpol := sum_sqrt_repr_ge hp hSj_ge hTl_ge hST_le
    dsimp only at hpol
    rw [hSj_card j, hTl_card l] at hpol
    set a : ℝ := (j : ℝ) + 1
    set b : ℝ := (l : ℝ) + 1
    have ha_pos : 0 < a := by positivity
    have hb_pos : 0 < b := by positivity
    have hmin_eq : min (((j : ℕ) + 1 : ℕ) : ℝ) (((l : ℕ) + 1 : ℕ) : ℝ) = min a b := by
      push_cast; rfl
    have hmax_eq : max (((j : ℕ) + 1 : ℕ) : ℝ) (((l : ℕ) + 1 : ℕ) : ℝ) = max a b := by
      push_cast; rfl
    rw [hmin_eq, hmax_eq] at hpol
    have hprod_eq : min a b * max a b = a * b := min_mul_max a b
    have hsum_eq : min a b + max a b = a + b := min_add_max a b
    have hdiff_sq : (min a b - max a b) ^ 2 = (a - b) ^ 2 := by
      rcases le_total a b with h | h
      · rw [min_eq_left h, max_eq_right h]
      · rw [min_eq_right h, max_eq_left h]; ring
    rw [hprod_eq, hsum_eq, hdiff_sq] at hpol
    have hmax_le : max a b ≤ max (s : ℝ) (r : ℝ) := by
      have ha_le : a ≤ (s : ℝ) := by dsimp only [a]; exact_mod_cast j.isLt
      have hb_le : b ≤ (r : ℝ) := by dsimp only [b]; exact_mod_cast l.isLt
      exact max_le_max ha_le hb_le
    have hdiv_le : (a - b) ^ 2 / (9 * max (s : ℝ) (r : ℝ)) ≤ (a - b) ^ 2 / (9 * max a b) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
    have hpol' : ((8 / 9 : ℝ) * (a + b) + (a - b) ^ 2 / (9 * max (s : ℝ) (r : ℝ)) - 2) * (a * b) ≤
        Phi (fun t => (repr (Sj j) (Tl l) t : ℝ)) := by
      have h1 : (8 / 9 : ℝ) * (a + b) + (a - b) ^ 2 / (9 * max (s : ℝ) (r : ℝ)) - 2 ≤
          Phi (fun t => (repr (Sj j) (Tl l) t : ℝ)) / (a * b) := by
        unfold Phi; linarith
      rwa [le_div_iff₀ (mul_pos ha_pos hb_pos)] at h1
    have hmul := mul_le_mul_of_nonneg_left hpol' (mul_nonneg (hlam_nn j) (hmu_nn l))
    linarith
  let P (j : Fin s) : ℝ := lam j * ((j : ℝ) + 1)
  let Q (l : Fin r) : ℝ := mu l * ((l : ℝ) + 1)
  let a (j : Fin s) : ℝ := ((j : ℝ) + 1) / (p : ℝ)
  let b (l : Fin r) : ℝ := ((l : ℝ) + 1) / (p : ℝ)
  have hP1 : ∑ j : Fin s, P j = 1 := hlam1.trans hx_sum
  have hQ1 : ∑ l : Fin r, Q l = 1 := hmu1.trans hy_sum
  have hPa : ∑ j : Fin s, P j * a j = E1A := by
    have : ∑ j : Fin s, P j * a j = (∑ j : Fin s, lam j * ((j : ℝ) + 1) ^ 2) / (p : ℝ) := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ => by dsimp only [P, a]; ring
    rw [this, hlam2]; dsimp only [E1A, α]; field_simp [hs_pos.ne', hp_pos.ne']
  have hQb : ∑ l : Fin r, Q l * b l = E1B := by
    have : ∑ l : Fin r, Q l * b l = (∑ l : Fin r, mu l * ((l : ℝ) + 1) ^ 2) / (p : ℝ) := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun l _ => by dsimp only [Q, b]; ring
    rw [this, hmu2]; dsimp only [E1B, β]; field_simp [hr_pos.ne', hp_pos.ne']
  have hPa2 : ∑ j : Fin s, P j * a j ^ 2 = E2A := by
    have : ∑ j : Fin s, P j * a j ^ 2 = (∑ j : Fin s, lam j * ((j : ℝ) + 1) ^ 3) / (p : ℝ) ^ 2 := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ => by dsimp only [P, a]; ring
    rw [this, hlam3]; dsimp only [E2A, α]; field_simp [hs_pos.ne', hp_pos.ne']
  have hQb2 : ∑ l : Fin r, Q l * b l ^ 2 = E2B := by
    have : ∑ l : Fin r, Q l * b l ^ 2 = (∑ l : Fin r, mu l * ((l : ℝ) + 1) ^ 3) / (p : ℝ) ^ 2 := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun l _ => by dsimp only [Q, b]; ring
    rw [this, hmu3]; dsimp only [E2B, β]; field_simp [hr_pos.ne', hp_pos.ne']
  have hmax_scale : max (s : ℝ) (r : ℝ) = (p : ℝ) * m := by
    dsimp only [m, α, β]
    rw [mul_max_of_nonneg _ _ hp_pos.le, mul_div_cancel₀ _ hp_pos.ne', mul_div_cancel₀ _ hp_pos.ne']
  have hS1 : ∑ j : Fin s, ∑ l : Fin r, P j * Q l * (a j + b l) = E1A + E1B := by
    have hterm : ∀ j l, P j * Q l * (a j + b l) = (P j * a j) * Q l + P j * (Q l * b l) :=
      fun j l => by ring
    simp only [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
      hP1, hQ1, hPa, hQb]
    ring
  have hS2 : ∑ j : Fin s, ∑ l : Fin r, P j * Q l * (a j - b l) ^ 2 = E2A + E2B - 2 * E1A * E1B := by
    have hterm : ∀ j l, P j * Q l * (a j - b l) ^ 2 =
        (P j * a j ^ 2) * Q l + P j * (Q l * b l ^ 2) - 2 * ((P j * a j) * (Q l * b l)) :=
      fun j l => by ring
    simp only [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, hP1, hQ1, hPa, hQb, hPa2, hQb2]
    ring
  have hS0 : ∑ j : Fin s, ∑ l : Fin r, P j * Q l = 1 := by
    rw [← Finset.sum_mul_sum, hP1, hQ1, mul_one]
  have hexp : ∑ j : Fin s, ∑ l : Fin r,
      (lam j * ((j : ℝ) + 1)) * (mu l * ((l : ℝ) + 1)) *
        ((8 / 9 : ℝ) * (((j : ℝ) + 1) + ((l : ℝ) + 1)) +
         (((j : ℝ) + 1) - ((l : ℝ) + 1)) ^ 2 / (9 * max (s : ℝ) (r : ℝ)) - 2) =
      ((8 / 9 : ℝ) * (E1A + E1B) +
       (1 / (9 * m)) * (E2A + E2B - 2 * E1A * E1B)) * (p : ℝ) - 2 := by
    rw [hmax_scale]
    have hterm : ∀ j l,
        (lam j * ((j : ℝ) + 1)) * (mu l * ((l : ℝ) + 1)) *
          ((8 / 9 : ℝ) * (((j : ℝ) + 1) + ((l : ℝ) + 1)) +
           (((j : ℝ) + 1) - ((l : ℝ) + 1)) ^ 2 / (9 * ((p : ℝ) * m)) - 2) =
        ((8 / 9 : ℝ) * (p : ℝ)) * (P j * Q l * (a j + b l)) +
        ((1 / (9 * m)) * (p : ℝ)) * (P j * Q l * (a j - b l) ^ 2) -
        2 * (P j * Q l) := fun j l => by
      dsimp only [P, Q, a, b]; field_simp [hp_pos.ne', hm_pos.ne']
    simp only [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      hS1, hS2, hQ1, mul_one, hP1]
    ring
  have hdiv_eq : (p : ℝ) * (Phi w / ((s : ℝ) * (r : ℝ))) = Phi w / (α * β * (p : ℝ)) := by
    dsimp only [α, β]; field_simp [hs_pos.ne', hr_pos.ne', hp_pos.ne']
  rw [hdiv_eq, le_div_iff₀ (mul_pos (mul_pos hα_pos hβ_pos) hp_pos)]
  refine le_trans ?_ hPhi_lb
  rw [hexp]
  have hvar : (E2A - E1A ^ 2) + (E2B - E1B ^ 2) ≤ E2A + E2B - 2 * E1A * E1B := by
    have hsq : 0 ≤ (E1A - E1B) ^ 2 := sq_nonneg _
    have hid : E2A + E2B - 2 * E1A * E1B - ((E2A - E1A ^ 2) + (E2B - E1B ^ 2)) = (E1A - E1B) ^ 2 := by ring
    linarith only [hsq, hid]
  have h1 : ((8 / 9 : ℝ) * (E1A + E1B) +
      (1 / (9 * m)) * ((E2A - E1A ^ 2) + (E2B - E1B ^ 2))) * (p : ℝ) - 2 ≤
      ((8 / 9 : ℝ) * (E1A + E1B) + (1 / (9 * m)) * (E2A + E2B - 2 * E1A * E1B)) * (p : ℝ) - 2 :=
    sub_le_sub_right (mul_le_mul_of_nonneg_right
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hvar
        (div_nonneg (by norm_num : (0 : ℝ) ≤ 1) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 9) hm_pos.le)))) hp_pos.le) 2
  refine le_trans ?_ h1
  have : ((8 / (9 * α * β)) * (E1A + E1B) +
      (1 / (9 * α * β * m)) * ((E2A - E1A ^ 2) + (E2B - E1B ^ 2)) - 2 / (α * β * (p : ℝ))) *
      (α * β * (p : ℝ)) =
      ((8 / 9 : ℝ) * (E1A + E1B) +
      (1 / (9 * m)) * ((E2A - E1A ^ 2) + (E2B - E1B ^ 2))) * (p : ℝ) - 2 := by
    field_simp [hα_pos.ne', hβ_pos.ne', hm_pos.ne', hp_pos.ne']
  rw [this]

private lemma sort_finset_weights {p : ℕ} (S : Finset (ZMod p)) (α_w : ZMod p → ℝ) :
    ∃ eS : Fin S.card → ZMod p, Function.Injective eS ∧ Finset.univ.image eS = S ∧
      Antitone (fun k => α_w (eS k)) := by
  let lS : List (ZMod p) := S.toList.mergeSort (fun x y => decide (α_w y ≤ α_w x))
  have hlS_perm : lS.Perm S.toList := List.mergeSort_perm _ _
  have hlS_len : lS.length = S.card := hlS_perm.length_eq.trans (Finset.length_toList S)
  have hlS_nd : lS.Nodup := hlS_perm.nodup_iff.mpr (Finset.nodup_toList S)
  have hlS_mem : ∀ z, z ∈ lS ↔ z ∈ S := fun z => hlS_perm.mem_iff.trans (Finset.mem_toList)
  let eS : Fin S.card → ZMod p := fun k => lS.get (k.cast hlS_len.symm)
  have heS_inj : Function.Injective eS := by
    intro i j h
    have := (List.Nodup.get_inj_iff hlS_nd).mp h
    exact Fin.ext (by simpa using congrArg Fin.val this)
  have heS_img : Finset.univ.image eS = S := by
    apply Finset.eq_of_subset_of_card_le
    · intro z hz; rcases Finset.mem_image.mp hz with ⟨k, _, rfl⟩
      exact (hlS_mem _).mp (List.get_mem _ _)
    · rw [Finset.card_image_of_injective _ heS_inj, Finset.card_univ, Fintype.card_fin]
  have hx_anti : Antitone (fun k => α_w (eS k)) := by
    intro i j hij
    have hpw := List.pairwise_mergeSort (le := fun a b : ZMod p => decide (α_w b ≤ α_w a))
      (fun a b c h1 h2 => decide_eq_true ((of_decide_eq_true h2).trans (of_decide_eq_true h1)))
      (fun a b => by rcases le_total (α_w b) (α_w a) with h | h <;> simp [h])
      S.toList
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact of_decide_eq_true
        (List.pairwise_iff_get.mp hpw (i.cast hlS_len.symm) (j.cast hlS_len.symm) hlt)
  exact ⟨eS, heS_inj, heS_img, hx_anti⟩

private lemma R1_cauchy_schwarz {p : ℕ} [NeZero p]
    (S T : Finset (ZMod p)) (hs_pos : (0 : ℝ) < (S.card : ℝ)) (hr_pos : (0 : ℝ) < (T.card : ℝ))
    (α_w β_w : ZMod p → ℝ) (hα_nn : ∀ i, 0 ≤ α_w i) (hβ_nn : ∀ j, 0 ≤ β_w j) :
    let w : ZMod p → ℝ := fun t => ∑ i ∈ S, ∑ j ∈ T, if i + j = t then α_w i * β_w j else 0
    Phi w / ((S.card : ℝ) * (T.card : ℝ)) ≤
      ∑ t : ZMod p, w t / (repr S T t : ℝ) := by
  intro w
  have hw_nn : ∀ t, 0 ≤ w t := fun t =>
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by
      split_ifs
      · exact mul_nonneg (hα_nn i) (hβ_nn j)
      · exact le_rfl
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ZMod p))
    (fun t => Real.sqrt (w t / (repr S T t : ℝ)))
    (fun t => Real.sqrt (repr S T t : ℝ))
  have hL : ∑ t : ZMod p, Real.sqrt (w t / (repr S T t : ℝ)) * Real.sqrt (repr S T t : ℝ) =
      ∑ t : ZMod p, Real.sqrt (w t) := by
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases hr0 : repr S T t = 0
    · have hwt0 : w t = 0 := by
        dsimp only [w]
        refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => ?_
        split_ifs with h
        · exfalso
          have hpos : 0 < repr S T t :=
            Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, by rw [← h]; simpa using hj⟩⟩
          omega
        · rfl
      simp [hr0, hwt0]
    · have hpos : (0 : ℝ) < (repr S T t : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hr0
      rw [← Real.sqrt_mul (div_nonneg (hw_nn t) hpos.le), div_mul_cancel₀ _ hpos.ne']
  have hR1 : ∑ t : ZMod p, Real.sqrt (w t / (repr S T t : ℝ)) ^ 2 =
      ∑ t : ZMod p, w t / (repr S T t : ℝ) :=
    Finset.sum_congr rfl fun t _ => Real.sq_sqrt (div_nonneg (hw_nn t) (Nat.cast_nonneg _))
  have hR2 : ∑ t : ZMod p, Real.sqrt (repr S T t : ℝ) ^ 2 = (S.card : ℝ) * (T.card : ℝ) := by
    have : ∑ t : ZMod p, Real.sqrt (repr S T t : ℝ) ^ 2 =
        ((∑ t : ZMod p, repr S T t : ℕ) : ℝ) := by
      rw [Nat.cast_sum]
      exact Finset.sum_congr rfl fun t _ => Real.sq_sqrt (Nat.cast_nonneg _)
    rw [this, sum_repr, Nat.cast_mul]
  rw [hL, hR1, hR2] at hcs
  rw [div_le_iff₀ (mul_pos hs_pos hr_pos)]
  exact hcs

end OMA.P_Green58_green_58_R2_H1

theorem OMA.solution : OMA.R_Green58_green_58_R2.H1 := by
  classical
  refine ⟨1000000, fun p hp_gt hp A B f g hAB hne => ?_⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp_big : (1000000 : ℝ) < (p : ℝ) := by exact_mod_cast hp_gt
  intro n c
  by_cases hA0 : A.card = 0
  · have hA_emp : A = ∅ := Finset.card_eq_zero.mp hA0
    have hB_emp : B = ∅ := Finset.card_eq_zero.mp (hAB.symm.trans hA0)
    simp [hA_emp, hB_emp, c]
  have hM_pos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hA0
  let M : ℝ := (A.card : ℝ)
  let S : Finset (ZMod p) := A.image f
  let T : Finset (ZMod p) := B.image g
  let s : ℕ := S.card
  let r : ℕ := T.card
  have hS_pos : 0 < s := Finset.card_pos.mpr ((Finset.card_pos.mp (Nat.pos_of_ne_zero hA0)).image f)
  have hT_pos : 0 < r := Finset.card_pos.mpr ((Finset.card_pos.mp (by omega : 0 < B.card)).image g)
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hS_pos
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hT_pos
  -- Show s + r <= p since S and -T are disjoint
  have hsr_le : s + r ≤ p := by
    have hdisj : Disjoint S (T.image (fun y => -y)) := by
      rw [Finset.disjoint_left]
      intro z hzS hzT
      rcases Finset.mem_image.mp hzS with ⟨a, ha, rfl⟩
      rcases Finset.mem_image.mp hzT with ⟨y, hy, hyz⟩
      rcases Finset.mem_image.mp hy with ⟨b, hb, rfl⟩
      exact hne a ha b hb (by rw [← hyz, neg_add_cancel])
    have hc := Finset.card_le_univ (S ∪ T.image (fun y => -y))
    rw [ZMod.card, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ neg_injective] at hc
    exact hc
  -- Define normalized weights α on S and β on T
  let α_w (i : ZMod p) : ℝ := ((A.filter fun a => f a = i).card : ℝ) / M
  let β_w (j : ZMod p) : ℝ := ((B.filter fun b => g b = j).card : ℝ) / M
  have hα_nn : ∀ i, 0 ≤ α_w i := fun _ => by positivity
  have hβ_nn : ∀ j, 0 ≤ β_w j := fun _ => by positivity
  have hα_sum : ∑ i ∈ S, α_w i = 1 := by
    simp only [α_w, ← Finset.sum_div, ← Nat.cast_sum]
    have hcard : ∑ i ∈ S, (A.filter fun a => f a = i).card = A.card := by
      rw [← Finset.card_eq_sum_card_image f A]
    rw [hcard, div_self hM_pos.ne']
  have hβ_sum : ∑ j ∈ T, β_w j = 1 := by
    simp only [β_w, ← Finset.sum_div, ← Nat.cast_sum]
    have hcard : ∑ j ∈ T, (B.filter fun b => g b = j).card = B.card := by
      rw [← Finset.card_eq_sum_card_image g B]
    rw [hcard, ← hAB, div_self hM_pos.ne']
  have hcA : c A f = M ^ 2 * ∑ i ∈ S, α_w i ^ 2 := by
    dsimp only [c, α_w]
    have h1 : ∑ x ∈ A, ((A.filter fun y => f y = f x).card : ℝ) =
        ∑ i ∈ S, ((A.filter fun a => f a = i).card : ℝ) ^ 2 := by
      have hfib := Finset.sum_fiberwise_of_maps_to (s := A) (t := S) (g := f)
        (fun a ha => Finset.mem_image_of_mem f ha)
        (fun x => ((A.filter fun y => f y = f x).card : ℝ))
      rw [← hfib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hcon : ∑ x ∈ A.filter (fun a => f a = i), ((A.filter fun y => f y = f x).card : ℝ) =
          ∑ _x ∈ A.filter (fun a => f a = i), ((A.filter fun y => f y = i).card : ℝ) :=
        Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2]
      rw [hcon, Finset.sum_const, nsmul_eq_mul, sq]
    rw [h1]
    simp_rw [div_pow, ← Finset.sum_div]
    rw [mul_div_cancel₀ _ (pow_ne_zero 2 hM_pos.ne')]
  have hcB : c B g = M ^ 2 * ∑ j ∈ T, β_w j ^ 2 := by
    dsimp only [c, β_w]
    have h1 : ∑ x ∈ B, ((B.filter fun y => g y = g x).card : ℝ) =
        ∑ j ∈ T, ((B.filter fun b => g b = j).card : ℝ) ^ 2 := by
      have hfib := Finset.sum_fiberwise_of_maps_to (s := B) (t := T) (g := g)
        (fun b hb => Finset.mem_image_of_mem g hb)
        (fun x => ((B.filter fun y => g y = g x).card : ℝ))
      rw [← hfib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hcon : ∑ x ∈ B.filter (fun b => g b = j), ((B.filter fun y => g y = g x).card : ℝ) =
          ∑ _x ∈ B.filter (fun b => g b = j), ((B.filter fun y => g y = j).card : ℝ) :=
        Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2]
      rw [hcon, Finset.sum_const, nsmul_eq_mul, sq]
    rw [h1]
    simp_rw [div_pow, ← Finset.sum_div]
    rw [mul_div_cancel₀ _ (pow_ne_zero 2 hM_pos.ne')]
  -- Fast exit when 1410 * (p/s + p/r) >= 9020
  let α : ℝ := (s : ℝ) / (p : ℝ)
  let β : ℝ := (r : ℝ) / (p : ℝ)
  have hα_pos : 0 < α := div_pos hs_pos hp_pos
  have hβ_pos : 0 < β := div_pos hr_pos hp_pos
  have hαβ_sum : α + β ≤ 1 := by
    dsimp only [α, β]; rw [← add_div, div_le_one hp_pos]; exact_mod_cast hsr_le
  by_cases hbig : (902 / 100 : ℝ) ≤ (141 / 100 : ℝ) * (1 / α + 1 / β)
  · have hcsA : 1 / (s : ℝ) ≤ ∑ i ∈ S, α_w i ^ 2 := by
      have h1 := sq_sum_le_card_mul_sum_sq (s := S) (f := α_w)
      rw [hα_sum, one_pow] at h1
      rw [div_le_iff₀ hs_pos]; linarith
    have hcsB : 1 / (r : ℝ) ≤ ∑ j ∈ T, β_w j ^ 2 := by
      have h1 := sq_sum_le_card_mul_sum_sq (s := T) (f := β_w)
      rw [hβ_sum, one_pow] at h1
      rw [div_le_iff₀ hr_pos]; linarith
    have hR1_nn : 0 ≤ ∑ a ∈ A, ∑ b ∈ B, (1 : ℝ) / (n (f a + g b) : ℝ) :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
    have h2 : (9017 : ℝ) * (M ^ 2 / (p : ℝ)) ≤ 1410 * (c A f + c B g) := by
      rw [hcA, hcB]
      have hinv : 1 / α + 1 / β = (p : ℝ) * (1 / (s : ℝ) + 1 / (r : ℝ)) := by
        dsimp only [α, β]; field_simp [hs_pos.ne', hr_pos.ne', hp_pos.ne']
      rw [hinv] at hbig
      have h3 : (9020 : ℝ) / (p : ℝ) ≤ 1410 * (1 / (s : ℝ) + 1 / (r : ℝ)) := by
        rw [div_le_iff₀ hp_pos]; linarith
      have h4 := mul_le_mul_of_nonneg_left (add_le_add hcsA hcsB) (by norm_num : (0 : ℝ) ≤ 1410)
      have h5 : (9017 : ℝ) / (p : ℝ) ≤ 1410 * (∑ i ∈ S, α_w i ^ 2 + ∑ j ∈ T, β_w j ^ 2) := by
        have : (9017 : ℝ) / (p : ℝ) ≤ (9020 : ℝ) / (p : ℝ) :=
          div_le_div_of_nonneg_right (by norm_num) hp_pos.le
        linarith
      have h6 := mul_le_mul_of_nonneg_left h5 (sq_nonneg M)
      have hL : M ^ 2 * ((9017 : ℝ) / (p : ℝ)) = 9017 * (M ^ 2 / (p : ℝ)) := by ring
      have hR : M ^ 2 * (1410 * (∑ i ∈ S, α_w i ^ 2 + ∑ j ∈ T, β_w j ^ 2)) =
          1410 * (M ^ 2 * ∑ i ∈ S, α_w i ^ 2 + M ^ 2 * ∑ j ∈ T, β_w j ^ 2) := by ring
      linarith
    linarith
  push Not at hbig
  -- In the remaining regime, α >= 141/902 > 0.15 and β > 0.15, so s >= 3 and r >= 3
  have hα_ge : (15 / 100 : ℝ) ≤ α := by
    by_contra! hlt
    have h1 : (141 / 100 : ℝ) * (1 / (15 / 100 : ℝ)) ≤ (141 / 100 : ℝ) * (1 / α + 1 / β) := by
      have : 1 / (15 / 100 : ℝ) ≤ 1 / α :=
        div_le_div_of_nonneg_left (by norm_num) hα_pos hlt.le
      have hβ0 : 0 ≤ 1 / β := by positivity
      nlinarith
    linarith [show (902 / 100 : ℝ) < (141 / 100 : ℝ) * (1 / (15 / 100 : ℝ)) by norm_num]
  have hβ_ge : (15 / 100 : ℝ) ≤ β := by
    by_contra! hlt
    have h1 : (141 / 100 : ℝ) * (1 / (15 / 100 : ℝ)) ≤ (141 / 100 : ℝ) * (1 / α + 1 / β) := by
      have : 1 / (15 / 100 : ℝ) ≤ 1 / β :=
        div_le_div_of_nonneg_left (by norm_num) hβ_pos hlt.le
      have hα0 : 0 ≤ 1 / α := by positivity
      nlinarith
    linarith [show (902 / 100 : ℝ) < (141 / 100 : ℝ) * (1 / (15 / 100 : ℝ)) by norm_num]
  have hs3 : 3 ≤ s := by
    have : (150000 : ℝ) < (s : ℝ) := by
      have : (15 / 100 : ℝ) * (p : ℝ) ≤ (s : ℝ) := by
        dsimp only [α] at hα_ge; rwa [le_div_iff₀ hp_pos] at hα_ge
      linarith
    exact_mod_cast (show (3 : ℝ) ≤ (s : ℝ) by linarith)
  have hr3 : 3 ≤ r := by
    have : (150000 : ℝ) < (r : ℝ) := by
      have : (15 / 100 : ℝ) * (p : ℝ) ≤ (r : ℝ) := by
        dsimp only [β] at hβ_ge; rwa [le_div_iff₀ hp_pos] at hβ_ge
      linarith
    exact_mod_cast (show (3 : ℝ) ≤ (r : ℝ) by linarith)
  -- Identify n t = repr S T t
  have hn_eq : ∀ t : ZMod p, n t = OMA.P_Green58_green_58_R2_H1.repr S T t := by
    intro t; dsimp only [n, OMA.P_Green58_green_58_R2_H1.repr, S, T]
    congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨hi, b, hb, h⟩; exact ⟨hi, b, hb, by rw [← h]; abel⟩
    · rintro ⟨hi, b, hb, h⟩; exact ⟨hi, b, hb, by rw [h]; abel⟩
  -- Rewrite R₁ in terms of w(t) = ∑_{i ∈ S, j ∈ T, i+j=t} α_w i * β_w j
  let w (t : ZMod p) : ℝ := ∑ i ∈ S, ∑ j ∈ T, if i + j = t then α_w i * β_w j else 0
  have hw_nn : ∀ t, 0 ≤ w t := fun t =>
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by split_ifs <;> positivity
  have hR1_eq : ∑ a ∈ A, ∑ b ∈ B, (1 : ℝ) / (n (f a + g b) : ℝ) =
      M ^ 2 * ∑ t : ZMod p, w t / (OMA.P_Green58_green_58_R2_H1.repr S T t : ℝ) := by
    have h1 : ∑ a ∈ A, ∑ b ∈ B, (1 : ℝ) / (n (f a + g b) : ℝ) =
        M ^ 2 * ∑ i ∈ S, ∑ j ∈ T, α_w i * β_w j / (n (i + j) : ℝ) := by
      have hA_fib := Finset.sum_fiberwise_of_maps_to (s := A) (t := S) (g := f)
        (fun a ha => Finset.mem_image_of_mem f ha)
        (fun a => ∑ b ∈ B, (1 : ℝ) / (n (f a + g b) : ℝ))
      rw [← hA_fib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hconA : ∑ a ∈ A.filter (fun a => f a = i), ∑ b ∈ B, (1 : ℝ) / (n (f a + g b) : ℝ) =
          ((A.filter fun a => f a = i).card : ℝ) * ∑ b ∈ B, (1 : ℝ) / (n (i + g b) : ℝ) := by
        have hstep : ∑ a ∈ A.filter (fun a => f a = i), ∑ b ∈ B, (1 : ℝ) / (n (f a + g b) : ℝ) =
            ∑ _a ∈ A.filter (fun a => f a = i), ∑ b ∈ B, (1 : ℝ) / (n (i + g b) : ℝ) :=
          Finset.sum_congr rfl fun a ha =>
            Finset.sum_congr rfl fun b _ => by rw [(Finset.mem_filter.mp ha).2]
        rw [hstep, Finset.sum_const, nsmul_eq_mul]
      rw [hconA]
      have hB_fib := Finset.sum_fiberwise_of_maps_to (s := B) (t := T) (g := g)
        (fun b hb => Finset.mem_image_of_mem g hb)
        (fun b => (1 : ℝ) / (n (i + g b) : ℝ))
      rw [← hB_fib, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hconB : ∑ b ∈ B.filter (fun b => g b = j), (1 : ℝ) / (n (i + g b) : ℝ) =
          ((B.filter fun b => g b = j).card : ℝ) * ((1 : ℝ) / (n (i + j) : ℝ)) := by
        have hstep : ∑ b ∈ B.filter (fun b => g b = j), (1 : ℝ) / (n (i + g b) : ℝ) =
            ∑ _b ∈ B.filter (fun b => g b = j), (1 : ℝ) / (n (i + j) : ℝ) :=
          Finset.sum_congr rfl fun b hb => by rw [(Finset.mem_filter.mp hb).2]
        rw [hstep, Finset.sum_const, nsmul_eq_mul]
      rw [hconB]
      dsimp only [α_w, β_w]
      have hM2 : M ^ 2 * ((↑((A.filter fun a => f a = i).card) / M) *
          (↑((B.filter fun b => g b = j).card) / M) / (n (i + j) : ℝ)) =
          ↑((A.filter fun a => f a = i).card) * (↑((B.filter fun b => g b = j).card) *
            ((1 : ℝ) / (n (i + j) : ℝ))) := by
        have hMne : M ≠ 0 := hM_pos.ne'
        field_simp [hMne]
      exact hM2.symm
    rw [h1]
    congr 1
    simp_rw [← hn_eq]
    have h2 : ∑ t : ZMod p, w t / (n t : ℝ) =
        ∑ i ∈ S, ∑ j ∈ T, ∑ t : ZMod p,
          if i + j = t then α_w i * β_w j / (n t : ℝ) else 0 := by
      simp_rw [w, Finset.sum_div]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      refine Finset.sum_congr rfl fun t _ => ?_
      split_ifs <;> simp
    rw [h2]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp
  -- Step 1: Cauchy-Schwarz on t ∈ ZMod p via helper
  have hCS : OMA.P_Green58_green_58_R2_H1.Phi w / ((s : ℝ) * (r : ℝ)) ≤
      ∑ t : ZMod p, w t / (OMA.P_Green58_green_58_R2_H1.repr S T t : ℝ) :=
    OMA.P_Green58_green_58_R2_H1.R1_cauchy_schwarz S T hs_pos hr_pos α_w β_w hα_nn hβ_nn
  -- Sort S by decreasing α_w and T by decreasing β_w via helper
  obtain ⟨eS, heS_inj, heS_img, hx_anti⟩ := OMA.P_Green58_green_58_R2_H1.sort_finset_weights S α_w
  obtain ⟨eT, heT_inj, heT_img, hy_anti⟩ := OMA.P_Green58_green_58_R2_H1.sort_finset_weights T β_w
  let x : Fin s → ℝ := fun k => α_w (eS k)
  let y : Fin r → ℝ := fun l => β_w (eT l)
  have hx_sum : ∑ k : Fin s, x k = 1 := by
    rw [← hα_sum, ← heS_img, Finset.sum_image (fun _ _ _ _ h => heS_inj h)]
  have hy_sum : ∑ l : Fin r, y l = 1 := by
    rw [← hβ_sum, ← heT_img, Finset.sum_image (fun _ _ _ _ h => heT_inj h)]
  have hx_sq : ∑ k : Fin s, x k ^ 2 = ∑ i ∈ S, α_w i ^ 2 := by
    rw [← heS_img, Finset.sum_image (fun _ _ _ _ h => heS_inj h)]
  have hy_sq : ∑ l : Fin r, y l ^ 2 = ∑ j ∈ T, β_w j ^ 2 := by
    rw [← heT_img, Finset.sum_image (fun _ _ _ _ h => heT_inj h)]
  -- Layer-cake + Pollard lower bound via helper lemma
  have hw_fin : w = fun t => ∑ k : Fin s, ∑ l : Fin r, if eS k + eT l = t then x k * y l else 0 := by
    funext t; dsimp only [w, x, y]
    rw [← heS_img, Finset.sum_image (fun _ _ _ _ h => heS_inj h)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← heT_img, Finset.sum_image (fun _ _ _ _ h => heT_inj h)]
  let E1A := (∑ k : Fin s, (2 * (k : ℝ) + 1) * x k) * (α / (s : ℝ))
  let E2A := (∑ k : Fin s, (3 * (k : ℝ) ^ 2 + 3 * (k : ℝ) + 1) * x k) * (α / (s : ℝ)) ^ 2
  let E1B := (∑ l : Fin r, (2 * (l : ℝ) + 1) * y l) * (β / (r : ℝ))
  let E2B := (∑ l : Fin r, (3 * (l : ℝ) ^ 2 + 3 * (l : ℝ) + 1) * y l) * (β / (r : ℝ)) ^ 2
  set m := max α β
  have hm_pos : 0 < m := lt_of_lt_of_le hα_pos (le_max_left _ _)
  have hR1_scaled : (8 / (9 * α * β)) * (E1A + E1B) +
      (1 / (9 * α * β * m)) * ((E2A - E1A ^ 2) + (E2B - E1B ^ 2)) - 2 / (α * β * (p : ℝ)) ≤
      (p : ℝ) * (∑ t : ZMod p, w t / (OMA.P_Green58_green_58_R2_H1.repr S T t : ℝ)) := by
    have hlc := OMA.P_Green58_green_58_R2_H1.layer_cake_lower hp (by omega : 1 ≤ s) (by omega : 1 ≤ r)
      hsr_le eS heS_inj eT heT_inj x hx_anti (fun k => hα_nn _) hx_sum y hy_anti (fun l => hβ_nn _) hy_sum
    dsimp only at hlc
    rw [← hw_fin] at hlc
    have hstep1 : (p : ℝ) * (OMA.P_Green58_green_58_R2_H1.Phi w / ((s : ℝ) * (r : ℝ))) ≤
        (p : ℝ) * (∑ t : ZMod p, w t / (OMA.P_Green58_green_58_R2_H1.repr S T t : ℝ)) :=
      mul_le_mul_of_nonneg_left hCS hp_pos.le
    exact hlc.trans hstep1
  -- Apply one_side_bessel_lower on both sides
  have hcX2_A : 0 < 3 * (141 / 100 : ℝ) / α - (1 / (9 * α * β * m)) * α ^ 2 := by
    have h1 : (1 / (9 * α * β * m)) * α ^ 2 ≤ 1 / (9 * β) := by
      have hαm : α ≤ m := le_max_left α β
      have hsq : α ^ 2 ≤ α * m := by rw [sq]; exact mul_le_mul_of_nonneg_left hαm hα_pos.le
      have hden1 : 0 < 9 * α * β * m := mul_pos (mul_pos (mul_pos (by norm_num) hα_pos) hβ_pos) hm_pos
      have hden2 : 0 < 9 * β := mul_pos (by norm_num) hβ_pos
      rw [show (1 / (9 * α * β * m)) * α ^ 2 = α ^ 2 / (9 * α * β * m) by ring,
        div_le_div_iff₀ hden1 hden2]
      have hmul := mul_le_mul_of_nonneg_right hsq hden2.le
      linarith only [hmul, show (α * m) * (9 * β) = 1 * (9 * α * β * m) by ring]
    have h2 : 1 / (9 * β) ≤ 1 := by
      rw [div_le_iff₀ (mul_pos (by norm_num) hβ_pos)]; linarith only [hβ_ge]
    have h3 : 3 * (141 / 100 : ℝ) / α ≥ 3 := by
      rw [ge_iff_le, le_div_iff₀ hα_pos]; linarith only [hαβ_sum, hβ_pos]
    linarith only [h1, h2, h3]
  have hcX2_B : 0 < 3 * (141 / 100 : ℝ) / β - (1 / (9 * β * α * m)) * β ^ 2 := by
    have h1 : (1 / (9 * β * α * m)) * β ^ 2 ≤ 1 / (9 * α) := by
      have hβm : β ≤ m := le_max_right α β
      have hsq : β ^ 2 ≤ β * m := by rw [sq]; exact mul_le_mul_of_nonneg_left hβm hβ_pos.le
      have hden1 : 0 < 9 * β * α * m := mul_pos (mul_pos (mul_pos (by norm_num) hβ_pos) hα_pos) hm_pos
      have hden2 : 0 < 9 * α := mul_pos (by norm_num) hα_pos
      rw [show (1 / (9 * β * α * m)) * β ^ 2 = β ^ 2 / (9 * β * α * m) by ring,
        div_le_div_iff₀ hden1 hden2]
      have hmul := mul_le_mul_of_nonneg_right hsq hden2.le
      linarith only [hmul, show (β * m) * (9 * α) = 1 * (9 * β * α * m) by ring]
    have h2 : 1 / (9 * α) ≤ 1 := by
      rw [div_le_iff₀ (mul_pos (by norm_num) hα_pos)]; linarith only [hα_ge]
    have h3 : 3 * (141 / 100 : ℝ) / β ≥ 3 := by
      rw [ge_iff_le, le_div_iff₀ hβ_pos]; linarith only [hαβ_sum, hα_pos]
    linarith only [h1, h2, h3]
  have hJA := OMA.P_Green58_green_58_R2_H1.one_side_bessel_lower hs3 hα_pos hβ_pos hm_pos hcX2_A x hx_sum
  have hJB := OMA.P_Green58_green_58_R2_H1.one_side_bessel_lower hr3 hβ_pos hα_pos hm_pos hcX2_B y hy_sum
  have hJsum := OMA.P_Green58_green_58_R2_H1.J_bessel_symm_ge hα_pos hβ_pos hαβ_sum hbig
  -- Error bound: 2 / (α * β * p) <= 2 / (0.15 * 0.15 * 10^6) < 0.001
  have herr : 2 / (α * β * (p : ℝ)) ≤ 1 / 1000 := by
    rw [div_le_iff₀ (mul_pos (mul_pos hα_pos hβ_pos) hp_pos)]
    have hαβ : (15 / 100 : ℝ) * (15 / 100 : ℝ) ≤ α * β :=
      mul_le_mul hα_ge hβ_ge (by norm_num) hα_pos.le
    have hprod := mul_le_mul hαβ hp_big.le (by norm_num) (mul_pos hα_pos hβ_pos).le
    linarith only [hprod]
  -- Combine everything
  have hp_eq_s : (s : ℝ) / α = (p : ℝ) := by dsimp only [α]; field_simp [hs_pos.ne', hp_pos.ne']
  have hp_eq_r : (r : ℝ) / β = (p : ℝ) := by dsimp only [β]; field_simp [hr_pos.ne', hp_pos.ne']
  rw [hp_eq_s, hx_sq] at hJA
  rw [hp_eq_r, hy_sq] at hJB
  have hAB_symm1 : 8 / (9 * β * α) = 8 / (9 * α * β) := by ring
  have hAB_symm2 : 1 / (9 * β * α * m) = 1 / (9 * α * β * m) := by ring
  rw [hAB_symm1, hAB_symm2] at hJB
  have hscaled : (9017 / 1000 : ℝ) ≤
      (p : ℝ) * (∑ t : ZMod p, w t / (OMA.P_Green58_green_58_R2_H1.repr S T t : ℝ)) +
      (141 / 100 : ℝ) * (p : ℝ) * (∑ i ∈ S, α_w i ^ 2 + ∑ j ∈ T, β_w j ^ 2) := by
    linarith only [hR1_scaled, hJA, hJB, hJsum, herr]
  have hfinal := mul_le_mul_of_nonneg_left hscaled
    (div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1000) (sq_nonneg M)) hp_pos.le)
  rw [hR1_eq, hcA, hcB]
  have hL : 1000 * M ^ 2 / (p : ℝ) * (9017 / 1000 : ℝ) = 9017 * (M ^ 2 / (p : ℝ)) := by ring
  have hR : 1000 * M ^ 2 / (p : ℝ) *
      ((p : ℝ) * (∑ t : ZMod p, w t / (OMA.P_Green58_green_58_R2_H1.repr S T t : ℝ)) +
       (141 / 100 : ℝ) * (p : ℝ) * (∑ i ∈ S, α_w i ^ 2 + ∑ j ∈ T, β_w j ^ 2)) =
      1000 * (M ^ 2 * ∑ t : ZMod p, w t / (OMA.P_Green58_green_58_R2_H1.repr S T t : ℝ)) +
      1410 * (M ^ 2 * ∑ i ∈ S, α_w i ^ 2 + M ^ 2 * ∑ j ∈ T, β_w j ^ 2) := by
    field_simp [hp_pos.ne']; ring
  linarith only [hfinal, hL, hR]
