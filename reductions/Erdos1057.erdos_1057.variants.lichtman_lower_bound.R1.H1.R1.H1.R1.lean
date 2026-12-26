import OMAReductions.R_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R1_H1_R1
import Mathlib

/-!
Reduction of `Erdos1057.erdos_1057.variants.lichtman_lower_bound.R1.H1.R1.H1`
(Lichtman, arXiv:2211.09641, Theorem 1.2 applied to the five-factor box `p - 1 = r * s * t * m * n`).

We reduce the variable-endpoint prime count lower bound on `box5` to two standard inputs:
1. `H1`: Lichtman Theorem 1.2 in fixed-endpoint von Mangoldt form on narrow sub-boxes of
   `[1, 9/8]^4` for moduli `q = r * s * t * m` at level `33/64 < theta < 17/32`.
2. `H2`: Elementary prime-power error bound showing non-prime proper prime powers
   `r * s * t * m * n + 1` in `box5` contribute `o(x)` to the von Mangoldt sum.

Inside `main`, we subdivide `[1, 9/8]^4` into `K^4` disjoint sub-boxes, sandwich the
variable-endpoint arithmetic progression intervals `(q * M, (9/8) * q * M]` from below by
fixed-endpoint intervals `(c_lo * x, c_hi * x]`, apply `H1` at `c_hi` and `c_lo` on each sub-box,
subtract the prime-power contribution via `H2`, and divide by `log (2 * x)` to obtain the
prime count lower bound.
-/

-- Reduction Erdos1057.erdos_1057.variants.lichtman_lower_bound.R1.H1.R1.H1.R1
-- Credit: @bigdegenenergy

open Filter Real Finset
open scoped BigOperators

namespace OMA.R_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R1_H1_R1_H1_R1

private lemma biUnion_range_Ioc (f : ℕ → ℕ) (hf : ∀ i, f i ≤ f (i + 1)) (K : ℕ) :
    Finset.Ioc (f 0) (f K) = (Finset.range K).biUnion (fun i => Finset.Ioc (f i) (f (i + 1))) := by
  have hmono : Monotone f := monotone_nat_of_le_succ hf
  induction K with
  | zero =>
    simp
  | succ K ih =>
    rw [Finset.range_add_one, Finset.biUnion_insert, ← ih]
    ext x
    simp only [Finset.mem_Ioc, Finset.mem_union]
    have h0K : f 0 ≤ f K := hmono (Nat.zero_le K)
    have hKK : f K ≤ f (K + 1) := hf K
    omega

private lemma pairwiseDisjoint_range_Ioc (f : ℕ → ℕ) (hf : ∀ i, f i ≤ f (i + 1)) (K : ℕ) :
    ((Finset.range K : Finset ℕ) : Set ℕ).PairwiseDisjoint
      (fun i => Finset.Ioc (f i) (f (i + 1))) := by
  have hmono : Monotone f := monotone_nat_of_le_succ hf
  intro i _ j _ hij
  rw [Function.onFun, Finset.disjoint_left]
  intro x hxi hxj
  simp only [Finset.mem_Ioc] at hxi hxj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have : f (i + 1) ≤ f j := hmono hlt
    omega
  · have : f (j + 1) ≤ f i := hmono hgt
    omega

private lemma sum_product_biUnion_left {α β ι : Type*} [DecidableEq α] [DecidableEq β]
    (I : Finset ι) (f : ι → Finset α) (hdisj : (I : Set ι).PairwiseDisjoint f)
    (B : Finset β) (g : α × β → ℝ) :
    ∑ u ∈ (I.biUnion f) ×ˢ B, g u = ∑ i ∈ I, ∑ u ∈ f i ×ˢ B, g u := by
  rw [Finset.sum_product, Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl (fun i _ => (Finset.sum_product _ _ _).symm)

private lemma sum_product_biUnion_right {α β ι : Type*} [DecidableEq α] [DecidableEq β]
    (A : Finset α) (I : Finset ι) (f : ι → Finset β) (hdisj : (I : Set ι).PairwiseDisjoint f)
    (g : α × β → ℝ) :
    ∑ u ∈ A ×ˢ (I.biUnion f), g u = ∑ i ∈ I, ∑ u ∈ A ×ˢ f i, g u := by
  rw [Finset.sum_product]
  have h1 : ∀ a ∈ A, ∑ b ∈ I.biUnion f, g (a, b) = ∑ i ∈ I, ∑ b ∈ f i, g (a, b) :=
    fun a _ => Finset.sum_biUnion hdisj
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => (Finset.sum_product _ _ _).symm)

private lemma sum_box4_partition (K : ℕ) (fr fs ft fm : ℕ → Finset ℕ)
    (hdr : ((Finset.range K : Finset ℕ) : Set ℕ).PairwiseDisjoint fr)
    (hds : ((Finset.range K : Finset ℕ) : Set ℕ).PairwiseDisjoint fs)
    (hdt : ((Finset.range K : Finset ℕ) : Set ℕ).PairwiseDisjoint ft)
    (hdm : ((Finset.range K : Finset ℕ) : Set ℕ).PairwiseDisjoint fm)
    (g : ℕ × ℕ × ℕ × ℕ → ℝ) :
    ∑ u ∈ ((Finset.range K).biUnion fr) ×ˢ (((Finset.range K).biUnion fs) ×ˢ
        (((Finset.range K).biUnion ft) ×ˢ ((Finset.range K).biUnion fm))), g u =
      ∑ idx ∈ Finset.range K ×ˢ (Finset.range K ×ˢ (Finset.range K ×ˢ Finset.range K)),
        ∑ u ∈ fr idx.1 ×ˢ (fs idx.2.1 ×ˢ (ft idx.2.2.1 ×ˢ fm idx.2.2.2)), g u := by
  simp_rw [Finset.sum_product]
  rw [Finset.sum_biUnion hdr]
  refine Finset.sum_congr rfl (fun ir _ => ?_)
  have hstep1 : ∀ r ∈ fr ir,
      ∑ s ∈ (Finset.range K).biUnion fs,
        ∑ t ∈ (Finset.range K).biUnion ft, ∑ m ∈ (Finset.range K).biUnion fm, g (r, s, t, m) =
      ∑ is_ ∈ Finset.range K, ∑ it ∈ Finset.range K, ∑ im ∈ Finset.range K,
        ∑ s ∈ fs is_, ∑ t ∈ ft it, ∑ m ∈ fm im, g (r, s, t, m) := by
    intro r _
    rw [Finset.sum_biUnion hds]
    refine Finset.sum_congr rfl (fun is_ _ => ?_)
    have hstep2 : ∀ s ∈ fs is_,
        ∑ t ∈ (Finset.range K).biUnion ft, ∑ m ∈ (Finset.range K).biUnion fm, g (r, s, t, m) =
        ∑ it ∈ Finset.range K, ∑ im ∈ Finset.range K,
          ∑ t ∈ ft it, ∑ m ∈ fm im, g (r, s, t, m) := by
      intro s _
      rw [Finset.sum_biUnion hdt]
      refine Finset.sum_congr rfl (fun it _ => ?_)
      have hstep3 : ∀ t ∈ ft it, ∑ m ∈ (Finset.range K).biUnion fm, g (r, s, t, m) =
          ∑ im ∈ Finset.range K, ∑ m ∈ fm im, g (r, s, t, m) :=
        fun t _ => Finset.sum_biUnion hdm
      rw [Finset.sum_congr rfl hstep3, Finset.sum_comm]
    rw [Finset.sum_congr rfl hstep2, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun it _ => Finset.sum_comm)
  rw [Finset.sum_congr rfl hstep1, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun is_ _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun it _ => Finset.sum_comm)

private lemma sum_Ioc_filter_eq_sub (a b : ℕ) (hab : a ≤ b) (P : ℕ → Prop) [DecidablePred P]
    (f : ℕ → ℝ) :
    ∑ n ∈ (Finset.Ioc a b).filter P, f n =
      ∑ n ∈ (Finset.Icc 1 b).filter P, f n - ∑ n ∈ (Finset.Icc 1 a).filter P, f n := by
  have hunion : (Finset.Icc 1 b).filter P =
      (Finset.Icc 1 a).filter P ∪ (Finset.Ioc a b).filter P := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc, Finset.mem_union]
    by_cases hP : P n
    · simp only [hP, and_true]; omega
    · simp only [hP, and_false, or_self]
  have hdisj : Disjoint ((Finset.Icc 1 a).filter P) ((Finset.Ioc a b).filter P) := by
    rw [Finset.disjoint_left]
    intro n h1 h2
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at h1 h2
    omega
  rw [hunion, Finset.sum_union hdisj]
  ring

private lemma ioc_card_ge (A : ℝ) (hA : 16 ≤ A) :
    A / 16 ≤ ((Finset.Ioc ⌊A⌋₊ ⌊(9 / 8 : ℝ) * A⌋₊).card : ℝ) := by
  rw [Nat.card_Ioc]
  have hA0 : 0 ≤ A := by linarith
  have h1 : (⌊A⌋₊ : ℝ) ≤ A := Nat.floor_le hA0
  have h2 : (9 / 8 : ℝ) * A - 1 < (⌊(9 / 8 : ℝ) * A⌋₊ : ℝ) := Nat.sub_one_lt_floor _
  have hle : ⌊A⌋₊ ≤ ⌊(9 / 8 : ℝ) * A⌋₊ := Nat.floor_mono (by linarith)
  rw [Nat.cast_sub hle]
  linarith

private lemma eventually_all_finset {ι : Type*} (S : Finset ι) (P : ι → ℝ → Prop)
    (h : ∀ i ∈ S, ∀ᶠ x : ℝ in atTop, P i x) :
    ∀ᶠ x : ℝ in atTop, ∀ i ∈ S, P i x := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact Eventually.of_forall (fun _ _ hi => absurd hi (Finset.notMem_empty _))
  | @insert a s ha ih =>
    have ha' : ∀ᶠ x : ℝ in atTop, P a x := h a (Finset.mem_insert_self a s)
    have hs' : ∀ᶠ x : ℝ in atTop, ∀ i ∈ s, P i x :=
      ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    filter_upwards [ha', hs'] with x hxa hxs i hi
    rcases Finset.mem_insert.mp hi with rfl | his
    · exact hxa
    · exact hxs i his

private lemma one_add_pow_four_le (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 8) :
    (1 + t) ^ 4 ≤ 1 + 5 * t := by
  have h1 : 0 ≤ t ^ 2 := sq_nonneg t
  have h2 : t ^ 2 ≤ (1 / 8 : ℝ) * t := by nlinarith
  have h3 : t ^ 3 ≤ (1 / 64 : ℝ) * t := by nlinarith
  have h4 : t ^ 4 ≤ (1 / 512 : ℝ) * t := by nlinarith
  have hexp : (1 + t) ^ 4 = 1 + 4 * t + 6 * t ^ 2 + 4 * t ^ 3 + t ^ 4 := by ring
  linarith

private lemma subbox_ratio_bounds (K : ℕ) (hK : 16 ≤ K)
    (ir is_ it im : ℕ) (hir : ir < K) (his : is_ < K) (hit : it < K) (him : im < K) :
    let pt : ℕ → ℝ := fun k => 1 + (k : ℝ) / (8 * (K : ℝ))
    let A : ℝ := pt ir * pt is_ * pt it * pt im
    let B : ℝ := pt (ir + 1) * pt (is_ + 1) * pt (it + 1) * pt (im + 1)
    let c_lo : ℝ := B + 1 / (8 * (K : ℝ))
    let c_hi : ℝ := (9 / 8 : ℝ) * A
    1 ≤ c_lo ∧ c_lo ≤ c_hi ∧ c_hi ≤ 2 ∧ c_lo ≤ 2 ∧
      (1 - 7 / (K : ℝ)) * (B / 8) ≤ c_hi - c_lo := by
  intro pt A B c_lo c_hi
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hK16 : (16 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hpt_ge : ∀ k, (1 : ℝ) ≤ pt k := fun k => by
    dsimp [pt]
    have : 0 ≤ (k : ℝ) / (8 * (K : ℝ)) := by positivity
    linarith
  have hpt_le : ∀ k, k ≤ K → pt k ≤ 9 / 8 := fun k hk => by
    dsimp [pt]
    have hk' : (k : ℝ) ≤ (K : ℝ) := by exact_mod_cast hk
    have hdiv : (k : ℝ) / (8 * (K : ℝ)) ≤ 1 / 8 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  have hpt_step : ∀ k, pt (k + 1) ≤ pt k * (1 + 1 / (8 * (K : ℝ))) := fun k => by
    have hge := hpt_ge k
    have heq : pt (k + 1) = pt k + 1 / (8 * (K : ℝ)) := by
      dsimp [pt]
      push_cast
      ring
    rw [heq]
    nlinarith [show (0 : ℝ) < 1 / (8 * (K : ℝ)) by positivity]
  have hA_ge : 1 ≤ A := by
    dsimp [A]
    have h1 := hpt_ge ir
    have h2 := hpt_ge is_
    have h3 := hpt_ge it
    have h4 := hpt_ge im
    calc (1 : ℝ) = 1 * 1 * 1 * 1 := by norm_num
      _ ≤ pt ir * pt is_ * pt it * pt im := by gcongr
  have hA_le : A ≤ (9 / 8 : ℝ) ^ 4 := by
    dsimp [A]
    have h1 := hpt_le ir (by omega)
    have h2 := hpt_le is_ (by omega)
    have h3 := hpt_le it (by omega)
    have h4 := hpt_le im (by omega)
    have g1 : 0 ≤ pt ir := by linarith [hpt_ge ir]
    have g2 : 0 ≤ pt is_ := by linarith [hpt_ge is_]
    have g3 : 0 ≤ pt it := by linarith [hpt_ge it]
    have g4 : 0 ≤ pt im := by linarith [hpt_ge im]
    calc pt ir * pt is_ * pt it * pt im
        ≤ (9 / 8) * (9 / 8) * (9 / 8) * (9 / 8) := by gcongr
      _ = (9 / 8 : ℝ) ^ 4 := by ring
  have hB_ge : 1 ≤ B := by
    dsimp [B]
    have h1 := hpt_ge (ir + 1)
    have h2 := hpt_ge (is_ + 1)
    have h3 := hpt_ge (it + 1)
    have h4 := hpt_ge (im + 1)
    calc (1 : ℝ) = 1 * 1 * 1 * 1 := by norm_num
      _ ≤ pt (ir + 1) * pt (is_ + 1) * pt (it + 1) * pt (im + 1) := by gcongr
  have hB_le : B ≤ (9 / 8 : ℝ) ^ 4 := by
    dsimp [B]
    have h1 := hpt_le (ir + 1) (by omega)
    have h2 := hpt_le (is_ + 1) (by omega)
    have h3 := hpt_le (it + 1) (by omega)
    have h4 := hpt_le (im + 1) (by omega)
    have g1 : 0 ≤ pt (ir + 1) := by linarith [hpt_ge (ir + 1)]
    have g2 : 0 ≤ pt (is_ + 1) := by linarith [hpt_ge (is_ + 1)]
    have g3 : 0 ≤ pt (it + 1) := by linarith [hpt_ge (it + 1)]
    have g4 : 0 ≤ pt (im + 1) := by linarith [hpt_ge (im + 1)]
    calc pt (ir + 1) * pt (is_ + 1) * pt (it + 1) * pt (im + 1)
        ≤ (9 / 8) * (9 / 8) * (9 / 8) * (9 / 8) := by gcongr
      _ = (9 / 8 : ℝ) ^ 4 := by ring
  set t : ℝ := 1 / (8 * (K : ℝ))
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 / 8 := by
    dsimp [t]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hB_le_A : B ≤ A * (1 + 5 * t) := by
    have hpow := one_add_pow_four_le t ht0 ht1
    have h1 := hpt_step ir
    have h2 := hpt_step is_
    have h3 := hpt_step it
    have h4 := hpt_step im
    have g1 : 0 ≤ pt (ir + 1) := by linarith [hpt_ge (ir + 1)]
    have g2 : 0 ≤ pt (is_ + 1) := by linarith [hpt_ge (is_ + 1)]
    have g3 : 0 ≤ pt (it + 1) := by linarith [hpt_ge (it + 1)]
    have g4 : 0 ≤ pt (im + 1) := by linarith [hpt_ge (im + 1)]
    have ha1 : 0 ≤ pt ir * (1 + t) := by linarith [hpt_ge ir]
    have ha2 : 0 ≤ pt is_ * (1 + t) := by linarith [hpt_ge is_]
    have ha3 : 0 ≤ pt it * (1 + t) := by linarith [hpt_ge it]
    have ha4 : 0 ≤ pt im * (1 + t) := by linarith [hpt_ge im]
    calc B = pt (ir + 1) * pt (is_ + 1) * pt (it + 1) * pt (im + 1) := rfl
      _ ≤ (pt ir * (1 + t)) * (pt is_ * (1 + t)) * (pt it * (1 + t)) * (pt im * (1 + t)) := by
          gcongr
      _ = A * (1 + t) ^ 4 := by dsimp [A]; ring
      _ ≤ A * (1 + 5 * t) := mul_le_mul_of_nonneg_left hpow (by linarith)
  have hdiff_ge : (A / 8) * (1 - 6 / (K : ℝ)) ≤ c_hi - c_lo := by
    have h6 : 6 * t = (6 / (K : ℝ)) / 8 := by dsimp [t]; ring
    dsimp [c_hi, c_lo]
    have htA : t ≤ A * t := by nlinarith
    nlinarith
  have hmain_rat : (1 - 7 / (K : ℝ)) * (B / 8) ≤ c_hi - c_lo := by
    have h1 : 0 ≤ 1 - 7 / (K : ℝ) := by
      have : 7 / (K : ℝ) ≤ 7 / 16 := by
        rw [div_le_div_iff₀ hKpos (by norm_num)]
        linarith
      linarith
    have h2 : (1 - 7 / (K : ℝ)) * (B / 8) ≤ (1 - 7 / (K : ℝ)) * (A * (1 + 5 * t) / 8) := by
      have : B / 8 ≤ A * (1 + 5 * t) / 8 := by linarith
      exact mul_le_mul_of_nonneg_left this h1
    have h3 : (1 - 7 / (K : ℝ)) * (1 + 5 * t) ≤ 1 - 6 / (K : ℝ) := by
      have ht_eq : t = 1 / (8 * (K : ℝ)) := rfl
      have h5t : 5 * t = 5 / (8 * (K : ℝ)) := by rw [ht_eq]; ring
      rw [h5t]
      have hsq : 0 ≤ 35 / (8 * (K : ℝ) ^ 2) := by positivity
      have hdiff_id : (1 - 6 / (K : ℝ)) - (1 - 7 / (K : ℝ)) * (1 + 5 / (8 * (K : ℝ))) =
          3 / (8 * (K : ℝ)) + 35 / (8 * (K : ℝ) ^ 2) := by
        field_simp
        ring
      have hpos : 0 ≤ 3 / (8 * (K : ℝ)) + 35 / (8 * (K : ℝ) ^ 2) := by positivity
      linarith
    have h4 : (1 - 7 / (K : ℝ)) * (A * (1 + 5 * t) / 8) ≤ (A / 8) * (1 - 6 / (K : ℝ)) := by
      calc (1 - 7 / (K : ℝ)) * (A * (1 + 5 * t) / 8)
          = (A / 8) * ((1 - 7 / (K : ℝ)) * (1 + 5 * t)) := by ring
        _ ≤ (A / 8) * (1 - 6 / (K : ℝ)) := mul_le_mul_of_nonneg_left h3 (by linarith)
    linarith
  have hclo_le2 : c_lo ≤ 2 := by
    dsimp [c_lo]
    have ht16 : t ≤ 1 / 128 := by
      dsimp [t]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have h98 : (9 / 8 : ℝ) ^ 4 < 1.61 := by norm_num
    linarith
  have hchi_le2 : c_hi ≤ 2 := by
    dsimp [c_hi]
    have h98 : (9 / 8 : ℝ) * (9 / 8 : ℝ) ^ 4 < 2 := by norm_num
    linarith
  have hclo_le_chi : c_lo ≤ c_hi := by
    have hpos : 0 ≤ (A / 8) * (1 - 6 / (K : ℝ)) := by
      have : 6 / (K : ℝ) ≤ 6 / 16 := by
        rw [div_le_div_iff₀ hKpos (by norm_num)]
        linarith
      nlinarith
    linarith
  exact ⟨by dsimp [c_lo]; linarith, hclo_le_chi, hchi_le2, hclo_le2, hmain_rat⟩

private lemma inner_vonMangoldt_le (x θ A B c_lo c_hi : ℝ) (q : ℕ)
    (hx : 0 < x) (hq_pos : 0 < q) (hA_pos : 0 < A)
    (hpow : x ^ θ * x ^ (1 - θ) = x)
    (hq_gt : A * x ^ θ < (q : ℝ)) (hq_le : (q : ℝ) ≤ B * x ^ θ)
    (hclo_ge : B * x + 1 ≤ c_lo * x) (hchi_eq : c_hi = (9 / 8 : ℝ) * A) :
    ∑ p ∈ (Finset.Ioc ⌊c_lo * x⌋₊ ⌊c_hi * x⌋₊).filter (fun p => p ≡ 1 [MOD q]),
        ArithmeticFunction.vonMangoldt p ≤
      ∑ n ∈ Finset.Ioc ⌊x ^ (1 - θ)⌋₊ ⌊(9 / 8 : ℝ) * x ^ (1 - θ)⌋₊,
        ArithmeticFunction.vonMangoldt (q * n + 1) := by
  set Im := Finset.Ioc ⌊x ^ (1 - θ)⌋₊ ⌊(9 / 8 : ℝ) * x ^ (1 - θ)⌋₊
  set T := Im.image (fun n => q * n + 1)
  have hsum_T : ∑ n ∈ Im, ArithmeticFunction.vonMangoldt (q * n + 1) =
      ∑ p ∈ T, ArithmeticFunction.vonMangoldt p := by
    symm
    rw [Finset.sum_image]
    intro n₁ _ n₂ _ heq
    dsimp only at heq
    have hmul : q * n₁ = q * n₂ := by omega
    exact Nat.eq_of_mul_eq_mul_left hq_pos hmul
  rw [hsum_T]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_Ioc] at hp
  obtain ⟨⟨hplo, hphi⟩, hmod⟩ := hp
  have hB_pos : 0 < B := by
    have : 0 < x ^ θ := by positivity
    nlinarith
  have hclo_nn : 0 ≤ c_lo * x := by nlinarith
  have hp_gt : c_lo * x < (p : ℝ) := (Nat.floor_lt hclo_nn).mp hplo
  have hp_ge1 : 1 ≤ p := by
    have : (1 : ℝ) < (p : ℝ) := by nlinarith
    exact_mod_cast le_of_lt this
  have hqdvd : q ∣ p - 1 := by
    rw [← Nat.modEq_zero_iff_dvd]
    have h1 : (p - 1) + 1 ≡ 0 + 1 [MOD q] := by
      rwa [Nat.sub_add_cancel hp_ge1, Nat.zero_add]
    exact Nat.ModEq.add_right_cancel' 1 h1
  set n := (p - 1) / q
  have hqn1 : q * n + 1 = p := by
    rw [Nat.mul_div_cancel' hqdvd, Nat.sub_add_cancel hp_ge1]
  refine Finset.mem_image.mpr ⟨n, ?_, hqn1⟩
  rw [Finset.mem_Ioc]
  have hqR_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
  have hqnR : (q : ℝ) * (n : ℝ) + 1 = (p : ℝ) := by exact_mod_cast hqn1
  constructor
  · rw [Nat.floor_lt (by positivity)]
    have h1 : (q : ℝ) * x ^ (1 - θ) + 1 ≤ B * x + 1 := by
      have hmul : (q : ℝ) * x ^ (1 - θ) ≤ (B * x ^ θ) * x ^ (1 - θ) :=
        mul_le_mul_of_nonneg_right hq_le (by positivity)
      calc (q : ℝ) * x ^ (1 - θ) + 1
          ≤ (B * x ^ θ) * x ^ (1 - θ) + 1 := by linarith
        _ = B * (x ^ θ * x ^ (1 - θ)) + 1 := by ring
        _ = B * x + 1 := by rw [hpow]
    have h2 : (q : ℝ) * x ^ (1 - θ) < (q : ℝ) * (n : ℝ) := by linarith
    exact lt_of_mul_lt_mul_left h2 (le_of_lt hqR_pos)
  · rw [Nat.le_floor_iff (by positivity)]
    have hchi_nn : 0 ≤ c_hi * x := by rw [hchi_eq]; positivity
    have hp_le : (p : ℝ) ≤ c_hi * x := (Nat.le_floor_iff hchi_nn).mp hphi
    have h1 : (q : ℝ) * (n : ℝ) < (9 / 8 : ℝ) * (q : ℝ) * x ^ (1 - θ) := by
      have hmul : (9 / 8 : ℝ) * (A * x ^ θ) * x ^ (1 - θ) <
          (9 / 8 : ℝ) * (q : ℝ) * x ^ (1 - θ) := by
        have hfac : 0 < (9 / 8 : ℝ) * x ^ (1 - θ) := by positivity
        nlinarith
      have heq : (9 / 8 : ℝ) * (A * x ^ θ) * x ^ (1 - θ) = c_hi * x := by
        rw [hchi_eq]
        calc (9 / 8 : ℝ) * (A * x ^ θ) * x ^ (1 - θ)
            = (9 / 8 : ℝ) * A * (x ^ θ * x ^ (1 - θ)) := by ring
          _ = (9 / 8 : ℝ) * A * x := by rw [hpow]
      linarith
    have h2 : (n : ℝ) < (9 / 8 : ℝ) * x ^ (1 - θ) := by
      have : (q : ℝ) * (n : ℝ) < (q : ℝ) * ((9 / 8 : ℝ) * x ^ (1 - θ)) := by linarith
      exact lt_of_mul_lt_mul_left this (le_of_lt hqR_pos)
    exact le_of_lt h2

private lemma subbox_lb_step (x θ A B c_lo c_hi η_sub : ℝ) (K : ℕ)
    (subbox : Finset (ℕ × ℕ × ℕ × ℕ))
    (hx0 : 0 < x) (hA_pos : 0 < A) (h7K_le1 : 7 / (K : ℝ) ≤ 1)
    (hpow_1 : x ^ θ * x ^ (1 - θ) = x)
    (hclochi : c_lo ≤ c_hi) (hrat_lb : (1 - 7 / (K : ℝ)) * (B / 8) ≤ c_hi - c_lo)
    (hclo_ge : B * x + 1 ≤ c_lo * x) (hchi_eq : c_hi = (9 / 8 : ℝ) * A)
    (hmem : ∀ u ∈ subbox, A * x ^ θ < ((u.1 * u.2.1 * u.2.2.1 * u.2.2.2 : ℕ) : ℝ) ∧
      ((u.1 * u.2.1 * u.2.2.1 * u.2.2.2 : ℕ) : ℝ) ≤ B * x ^ θ)
    (hhi_abs : |∑ u ∈ subbox,
      ((∑ n ∈ (Finset.Icc 1 ⌊c_hi * x⌋₊).filter
          (fun n => n ≡ 1 [MOD (u.1 * u.2.1 * u.2.2.1 * u.2.2.2)]),
          ArithmeticFunction.vonMangoldt n) -
        (c_hi * x) / (Nat.totient (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) : ℝ))| ≤ η_sub * x)
    (hlo_abs : |∑ u ∈ subbox,
      ((∑ n ∈ (Finset.Icc 1 ⌊c_lo * x⌋₊).filter
          (fun n => n ≡ 1 [MOD (u.1 * u.2.1 * u.2.2.1 * u.2.2.2)]),
          ArithmeticFunction.vonMangoldt n) -
        (c_lo * x) / (Nat.totient (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) : ℝ))| ≤ η_sub * x) :
    (1 - 7 / (K : ℝ)) * ((x ^ (1 - θ) / 8) *
      ∑ u ∈ subbox, ((u.1 * u.2.1 * u.2.2.1 * u.2.2.2 : ℕ) : ℝ) /
        (Nat.totient (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) : ℝ)) - 2 * η_sub * x ≤
    ∑ u ∈ subbox, ∑ n ∈ Finset.Ioc ⌊x ^ (1 - θ)⌋₊ ⌊(9 / 8 : ℝ) * x ^ (1 - θ)⌋₊,
      ArithmeticFunction.vonMangoldt (u.1 * u.2.1 * u.2.2.1 * u.2.2.2 * n + 1) := by
  let q4 : ℕ × ℕ × ℕ × ℕ → ℕ := fun u => u.1 * u.2.1 * u.2.2.1 * u.2.2.2
  have hhi_lb : (∑ u ∈ subbox, (c_hi * x) / (Nat.totient (q4 u) : ℝ)) - η_sub * x ≤
      ∑ u ∈ subbox, ∑ n ∈ (Finset.Icc 1 ⌊c_hi * x⌋₊).filter (fun n => n ≡ 1 [MOD q4 u]),
        ArithmeticFunction.vonMangoldt n := by
    have h1 := (abs_le.mp hhi_abs).1
    rw [Finset.sum_sub_distrib] at h1
    linarith
  have hlo_ub : (∑ u ∈ subbox, ∑ n ∈ (Finset.Icc 1 ⌊c_lo * x⌋₊).filter (fun n => n ≡ 1 [MOD q4 u]),
        ArithmeticFunction.vonMangoldt n) ≤
      (∑ u ∈ subbox, (c_lo * x) / (Nat.totient (q4 u) : ℝ)) + η_sub * x := by
    have h1 := (abs_le.mp hlo_abs).2
    rw [Finset.sum_sub_distrib] at h1
    linarith
  have hfl_le : ⌊c_lo * x⌋₊ ≤ ⌊c_hi * x⌋₊ :=
    Nat.floor_mono (mul_le_mul_of_nonneg_right hclochi (le_of_lt hx0))
  have hdiff_eq : ∑ u ∈ subbox,
        ∑ p ∈ (Finset.Ioc ⌊c_lo * x⌋₊ ⌊c_hi * x⌋₊).filter (fun p => p ≡ 1 [MOD q4 u]),
          ArithmeticFunction.vonMangoldt p =
      (∑ u ∈ subbox, ∑ p ∈ (Finset.Icc 1 ⌊c_hi * x⌋₊).filter (fun p => p ≡ 1 [MOD q4 u]),
        ArithmeticFunction.vonMangoldt p) -
      (∑ u ∈ subbox, ∑ p ∈ (Finset.Icc 1 ⌊c_lo * x⌋₊).filter (fun p => p ≡ 1 [MOD q4 u]),
        ArithmeticFunction.vonMangoldt p) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun u _ => sum_Ioc_filter_eq_sub _ _ hfl_le _ _)
  have hstep_le : ∑ u ∈ subbox,
        ∑ p ∈ (Finset.Ioc ⌊c_lo * x⌋₊ ⌊c_hi * x⌋₊).filter (fun p => p ≡ 1 [MOD q4 u]),
          ArithmeticFunction.vonMangoldt p ≤
      ∑ u ∈ subbox, ∑ n ∈ Finset.Ioc ⌊x ^ (1 - θ)⌋₊ ⌊(9 / 8 : ℝ) * x ^ (1 - θ)⌋₊,
        ArithmeticFunction.vonMangoldt (q4 u * n + 1) := by
    refine Finset.sum_le_sum (fun u hu => ?_)
    obtain ⟨hq_gt, hq_le⟩ := hmem u hu
    have hq_pos : 0 < q4 u := by
      have : (0 : ℝ) < (q4 u : ℝ) := lt_trans (by positivity) hq_gt
      exact_mod_cast this
    exact inner_vonMangoldt_le x θ A B c_lo c_hi (q4 u) hx0 hq_pos hA_pos hpow_1 hq_gt hq_le
      hclo_ge hchi_eq
  have hmain_term : (1 - 7 / (K : ℝ)) * ((x ^ (1 - θ) / 8) *
        ∑ u ∈ subbox, (q4 u : ℝ) / (Nat.totient (q4 u) : ℝ)) ≤
      (∑ u ∈ subbox, (c_hi * x) / (Nat.totient (q4 u) : ℝ)) -
      (∑ u ∈ subbox, (c_lo * x) / (Nat.totient (q4 u) : ℝ)) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum (fun u hu => ?_)
    have hq_le := (hmem u hu).2
    have h17_nn : 0 ≤ 1 - 7 / (K : ℝ) := by linarith
    have hphi_nn : 0 ≤ (Nat.totient (q4 u) : ℝ) := Nat.cast_nonneg _
    have hsub_eq : (c_hi * x) / (Nat.totient (q4 u) : ℝ) -
        (c_lo * x) / (Nat.totient (q4 u) : ℝ) =
        ((c_hi - c_lo) * x) / (Nat.totient (q4 u) : ℝ) := by ring
    rw [hsub_eq]
    have hnum : (1 - 7 / (K : ℝ)) * (x ^ (1 - θ) / 8) * (q4 u : ℝ) ≤ (c_hi - c_lo) * x := by
      calc (1 - 7 / (K : ℝ)) * (x ^ (1 - θ) / 8) * (q4 u : ℝ)
          ≤ (1 - 7 / (K : ℝ)) * (x ^ (1 - θ) / 8) * (B * x ^ θ) := by
            have hfac : 0 ≤ (1 - 7 / (K : ℝ)) * (x ^ (1 - θ) / 8) := by positivity
            exact mul_le_mul_of_nonneg_left hq_le hfac
        _ = ((1 - 7 / (K : ℝ)) * (B / 8)) * (x ^ θ * x ^ (1 - θ)) := by ring
        _ = ((1 - 7 / (K : ℝ)) * (B / 8)) * x := by rw [hpow_1]
        _ ≤ (c_hi - c_lo) * x := mul_le_mul_of_nonneg_right hrat_lb (le_of_lt hx0)
    have hrewrite : (1 - 7 / (K : ℝ)) * (x ^ (1 - θ) / 8 * ((q4 u : ℝ) / (Nat.totient (q4 u) : ℝ))) =
        ((1 - 7 / (K : ℝ)) * (x ^ (1 - θ) / 8) * (q4 u : ℝ)) / (Nat.totient (q4 u) : ℝ) := by
      ring
    rw [hrewrite]
    exact div_le_div_of_nonneg_right hnum hphi_nn
  linarith

private lemma main_finish (x θ ε ε' η_sub η_pp : ℝ) (K : ℕ)
    (Ir Is Im : Finset ℕ)
    (hx64 : 64 ≤ x) (hε'_pos : 0 < ε') (hε'_le_ε : ε' ≤ ε) (hε'_le_half : ε' ≤ 1 / 2)
    (h7K : 7 / (K : ℝ) ≤ ε' / 4)
    (hlog2x : Real.log (2 * x) ≤ (1 + ε' / 2) * Real.log x)
    (hpow_1 : x ^ θ * x ^ (1 - θ) = x)
    (hcard_lb : x ^ θ / (16 ^ 4 : ℝ) ≤ ((Ir ×ˢ (Is ×ˢ (Is ×ˢ Im))).card : ℝ))
    (hIr_pos : ∀ r ∈ Ir, 0 < r) (hIs_pos : ∀ s ∈ Is, 0 < s) (hIm_pos : ∀ m ∈ Im, 0 < m)
    (hprod_ub : ∀ u ∈ Ir ×ˢ (Is ×ˢ (Is ×ˢ (Im ×ˢ Im))),
      ((u.1 * u.2.1 * u.2.2.1 * u.2.2.2.1 * u.2.2.2.2 + 1 : ℕ) : ℝ) ≤ 2 * x)
    (hcoeff : 2 * ((K : ℝ) ^ 4) * η_sub + η_pp = (ε' / 4) / (8 * 16 ^ 4 : ℝ))
    (hsum_all_lb :
      (1 - 7 / (K : ℝ)) * ((x ^ (1 - θ) / 8) *
        ∑ u ∈ Ir ×ˢ (Is ×ˢ (Is ×ˢ Im)),
          ((u.1 * u.2.1 * u.2.2.1 * u.2.2.2 : ℕ) : ℝ) /
            (Nat.totient (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) : ℝ)) -
        2 * ((K : ℝ) ^ 4) * η_sub * x ≤
      ∑ u ∈ Ir ×ˢ (Is ×ˢ (Is ×ˢ Im)), ∑ n ∈ Im,
        ArithmeticFunction.vonMangoldt (u.1 * u.2.1 * u.2.2.1 * u.2.2.2 * n + 1))
    (hpp : ∑ u ∈ (Ir ×ˢ (Is ×ˢ (Is ×ˢ (Im ×ˢ Im)))).filter
        (fun u => ¬ (u.1 * u.2.1 * u.2.2.1 * u.2.2.2.1 * u.2.2.2.2 + 1).Prime),
        ArithmeticFunction.vonMangoldt
          (u.1 * u.2.1 * u.2.2.1 * u.2.2.2.1 * u.2.2.2.2 + 1) ≤ η_pp * x) :
    (1 - ε) * ((x ^ (1 - θ) / (8 * Real.log x)) *
      ∑ u ∈ Ir ×ˢ (Is ×ˢ (Is ×ˢ Im)),
        ((u.1 * u.2.1 * u.2.2.1 * u.2.2.2 : ℕ) : ℝ) /
          ((Nat.totient (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) : ℕ) : ℝ)) ≤
      ((((Ir ×ˢ (Is ×ˢ (Is ×ˢ (Im ×ˢ Im)))).filter (fun u =>
        (u.1 * u.2.1 * u.2.2.1 * u.2.2.2.1 * u.2.2.2.2 + 1).Prime)).card : ℕ) : ℝ) := by
  have hx0 : 0 < x := by linarith
  have hx1 : 1 < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos hx1
  let box4 := Ir ×ˢ (Is ×ˢ (Is ×ˢ Im))
  let box5 := Ir ×ˢ (Is ×ˢ (Is ×ˢ (Im ×ˢ Im)))
  let q4 : ℕ × ℕ × ℕ × ℕ → ℕ := fun u => u.1 * u.2.1 * u.2.2.1 * u.2.2.2
  let fprod5 : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ :=
    fun u => u.1 * u.2.1 * u.2.2.1 * u.2.2.2.1 * u.2.2.2.2 + 1
  have hbox5_eq : ∑ u ∈ box5, ArithmeticFunction.vonMangoldt (fprod5 u) =
      ∑ u ∈ box4, ∑ n ∈ Im, ArithmeticFunction.vonMangoldt (q4 u * n + 1) := by
    dsimp only [box5, box4, fprod5, q4]
    simp_rw [Finset.sum_product]
  let sum4 : ℝ := ∑ u ∈ box4, (q4 u : ℝ) / (Nat.totient (q4 u) : ℝ)
  let M0 : ℝ := (x ^ (1 - θ) / 8) * sum4
  have hM0_lb : x / (8 * 16 ^ 4 : ℝ) ≤ M0 := by
    have hsum4_ge : (box4.card : ℝ) ≤ sum4 := by
      have hcard_eq : (box4.card : ℝ) = ∑ _u ∈ box4, (1 : ℝ) := by simp
      rw [hcard_eq]
      refine Finset.sum_le_sum (fun u hu => ?_)
      have hu1 : u.1 ∈ Ir := (Finset.mem_product.mp hu).1
      have hu2 : u.2.1 ∈ Is := (Finset.mem_product.mp (Finset.mem_product.mp hu).2).1
      have hu3 : u.2.2.1 ∈ Is :=
        (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_product.mp hu).2).2).1
      have hu4 : u.2.2.2 ∈ Im :=
        (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_product.mp hu).2).2).2
      have hqp : 0 < q4 u :=
        Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (hIr_pos _ hu1) (hIs_pos _ hu2)) (hIs_pos _ hu3))
          (hIm_pos _ hu4)
      have hphi_pos : (0 : ℝ) < (Nat.totient (q4 u) : ℝ) := by
        exact_mod_cast Nat.totient_pos.mpr hqp
      rw [one_le_div hphi_pos]
      exact_mod_cast Nat.totient_le (q4 u)
    calc x / (8 * 16 ^ 4 : ℝ)
        = (x ^ θ * x ^ (1 - θ)) / (8 * 16 ^ 4 : ℝ) := by rw [hpow_1]
      _ = (x ^ (1 - θ) / 8) * (x ^ θ / (16 ^ 4 : ℝ)) := by ring
      _ ≤ (x ^ (1 - θ) / 8) * (box4.card : ℝ) :=
          mul_le_mul_of_nonneg_left hcard_lb (by positivity)
      _ ≤ M0 := mul_le_mul_of_nonneg_left hsum4_ge (by positivity)
  have hM0_nn : 0 ≤ M0 := le_trans (by positivity) hM0_lb
  have herr_le : (2 * ((K : ℝ) ^ 4) * η_sub + η_pp) * x ≤ (ε' / 4) * M0 := by
    rw [hcoeff]
    calc ((ε' / 4) / (8 * 16 ^ 4 : ℝ)) * x
        = (ε' / 4) * (x / (8 * 16 ^ 4 : ℝ)) := by ring
      _ ≤ (ε' / 4) * M0 := mul_le_mul_of_nonneg_left hM0_lb (by positivity)
  have hsplit := (Finset.sum_filter_add_sum_filter_not box5
    (fun u => (fprod5 u).Prime) (fun u => ArithmeticFunction.vonMangoldt (fprod5 u))).symm
  have hprime_sum_ub : ∑ u ∈ box5.filter (fun u => (fprod5 u).Prime),
        ArithmeticFunction.vonMangoldt (fprod5 u) ≤
      ((box5.filter (fun u => (fprod5 u).Prime)).card : ℝ) * Real.log (2 * x) := by
    calc ∑ u ∈ box5.filter (fun u => (fprod5 u).Prime), ArithmeticFunction.vonMangoldt (fprod5 u)
        ≤ ∑ _u ∈ box5.filter (fun u => (fprod5 u).Prime), Real.log (2 * x) := by
          refine Finset.sum_le_sum (fun u hu => ?_)
          have hubox : u ∈ box5 := (Finset.mem_filter.mp hu).1
          have hup : (fprod5 u).Prime := (Finset.mem_filter.mp hu).2
          rw [ArithmeticFunction.vonMangoldt_apply_prime hup]
          exact Real.log_le_log (by exact_mod_cast hup.pos) (hprod_ub u hubox)
      _ = ((box5.filter (fun u => (fprod5 u).Prime)).card : ℝ) * Real.log (2 * x) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hprime_lb_log : (1 - ε' / 2) * M0 ≤
      ((box5.filter (fun u => (fprod5 u).Prime)).card : ℝ) * Real.log (2 * x) := by
    have h7M : (1 - ε' / 4) * M0 ≤ (1 - 7 / (K : ℝ)) * M0 :=
      mul_le_mul_of_nonneg_right (by linarith) hM0_nn
    have h5_lb : (1 - 7 / (K : ℝ)) * M0 - 2 * ((K : ℝ) ^ 4) * η_sub * x ≤
        ∑ u ∈ box5, ArithmeticFunction.vonMangoldt (fprod5 u) := by
      rw [hbox5_eq]
      exact hsum_all_lb
    linarith
  have hfinal_mul : (1 - ε) * (M0 / Real.log x) * Real.log (2 * x) ≤
      ((box5.filter (fun u => (fprod5 u).Prime)).card : ℝ) * Real.log (2 * x) := by
    have h1 : (1 - ε) * (M0 / Real.log x) * Real.log (2 * x) ≤
        (1 - ε') * (M0 / Real.log x) * ((1 + ε' / 2) * Real.log x) := by
      have hlog2_nn : 0 ≤ Real.log (2 * x) := Real.log_nonneg (by linarith)
      have hMlog_nn : 0 ≤ M0 / Real.log x := div_nonneg hM0_nn (le_of_lt hlogx_pos)
      by_cases h1e : 0 ≤ 1 - ε
      · calc (1 - ε) * (M0 / Real.log x) * Real.log (2 * x)
            ≤ (1 - ε') * (M0 / Real.log x) * Real.log (2 * x) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (by linarith) hMlog_nn) hlog2_nn
          _ ≤ (1 - ε') * (M0 / Real.log x) * ((1 + ε' / 2) * Real.log x) :=
              mul_le_mul_of_nonneg_left hlog2x (mul_nonneg (by linarith) hMlog_nn)
      · have hlhs_neg : (1 - ε) * (M0 / Real.log x) * Real.log (2 * x) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonpos_of_nonneg (by linarith [lt_of_not_ge h1e]) hMlog_nn) hlog2_nn
        have hrhs_nn : 0 ≤ (1 - ε') * (M0 / Real.log x) * ((1 + ε' / 2) * Real.log x) :=
          mul_nonneg (mul_nonneg (by linarith) hMlog_nn) (by positivity)
        linarith
    have h2 : (1 - ε') * (M0 / Real.log x) * ((1 + ε' / 2) * Real.log x) =
        ((1 - ε') * (1 + ε' / 2)) * M0 := by
      have hne : Real.log x ≠ 0 := ne_of_gt hlogx_pos
      field_simp
    have h3 : ((1 - ε') * (1 + ε' / 2)) * M0 ≤ (1 - ε' / 2) * M0 := by
      have hquad : (1 - ε') * (1 + ε' / 2) ≤ 1 - ε' / 2 := by nlinarith
      exact mul_le_mul_of_nonneg_right hquad hM0_nn
    linarith
  have hlog2_pos : 0 < Real.log (2 * x) := Real.log_pos (by linarith)
  have hres := le_of_mul_le_mul_right hfinal_mul hlog2_pos
  have hgoal_eq : (1 - ε) * ((x ^ (1 - θ) / (8 * Real.log x)) * sum4) =
      (1 - ε) * (M0 / Real.log x) := by
    dsimp [M0]
    ring
  rw [hgoal_eq]
  exact hres

private lemma box4_card_lb (x θ αr αs αm : ℝ) (Ir Is Im : Finset ℕ)
    (hx0 : 0 < x) (hpow_θ : x ^ αr * x ^ αs * x ^ αs * x ^ αm = x ^ θ)
    (hcr : x ^ αr / 16 ≤ (Ir.card : ℝ)) (hcs : x ^ αs / 16 ≤ (Is.card : ℝ))
    (hcm : x ^ αm / 16 ≤ (Im.card : ℝ)) :
    x ^ θ / (16 ^ 4 : ℝ) ≤ ((Ir ×ˢ (Is ×ˢ (Is ×ˢ Im))).card : ℝ) := by
  have hbox4_card : ((Ir ×ˢ (Is ×ˢ (Is ×ˢ Im))).card : ℝ) =
      (Ir.card : ℝ) * (Is.card : ℝ) * (Is.card : ℝ) * (Im.card : ℝ) := by
    rw [Finset.card_product, Finset.card_product, Finset.card_product]
    push_cast
    ring
  rw [hbox4_card]
  have hr0 : 0 ≤ x ^ αr / 16 := by positivity
  have hs0 : 0 ≤ x ^ αs / 16 := by positivity
  have hm0 : 0 ≤ x ^ αm / 16 := by positivity
  calc x ^ θ / (16 ^ 4 : ℝ)
      = (x ^ αr * x ^ αs * x ^ αs * x ^ αm) / (16 ^ 4 : ℝ) := by rw [hpow_θ]
    _ = (x ^ αr / 16) * (x ^ αs / 16) * (x ^ αs / 16) * (x ^ αm / 16) := by ring
    _ ≤ (Ir.card : ℝ) * (Is.card : ℝ) * (Is.card : ℝ) * (Im.card : ℝ) := by gcongr

private lemma box4_vonMangoldt_lb (x θ αr αs αm η_sub : ℝ) (K : ℕ) (pt : ℕ → ℝ)
    (Ir Is Im : Finset ℕ) (fr fs fm : ℕ → Finset ℕ)
    (hx0 : 0 < x) (hx8K : 8 * (K : ℝ) ≤ x) (hK16 : 16 ≤ K) (hKpos : (0 : ℝ) < (K : ℝ))
    (h7K_le1 : 7 / (K : ℝ) ≤ 1)
    (hpow_θ : x ^ αr * x ^ αs * x ^ αs * x ^ αm = x ^ θ)
    (hpow_1 : x ^ θ * x ^ (1 - θ) = x)
    (hpt_eq : pt = fun k : ℕ => 1 + (k : ℝ) / (8 * (K : ℝ)))
    (hpt_ge : ∀ k, (1 : ℝ) ≤ pt k)
    (hIr_eq : Ir = (Finset.range K).biUnion fr)
    (hIs_eq : Is = (Finset.range K).biUnion fs)
    (hIm_eq : Im = (Finset.range K).biUnion fm)
    (hIm_def : Im = Finset.Ioc ⌊x ^ (1 - θ)⌋₊ ⌊(9 / 8 : ℝ) * x ^ (1 - θ)⌋₊)
    (hfr_def : ∀ i, fr i = Finset.Ioc ⌊pt i * x ^ αr⌋₊ ⌊pt (i + 1) * x ^ αr⌋₊)
    (hfs_def : ∀ i, fs i = Finset.Ioc ⌊pt i * x ^ αs⌋₊ ⌊pt (i + 1) * x ^ αs⌋₊)
    (hfm_def : ∀ i, fm i = Finset.Ioc ⌊pt i * x ^ αm⌋₊ ⌊pt (i + 1) * x ^ αm⌋₊)
    (hdr : ((Finset.range K : Finset ℕ) : Set ℕ).PairwiseDisjoint fr)
    (hds : ((Finset.range K : Finset ℕ) : Set ℕ).PairwiseDisjoint fs)
    (hdm : ((Finset.range K : Finset ℕ) : Set ℕ).PairwiseDisjoint fm)
    (hsub_all : ∀ idx ∈ Finset.range K ×ˢ (Finset.range K ×ˢ (Finset.range K ×ˢ Finset.range K)),
      let A := pt idx.1 * pt idx.2.1 * pt idx.2.2.1 * pt idx.2.2.2
      let B := pt (idx.1 + 1) * pt (idx.2.1 + 1) * pt (idx.2.2.1 + 1) * pt (idx.2.2.2 + 1)
      let c_lo := B + 1 / (8 * (K : ℝ))
      let c_hi := (9 / 8 : ℝ) * A
      let subbox := fr idx.1 ×ˢ (fs idx.2.1 ×ˢ (fs idx.2.2.1 ×ˢ fm idx.2.2.2))
      |∑ u ∈ subbox,
        ((∑ n ∈ (Finset.Icc 1 ⌊c_hi * x⌋₊).filter
            (fun n => n ≡ 1 [MOD (u.1 * u.2.1 * u.2.2.1 * u.2.2.2)]),
            ArithmeticFunction.vonMangoldt n) -
          (c_hi * x) / (Nat.totient (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) : ℝ))| ≤ η_sub * x ∧
      |∑ u ∈ subbox,
        ((∑ n ∈ (Finset.Icc 1 ⌊c_lo * x⌋₊).filter
            (fun n => n ≡ 1 [MOD (u.1 * u.2.1 * u.2.2.1 * u.2.2.2)]),
            ArithmeticFunction.vonMangoldt n) -
          (c_lo * x) / (Nat.totient (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) : ℝ))| ≤ η_sub * x) :
    (1 - 7 / (K : ℝ)) * ((x ^ (1 - θ) / 8) *
      ∑ u ∈ Ir ×ˢ (Is ×ˢ (Is ×ˢ Im)),
        ((u.1 * u.2.1 * u.2.2.1 * u.2.2.2 : ℕ) : ℝ) /
          (Nat.totient (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) : ℝ)) -
      2 * ((K : ℝ) ^ 4) * η_sub * x ≤
    ∑ u ∈ Ir ×ˢ (Is ×ˢ (Is ×ˢ Im)), ∑ n ∈ Im,
      ArithmeticFunction.vonMangoldt (u.1 * u.2.1 * u.2.2.1 * u.2.2.2 * n + 1) := by
  let idxSet := Finset.range K ×ˢ (Finset.range K ×ˢ (Finset.range K ×ˢ Finset.range K))
  have hsub_lb : ∀ idx ∈ idxSet,
      (1 - 7 / (K : ℝ)) * ((x ^ (1 - θ) / 8) *
        ∑ u ∈ fr idx.1 ×ˢ (fs idx.2.1 ×ˢ (fs idx.2.2.1 ×ˢ fm idx.2.2.2)),
          ((u.1 * u.2.1 * u.2.2.1 * u.2.2.2 : ℕ) : ℝ) /
            (Nat.totient (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) : ℝ)) - 2 * η_sub * x ≤
      ∑ u ∈ fr idx.1 ×ˢ (fs idx.2.1 ×ˢ (fs idx.2.2.1 ×ˢ fm idx.2.2.2)),
        ∑ n ∈ Im, ArithmeticFunction.vonMangoldt (u.1 * u.2.1 * u.2.2.1 * u.2.2.2 * n + 1) := by
    intro idx hidx
    have hir : idx.1 < K := Finset.mem_range.mp (Finset.mem_product.mp hidx).1
    have his : idx.2.1 < K :=
      Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_product.mp hidx).2).1
    have hit : idx.2.2.1 < K :=
      Finset.mem_range.mp
        (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_product.mp hidx).2).2).1
    have him : idx.2.2.2 < K :=
      Finset.mem_range.mp
        (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_product.mp hidx).2).2).2
    have hrat := subbox_ratio_bounds K hK16 idx.1 idx.2.1 idx.2.2.1 idx.2.2.2 hir his hit him
    rw [← hpt_eq] at hrat
    obtain ⟨_, hclochi, _, _, hrat_lb⟩ := hrat
    set A := pt idx.1 * pt idx.2.1 * pt idx.2.2.1 * pt idx.2.2.2
    set B := pt (idx.1 + 1) * pt (idx.2.1 + 1) * pt (idx.2.2.1 + 1) * pt (idx.2.2.2 + 1)
    set c_lo := B + 1 / (8 * (K : ℝ))
    set c_hi := (9 / 8 : ℝ) * A
    have hA_pos : 0 < A := by
      dsimp [A]
      have := hpt_ge idx.1; have := hpt_ge idx.2.1
      have := hpt_ge idx.2.2.1; have := hpt_ge idx.2.2.2
      positivity
    have hclo_ge : B * x + 1 ≤ c_lo * x := by
      dsimp [c_lo]
      have h1 : 1 ≤ 1 / (8 * (K : ℝ)) * x := by
        rw [one_div_mul_eq_div, one_le_div (by positivity)]
        exact hx8K
      linarith
    have ⟨hhi_abs, hlo_abs⟩ := hsub_all idx hidx
    rw [hIm_def]
    refine subbox_lb_step x θ A B c_lo c_hi η_sub K
      (fr idx.1 ×ˢ (fs idx.2.1 ×ˢ (fs idx.2.2.1 ×ˢ fm idx.2.2.2)))
      hx0 hA_pos h7K_le1 hpow_1 hclochi hrat_lb hclo_ge rfl ?_ hhi_abs hlo_abs
    intro u hu
    have hu1 : u.1 ∈ fr idx.1 := (Finset.mem_product.mp hu).1
    have hu2 : u.2.1 ∈ fs idx.2.1 := (Finset.mem_product.mp (Finset.mem_product.mp hu).2).1
    have hu3 : u.2.2.1 ∈ fs idx.2.2.1 :=
      (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_product.mp hu).2).2).1
    have hu4 : u.2.2.2 ∈ fm idx.2.2.2 :=
      (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_product.mp hu).2).2).2
    rw [hfr_def] at hu1; rw [hfs_def] at hu2 hu3; rw [hfm_def] at hu4
    have h1g : pt idx.1 * x ^ αr < (u.1 : ℝ) :=
      (Nat.floor_lt (by have := hpt_ge idx.1; positivity)).mp (Finset.mem_Ioc.mp hu1).1
    have h1l : (u.1 : ℝ) ≤ pt (idx.1 + 1) * x ^ αr :=
      (Nat.le_floor_iff (by have := hpt_ge (idx.1 + 1); positivity)).mp (Finset.mem_Ioc.mp hu1).2
    have h2g : pt idx.2.1 * x ^ αs < (u.2.1 : ℝ) :=
      (Nat.floor_lt (by have := hpt_ge idx.2.1; positivity)).mp (Finset.mem_Ioc.mp hu2).1
    have h2l : (u.2.1 : ℝ) ≤ pt (idx.2.1 + 1) * x ^ αs :=
      (Nat.le_floor_iff (by have := hpt_ge (idx.2.1 + 1); positivity)).mp (Finset.mem_Ioc.mp hu2).2
    have h3g : pt idx.2.2.1 * x ^ αs < (u.2.2.1 : ℝ) :=
      (Nat.floor_lt (by have := hpt_ge idx.2.2.1; positivity)).mp (Finset.mem_Ioc.mp hu3).1
    have h3l : (u.2.2.1 : ℝ) ≤ pt (idx.2.2.1 + 1) * x ^ αs :=
      (Nat.le_floor_iff (by have := hpt_ge (idx.2.2.1 + 1); positivity)).mp (Finset.mem_Ioc.mp hu3).2
    have h4g : pt idx.2.2.2 * x ^ αm < (u.2.2.2 : ℝ) :=
      (Nat.floor_lt (by have := hpt_ge idx.2.2.2; positivity)).mp (Finset.mem_Ioc.mp hu4).1
    have h4l : (u.2.2.2 : ℝ) ≤ pt (idx.2.2.2 + 1) * x ^ αm :=
      (Nat.le_floor_iff (by have := hpt_ge (idx.2.2.2 + 1); positivity)).mp (Finset.mem_Ioc.mp hu4).2
    constructor
    · dsimp [A]
      push_cast
      have p1 : 0 < pt idx.1 * x ^ αr := by have := hpt_ge idx.1; positivity
      have p2 : 0 < pt idx.2.1 * x ^ αs := by have := hpt_ge idx.2.1; positivity
      have p3 : 0 < pt idx.2.2.1 * x ^ αs := by have := hpt_ge idx.2.2.1; positivity
      have p4 : 0 < pt idx.2.2.2 * x ^ αm := by have := hpt_ge idx.2.2.2; positivity
      calc pt idx.1 * pt idx.2.1 * pt idx.2.2.1 * pt idx.2.2.2 * x ^ θ
          = pt idx.1 * pt idx.2.1 * pt idx.2.2.1 * pt idx.2.2.2 *
              (x ^ αr * x ^ αs * x ^ αs * x ^ αm) := by rw [hpow_θ]
        _ = (pt idx.1 * x ^ αr) * (pt idx.2.1 * x ^ αs) *
              (pt idx.2.2.1 * x ^ αs) * (pt idx.2.2.2 * x ^ αm) := by ring
        _ < (u.1 : ℝ) * (u.2.1 : ℝ) * (u.2.2.1 : ℝ) * (u.2.2.2 : ℝ) := by gcongr
    · dsimp [B]
      push_cast
      have p1 : 0 ≤ (u.1 : ℝ) := Nat.cast_nonneg _
      have p2 : 0 ≤ (u.2.1 : ℝ) := Nat.cast_nonneg _
      have p3 : 0 ≤ (u.2.2.1 : ℝ) := Nat.cast_nonneg _
      have p4 : 0 ≤ (u.2.2.2 : ℝ) := Nat.cast_nonneg _
      have q1 : 0 ≤ pt (idx.1 + 1) * x ^ αr := by have := hpt_ge (idx.1 + 1); positivity
      have q2 : 0 ≤ pt (idx.2.1 + 1) * x ^ αs := by have := hpt_ge (idx.2.1 + 1); positivity
      have q3 : 0 ≤ pt (idx.2.2.1 + 1) * x ^ αs := by have := hpt_ge (idx.2.2.1 + 1); positivity
      have q4 : 0 ≤ pt (idx.2.2.2 + 1) * x ^ αm := by have := hpt_ge (idx.2.2.2 + 1); positivity
      calc (u.1 : ℝ) * (u.2.1 : ℝ) * (u.2.2.1 : ℝ) * (u.2.2.2 : ℝ)
          ≤ (pt (idx.1 + 1) * x ^ αr) * (pt (idx.2.1 + 1) * x ^ αs) *
              (pt (idx.2.2.1 + 1) * x ^ αs) * (pt (idx.2.2.2 + 1) * x ^ αm) := by gcongr
        _ = pt (idx.1 + 1) * pt (idx.2.1 + 1) * pt (idx.2.2.1 + 1) * pt (idx.2.2.2 + 1) *
              (x ^ αr * x ^ αs * x ^ αs * x ^ αm) := by ring
        _ = pt (idx.1 + 1) * pt (idx.2.1 + 1) * pt (idx.2.2.1 + 1) * pt (idx.2.2.2 + 1) *
              x ^ θ := by rw [hpow_θ]
  have hsum_sub := Finset.sum_le_sum hsub_lb
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum_sub
  have hcard_idx : (idxSet.card : ℝ) = (K : ℝ) ^ 4 := by
    dsimp only [idxSet]
    rw [Finset.card_product, Finset.card_product, Finset.card_product, Finset.card_range]
    push_cast
    ring
  have hconst : ∑ _idx ∈ idxSet, (2 * η_sub * x) = 2 * ((K : ℝ) ^ 4) * η_sub * x := by
    rw [Finset.sum_const, nsmul_eq_mul, hcard_idx]
    ring
  rw [hconst] at hsum_sub
  have hpart_q : ∑ u ∈ Ir ×ˢ (Is ×ˢ (Is ×ˢ Im)),
        ((u.1 * u.2.1 * u.2.2.1 * u.2.2.2 : ℕ) : ℝ) /
          (Nat.totient (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) : ℝ) =
      ∑ idx ∈ idxSet, ∑ u ∈ fr idx.1 ×ˢ (fs idx.2.1 ×ˢ (fs idx.2.2.1 ×ˢ fm idx.2.2.2)),
        ((u.1 * u.2.1 * u.2.2.1 * u.2.2.2 : ℕ) : ℝ) /
          (Nat.totient (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) : ℝ) := by
    rw [hIr_eq, hIs_eq, hIm_eq]
    exact sum_box4_partition K fr fs fs fm hdr hds hds hdm _
  have hpart_v : ∑ u ∈ Ir ×ˢ (Is ×ˢ (Is ×ˢ Im)), ∑ n ∈ Im,
        ArithmeticFunction.vonMangoldt (u.1 * u.2.1 * u.2.2.1 * u.2.2.2 * n + 1) =
      ∑ idx ∈ idxSet, ∑ u ∈ fr idx.1 ×ˢ (fs idx.2.1 ×ˢ (fs idx.2.2.1 ×ˢ fm idx.2.2.2)),
        ∑ n ∈ Im, ArithmeticFunction.vonMangoldt (u.1 * u.2.1 * u.2.2.1 * u.2.2.2 * n + 1) := by
    rw [hIr_eq, hIs_eq, hIm_eq]
    exact sum_box4_partition K fr fs fs fm hdr hds hds hdm _
  rw [hpart_q, hpart_v]
  exact hsum_sub

/-- Lichtman Theorem 1.2 in fixed-endpoint von Mangoldt form on sub-boxes of `[1, 9/8]^4`. -/
def H1 : Prop :=
  ∀ θ : ℝ, 33 / 64 < θ → θ < 17 / 32 →
    ∀ (c_x a_r b_r a_s b_s a_t b_t a_m b_m : ℝ),
      1 ≤ c_x → c_x ≤ 2 →
      1 ≤ a_r → a_r < b_r → b_r ≤ 9 / 8 →
      1 ≤ a_s → a_s < b_s → b_s ≤ 9 / 8 →
      1 ≤ a_t → a_t < b_t → b_t ≤ 9 / 8 →
      1 ≤ a_m → a_m < b_m → b_m ≤ 9 / 8 →
      ∀ η : ℝ, 0 < η → ∀ᶠ x : ℝ in atTop,
        let Ir := Finset.Ioc ⌊a_r * x ^ (1 / 32 - (17 / 32 - θ) / 2)⌋₊
          ⌊b_r * x ^ (1 / 32 - (17 / 32 - θ) / 2)⌋₊
        let Is := Finset.Ioc ⌊a_s * x ^ (1 / 64 - 3 * (17 / 32 - θ) / 4)⌋₊
          ⌊b_s * x ^ (1 / 64 - 3 * (17 / 32 - θ) / 4)⌋₊
        let It := Finset.Ioc ⌊a_t * x ^ (1 / 64 - 3 * (17 / 32 - θ) / 4)⌋₊
          ⌊b_t * x ^ (1 / 64 - 3 * (17 / 32 - θ) / 4)⌋₊
        let Im := Finset.Ioc ⌊a_m * x ^ (1 - θ)⌋₊ ⌊b_m * x ^ (1 - θ)⌋₊
        let box := Ir ×ˢ (Is ×ˢ (It ×ˢ Im))
        let Y := ⌊c_x * x⌋₊
        |∑ u ∈ box,
          ((∑ n ∈ (Finset.Icc 1 Y).filter
              (fun n => n ≡ 1 [MOD (u.1 * u.2.1 * u.2.2.1 * u.2.2.2)]),
              ArithmeticFunction.vonMangoldt n) -
            (c_x * x) / (Nat.totient (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) : ℝ))| ≤ η * x

/-- Elementary prime-power error bound on `box5`: non-prime values of `r*s*t*m*n + 1` contribute
`o(x)` to the von Mangoldt sum. -/
def H2 : Prop :=
  ∀ θ : ℝ, 33 / 64 < θ → θ < 17 / 32 →
    ∀ η : ℝ, 0 < η → ∀ᶠ x : ℝ in atTop,
      let Ir := Finset.Ioc ⌊x ^ (1 / 32 - (17 / 32 - θ) / 2)⌋₊
        ⌊(9 / 8 : ℝ) * x ^ (1 / 32 - (17 / 32 - θ) / 2)⌋₊
      let Is := Finset.Ioc ⌊x ^ (1 / 64 - 3 * (17 / 32 - θ) / 4)⌋₊
        ⌊(9 / 8 : ℝ) * x ^ (1 / 64 - 3 * (17 / 32 - θ) / 4)⌋₊
      let Im := Finset.Ioc ⌊x ^ (1 - θ)⌋₊ ⌊(9 / 8 : ℝ) * x ^ (1 - θ)⌋₊
      let box5 := Ir ×ˢ (Is ×ˢ (Is ×ˢ (Im ×ˢ Im)))
      ∑ u ∈ box5.filter (fun u => ¬ (u.1 * u.2.1 * u.2.2.1 * u.2.2.2.1 * u.2.2.2.2 + 1).Prime),
        ArithmeticFunction.vonMangoldt (u.1 * u.2.1 * u.2.2.1 * u.2.2.2.1 * u.2.2.2.2 + 1) ≤ η * x

theorem main : H1 → H2 →
    OMA.R_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R1_H1_R1.H1 := by
  intro h1 h2 θ hθ1 hθ2 ε hε
  set ε' : ℝ := min ε (1 / 2)
  have hε'_pos : 0 < ε' := lt_min hε (by norm_num)
  have hε'_le_ε : ε' ≤ ε := min_le_left _ _
  have hε'_le_half : ε' ≤ 1 / 2 := min_le_right _ _
  set K : ℕ := max 16 (Nat.ceil (28 / ε'))
  have hK16 : 16 ≤ K := le_max_left _ _
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have h7K : 7 / (K : ℝ) ≤ ε' / 4 := by
    have hKceil : 28 / ε' ≤ (K : ℝ) :=
      le_trans (Nat.le_ceil (28 / ε')) (by exact_mod_cast le_max_right 16 (Nat.ceil (28 / ε')))
    rw [div_le_div_iff₀ hKpos (by norm_num)]
    have hmul := (div_le_iff₀ hε'_pos).mp hKceil
    linarith
  set pt : ℕ → ℝ := fun k => 1 + (k : ℝ) / (8 * (K : ℝ))
  have hpt_mono : ∀ k, pt k ≤ pt (k + 1) := fun k => by
    dsimp [pt]
    have : (k : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast Nat.le_succ k
    have hdiv : (k : ℝ) / (8 * (K : ℝ)) ≤ ((k + 1 : ℕ) : ℝ) / (8 * (K : ℝ)) :=
      div_le_div_of_nonneg_right this (by positivity)
    linarith
  have hpt_lt : ∀ k, pt k < pt (k + 1) := fun k => by
    dsimp [pt]
    have : (k : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self k
    have hdiv : (k : ℝ) / (8 * (K : ℝ)) < ((k + 1 : ℕ) : ℝ) / (8 * (K : ℝ)) :=
      div_lt_div_of_pos_right this (by positivity)
    linarith
  have hpt_ge : ∀ k, (1 : ℝ) ≤ pt k := fun k => by
    dsimp [pt]
    have : 0 ≤ (k : ℝ) / (8 * (K : ℝ)) := by positivity
    linarith
  have hpt_le : ∀ k, k ≤ K → pt k ≤ 9 / 8 := fun k hk => by
    dsimp [pt]
    have hk' : (k : ℝ) ≤ (K : ℝ) := by exact_mod_cast hk
    have hdiv : (k : ℝ) / (8 * (K : ℝ)) ≤ 1 / 8 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  have hpt0 : pt 0 = 1 := by dsimp [pt]; simp
  have hptK : pt K = 9 / 8 := by
    dsimp [pt]
    have hne : (K : ℝ) ≠ 0 := ne_of_gt hKpos
    field_simp
    ring
  set αr : ℝ := 1 / 32 - (17 / 32 - θ) / 2
  set αs : ℝ := 1 / 64 - 3 * (17 / 32 - θ) / 4
  set αm : ℝ := 1 - θ
  have hαr_pos : 0 < αr := by dsimp [αr]; linarith
  have hαs_pos : 0 < αs := by dsimp [αs]; linarith
  have hαm_pos : 0 < αm := by dsimp [αm]; linarith
  set η_sub : ℝ := ε' / (16 * ((K : ℝ) ^ 4) * (8 * 16 ^ 4 : ℝ))
  have hη_sub_pos : 0 < η_sub := by positivity
  set η_pp : ℝ := ε' / (8 * (8 * 16 ^ 4 : ℝ))
  have hη_pp_pos : 0 < η_pp := by positivity
  set idxSet := Finset.range K ×ˢ (Finset.range K ×ˢ (Finset.range K ×ˢ Finset.range K))
  have hsub_ev : ∀ idx ∈ idxSet, ∀ᶠ x : ℝ in atTop,
      let A := pt idx.1 * pt idx.2.1 * pt idx.2.2.1 * pt idx.2.2.2
      let B := pt (idx.1 + 1) * pt (idx.2.1 + 1) * pt (idx.2.2.1 + 1) * pt (idx.2.2.2 + 1)
      let c_lo := B + 1 / (8 * (K : ℝ))
      let c_hi := (9 / 8 : ℝ) * A
      let Ir_i := Finset.Ioc ⌊pt idx.1 * x ^ αr⌋₊ ⌊pt (idx.1 + 1) * x ^ αr⌋₊
      let Is_i := Finset.Ioc ⌊pt idx.2.1 * x ^ αs⌋₊ ⌊pt (idx.2.1 + 1) * x ^ αs⌋₊
      let It_i := Finset.Ioc ⌊pt idx.2.2.1 * x ^ αs⌋₊ ⌊pt (idx.2.2.1 + 1) * x ^ αs⌋₊
      let Im_i := Finset.Ioc ⌊pt idx.2.2.2 * x ^ αm⌋₊ ⌊pt (idx.2.2.2 + 1) * x ^ αm⌋₊
      let subbox := Ir_i ×ˢ (Is_i ×ˢ (It_i ×ˢ Im_i))
      |∑ u ∈ subbox,
        ((∑ n ∈ (Finset.Icc 1 ⌊c_hi * x⌋₊).filter
            (fun n => n ≡ 1 [MOD (u.1 * u.2.1 * u.2.2.1 * u.2.2.2)]),
            ArithmeticFunction.vonMangoldt n) -
          (c_hi * x) / (Nat.totient (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) : ℝ))| ≤ η_sub * x ∧
      |∑ u ∈ subbox,
        ((∑ n ∈ (Finset.Icc 1 ⌊c_lo * x⌋₊).filter
            (fun n => n ≡ 1 [MOD (u.1 * u.2.1 * u.2.2.1 * u.2.2.2)]),
            ArithmeticFunction.vonMangoldt n) -
          (c_lo * x) / (Nat.totient (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) : ℝ))| ≤ η_sub * x := by
    intro idx hidx
    have hir : idx.1 < K := Finset.mem_range.mp (Finset.mem_product.mp hidx).1
    have his : idx.2.1 < K :=
      Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_product.mp hidx).2).1
    have hit : idx.2.2.1 < K :=
      Finset.mem_range.mp
        (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_product.mp hidx).2).2).1
    have him : idx.2.2.2 < K :=
      Finset.mem_range.mp
        (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_product.mp hidx).2).2).2
    have hrat := subbox_ratio_bounds K hK16 idx.1 idx.2.1 idx.2.2.1 idx.2.2.2 hir his hit him
    obtain ⟨hclo1, hclochi, hchi2, hclo2, _⟩ := hrat
    have hchi1 : 1 ≤ (9 / 8 : ℝ) * (pt idx.1 * pt idx.2.1 * pt idx.2.2.1 * pt idx.2.2.2) :=
      le_trans hclo1 hclochi
    have hev_hi := h1 θ hθ1 hθ2
      ((9 / 8 : ℝ) * (pt idx.1 * pt idx.2.1 * pt idx.2.2.1 * pt idx.2.2.2))
      (pt idx.1) (pt (idx.1 + 1)) (pt idx.2.1) (pt (idx.2.1 + 1))
      (pt idx.2.2.1) (pt (idx.2.2.1 + 1)) (pt idx.2.2.2) (pt (idx.2.2.2 + 1))
      hchi1 hchi2
      (hpt_ge idx.1) (hpt_lt idx.1) (hpt_le (idx.1 + 1) (by omega))
      (hpt_ge idx.2.1) (hpt_lt idx.2.1) (hpt_le (idx.2.1 + 1) (by omega))
      (hpt_ge idx.2.2.1) (hpt_lt idx.2.2.1) (hpt_le (idx.2.2.1 + 1) (by omega))
      (hpt_ge idx.2.2.2) (hpt_lt idx.2.2.2) (hpt_le (idx.2.2.2 + 1) (by omega))
      η_sub hη_sub_pos
    have hev_lo := h1 θ hθ1 hθ2
      (pt (idx.1 + 1) * pt (idx.2.1 + 1) * pt (idx.2.2.1 + 1) * pt (idx.2.2.2 + 1) +
        1 / (8 * (K : ℝ)))
      (pt idx.1) (pt (idx.1 + 1)) (pt idx.2.1) (pt (idx.2.1 + 1))
      (pt idx.2.2.1) (pt (idx.2.2.1 + 1)) (pt idx.2.2.2) (pt (idx.2.2.2 + 1))
      hclo1 hclo2
      (hpt_ge idx.1) (hpt_lt idx.1) (hpt_le (idx.1 + 1) (by omega))
      (hpt_ge idx.2.1) (hpt_lt idx.2.1) (hpt_le (idx.2.1 + 1) (by omega))
      (hpt_ge idx.2.2.1) (hpt_lt idx.2.2.1) (hpt_le (idx.2.2.1 + 1) (by omega))
      (hpt_ge idx.2.2.2) (hpt_lt idx.2.2.2) (hpt_le (idx.2.2.2 + 1) (by omega))
      η_sub hη_sub_pos
    filter_upwards [hev_hi, hev_lo] with x hhi hlo
    exact ⟨hhi, hlo⟩
  have hall_ev := eventually_all_finset idxSet _ hsub_ev
  have hlog_ev : ∀ᶠ x : ℝ in atTop, Real.log (2 * x) ≤ (1 + ε' / 2) * Real.log x := by
    filter_upwards [eventually_ge_atTop (Real.exp (2 * Real.log 2 / ε')),
      eventually_gt_atTop (1 : ℝ)] with x hx hx1
    have hx0 : 0 < x := by linarith
    have hlogx : 2 * Real.log 2 / ε' ≤ Real.log x := by
      have := Real.log_le_log (Real.exp_pos _) hx
      rwa [Real.log_exp] at this
    rw [Real.log_mul (by norm_num) (ne_of_gt hx0)]
    have hmul := (div_le_iff₀ hε'_pos).mp hlogx
    linarith
  filter_upwards [hall_ev, h2 θ hθ1 hθ2 η_pp hη_pp_pos, hlog_ev,
    (tendsto_rpow_atTop hαr_pos).eventually_ge_atTop (16 : ℝ),
    (tendsto_rpow_atTop hαs_pos).eventually_ge_atTop (16 : ℝ),
    (tendsto_rpow_atTop hαm_pos).eventually_ge_atTop (16 : ℝ),
    eventually_ge_atTop (max (64 : ℝ) (8 * (K : ℝ)))] with
    x hsub_all hpp hlog2x hxr hxs hxm hxbig
  have hx64 : 64 ≤ x := le_trans (le_max_left _ _) hxbig
  have hx8K : 8 * (K : ℝ) ≤ x := le_trans (le_max_right _ _) hxbig
  have hx0 : 0 < x := by linarith
  have hx1 : 1 < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos hx1
  have hpow_θ : x ^ αr * x ^ αs * x ^ αs * x ^ αm = x ^ θ := by
    rw [← Real.rpow_add hx0, ← Real.rpow_add hx0, ← Real.rpow_add hx0]
    have : αr + αs + αs + αm = θ := by dsimp [αr, αs, αm]; ring
    rw [this]
  have hpow_1 : x ^ θ * x ^ (1 - θ) = x := by
    rw [← Real.rpow_add hx0]
    have : θ + (1 - θ) = 1 := by ring
    rw [this, Real.rpow_one]
  set Ir := Finset.Ioc ⌊x ^ αr⌋₊ ⌊(9 / 8 : ℝ) * x ^ αr⌋₊
  set Is := Finset.Ioc ⌊x ^ αs⌋₊ ⌊(9 / 8 : ℝ) * x ^ αs⌋₊
  set Im := Finset.Ioc ⌊x ^ αm⌋₊ ⌊(9 / 8 : ℝ) * x ^ αm⌋₊
  set box4 := Ir ×ˢ (Is ×ˢ (Is ×ˢ Im))
  set box5 := Ir ×ˢ (Is ×ˢ (Is ×ˢ (Im ×ˢ Im)))
  let fr : ℕ → Finset ℕ := fun i => Finset.Ioc ⌊pt i * x ^ αr⌋₊ ⌊pt (i + 1) * x ^ αr⌋₊
  let fs : ℕ → Finset ℕ := fun i => Finset.Ioc ⌊pt i * x ^ αs⌋₊ ⌊pt (i + 1) * x ^ αs⌋₊
  let fm : ℕ → Finset ℕ := fun i => Finset.Ioc ⌊pt i * x ^ αm⌋₊ ⌊pt (i + 1) * x ^ αm⌋₊
  have hIr_eq : Ir = (Finset.range K).biUnion fr := by
    have h := biUnion_range_Ioc (fun k => ⌊pt k * x ^ αr⌋₊)
      (fun k => Nat.floor_mono (mul_le_mul_of_nonneg_right (hpt_mono k) (by positivity))) K
    simpa only [hpt0, one_mul, hptK] using h
  have hIs_eq : Is = (Finset.range K).biUnion fs := by
    have h := biUnion_range_Ioc (fun k => ⌊pt k * x ^ αs⌋₊)
      (fun k => Nat.floor_mono (mul_le_mul_of_nonneg_right (hpt_mono k) (by positivity))) K
    simpa only [hpt0, one_mul, hptK] using h
  have hIm_eq : Im = (Finset.range K).biUnion fm := by
    have h := biUnion_range_Ioc (fun k => ⌊pt k * x ^ αm⌋₊)
      (fun k => Nat.floor_mono (mul_le_mul_of_nonneg_right (hpt_mono k) (by positivity))) K
    simpa only [hpt0, one_mul, hptK] using h
  have hdr := pairwiseDisjoint_range_Ioc (fun k => ⌊pt k * x ^ αr⌋₊)
    (fun k => Nat.floor_mono (mul_le_mul_of_nonneg_right (hpt_mono k) (by positivity))) K
  have hds := pairwiseDisjoint_range_Ioc (fun k => ⌊pt k * x ^ αs⌋₊)
    (fun k => Nat.floor_mono (mul_le_mul_of_nonneg_right (hpt_mono k) (by positivity))) K
  have hdm := pairwiseDisjoint_range_Ioc (fun k => ⌊pt k * x ^ αm⌋₊)
    (fun k => Nat.floor_mono (mul_le_mul_of_nonneg_right (hpt_mono k) (by positivity))) K
  have hsum_all_lb := box4_vonMangoldt_lb x θ αr αs αm η_sub K pt Ir Is Im fr fs fm
    hx0 hx8K hK16 hKpos (by linarith) hpow_θ hpow_1 rfl hpt_ge hIr_eq hIs_eq hIm_eq rfl
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hdr hds hdm hsub_all
  have hcard_lb := box4_card_lb x θ αr αs αm Ir Is Im hx0 hpow_θ
    (ioc_card_ge (x ^ αr) hxr) (ioc_card_ge (x ^ αs) hxs) (ioc_card_ge (x ^ αm) hxm)
  have hcoeff : 2 * ((K : ℝ) ^ 4) * η_sub + η_pp = (ε' / 4) / (8 * 16 ^ 4 : ℝ) := by
    dsimp [η_sub, η_pp]
    have hK4ne : (K : ℝ) ^ 4 ≠ 0 := ne_of_gt (by positivity)
    field_simp
    ring
  refine main_finish x θ ε ε' η_sub η_pp K Ir Is Im hx64 hε'_pos hε'_le_ε hε'_le_half h7K
    hlog2x hpow_1 hcard_lb ?_ ?_ ?_ ?_ hcoeff hsum_all_lb hpp
  · intro r hr
    have h : (0 : ℝ) < (r : ℝ) := lt_trans (by positivity)
      ((Nat.floor_lt (by positivity)).mp (Finset.mem_Ioc.mp hr).1)
    exact_mod_cast h
  · intro s hs
    have h : (0 : ℝ) < (s : ℝ) := lt_trans (by positivity)
      ((Nat.floor_lt (by positivity)).mp (Finset.mem_Ioc.mp hs).1)
    exact_mod_cast h
  · intro m hm
    have h : (0 : ℝ) < (m : ℝ) := lt_trans (by positivity)
      ((Nat.floor_lt (by positivity)).mp (Finset.mem_Ioc.mp hm).1)
    exact_mod_cast h
  · intro u hubox
    have hu1 : u.1 ∈ Ir := (Finset.mem_product.mp hubox).1
    have hu2 : u.2.1 ∈ Is := (Finset.mem_product.mp (Finset.mem_product.mp hubox).2).1
    have hu3 : u.2.2.1 ∈ Is :=
      (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_product.mp hubox).2).2).1
    have hu4 : u.2.2.2.1 ∈ Im :=
      (Finset.mem_product.mp
        (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_product.mp hubox).2).2).2).1
    have hu5 : u.2.2.2.2 ∈ Im :=
      (Finset.mem_product.mp
        (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_product.mp hubox).2).2).2).2
    have h1l : (u.1 : ℝ) ≤ (9 / 8 : ℝ) * x ^ αr :=
      (Nat.le_floor_iff (by positivity)).mp (Finset.mem_Ioc.mp hu1).2
    have h2l : (u.2.1 : ℝ) ≤ (9 / 8 : ℝ) * x ^ αs :=
      (Nat.le_floor_iff (by positivity)).mp (Finset.mem_Ioc.mp hu2).2
    have h3l : (u.2.2.1 : ℝ) ≤ (9 / 8 : ℝ) * x ^ αs :=
      (Nat.le_floor_iff (by positivity)).mp (Finset.mem_Ioc.mp hu3).2
    have h4l : (u.2.2.2.1 : ℝ) ≤ (9 / 8 : ℝ) * x ^ αm :=
      (Nat.le_floor_iff (by positivity)).mp (Finset.mem_Ioc.mp hu4).2
    have h5l : (u.2.2.2.2 : ℝ) ≤ (9 / 8 : ℝ) * x ^ αm :=
      (Nat.le_floor_iff (by positivity)).mp (Finset.mem_Ioc.mp hu5).2
    push_cast
    have p1 : 0 ≤ (u.1 : ℝ) := Nat.cast_nonneg _
    have p2 : 0 ≤ (u.2.1 : ℝ) := Nat.cast_nonneg _
    have p3 : 0 ≤ (u.2.2.1 : ℝ) := Nat.cast_nonneg _
    have p4 : 0 ≤ (u.2.2.2.1 : ℝ) := Nat.cast_nonneg _
    have p5 : 0 ≤ (u.2.2.2.2 : ℝ) := Nat.cast_nonneg _
    have hprod_le : (u.1 : ℝ) * u.2.1 * u.2.2.1 * u.2.2.2.1 * u.2.2.2.2 ≤ (9 / 8 : ℝ) ^ 5 * x := by
      calc (u.1 : ℝ) * u.2.1 * u.2.2.1 * u.2.2.2.1 * u.2.2.2.2
          ≤ ((9 / 8 : ℝ) * x ^ αr) * ((9 / 8 : ℝ) * x ^ αs) * ((9 / 8 : ℝ) * x ^ αs) *
              ((9 / 8 : ℝ) * x ^ αm) * ((9 / 8 : ℝ) * x ^ αm) := by gcongr
        _ = (9 / 8 : ℝ) ^ 5 * ((x ^ αr * x ^ αs * x ^ αs * x ^ αm) * x ^ αm) := by ring
        _ = (9 / 8 : ℝ) ^ 5 * x := by rw [hpow_θ, hpow_1]
    have h985 : (9 / 8 : ℝ) ^ 5 < 1.81 := by norm_num
    nlinarith

end OMA.R_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R1_H1_R1_H1_R1
