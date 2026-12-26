import OMAStatements.S_mo_512617
open ENNReal renaming ofReal → 𝒢,toReal_mono → 𝒶,inv_mul_cancel → 𝓐,ofReal_mul → 𝓛,ofReal_le_ofReal → 𝓣,ofReal_ne_top → 𝓫,ofReal_ofNat → 𝓬,toReal_sum → 𝓲,toReal_add → 𝓳,toReal_ofReal → 𝔉,sum_ne_top → 𝔔,add_ne_top → 𝔖,toReal_pow → 𝔬,toReal_one → 𝔭,pow_ne_top → 𝔮,ofReal_toReal → 𝔯,ofReal_pow → 𝔰,ofReal_pos → 𝔱,ofReal_natCast → 𝔲,ofReal_inv_of_pos → 𝔳,inv_pow → 𝔴,continuous_ofReal → 𝔵
open Filter.Eventually renaming of_forall → 𝓑
open Finset renaming sum_congr → 𝒥,disjoint_left → 𝒦,mem_powersetCard → 𝒩,mem_filter → 𝒪,univ → 𝒬,mem_sdiff → 𝒯,mem_of_mem_erase → 𝒰,mem_inter → 𝒱,sum_const → 𝒳,filter_mem_eq_inter → 𝒴,sum_union → 𝒸,mul_sum → 𝒹,subset_univ → 𝒻,sum_le_sum → 𝒽,sum_filter → 𝒾,sdiff_eq_empty_iff_subset → 𝒿,not_nonempty_iff_eq_empty → 𝓀,card_powersetCard → 𝓁,sum_coe_sort → 𝓃,mem_map → 𝓅,mem_union → 𝓆,card_univ → 𝓇,eq_of_subset_of_card_le → 𝓈,sum_add_distrib → 𝓉,ne_of_mem_erase → 𝓊,range → 𝓌,sum_boole → 𝓍,inter_subset_right → 𝓎,subset_union_left → 𝓏,measurable_sum → 𝓖,mem_compl → 𝓗,mem_univ → 𝓘,card_map → 𝓙,univ_inter → 𝓠,sum_sub_distrib → 𝓨,card_bij → 𝓪,sum_insert → 𝓴,card_inter_add_card_sdiff → 𝓵,inter_union_distrib_left → 𝓷,sum_apply → 𝓸,card_union_of_disjoint → 𝓻,sum_comm → 𝓼,sum_mul → 𝓿,subset_union_right → 𝔀,card_eq_sum_ones → 𝔂,sum_neg_distrib → 𝔇,mem_union_right → 𝔈,mem_union_left → 𝔍,map_injective → 𝔏,add_sum_erase → 𝔐,induction_on → 𝔓,mem_product → 𝔚,inter_comm → 𝔛,mem_erase → 𝔟,sum_le_sum_of_subset_of_nonneg → 𝔶,sum_ite → 𝔷,sum_filter_add_sum_filter_not → 𝔸,sum_fiberwise_of_maps_to → 𝔹,sum_eq_single → 𝔾,sum_div → 𝕀,subset_sdiff → 𝕁,product_eq_sprod → 𝕂,prod_congr → 𝕃,mem_range → 𝕄,mem_biUnion → 𝕆,measurableSet_biUnion → 𝕊,card_sdiff_of_subset → 𝕌,card_filter_le → 𝕍,card_filter → 𝕎,card_biUnion → 𝕏,abs_sum_le_sum_abs → 𝕐
open Fintype renaming card_fin → 𝓂,equivFinOfCardEq → 𝓢,card_coe → 𝓶,sum_unique → 𝔩,sum_prod_type → 𝔪,sum_bool → 𝔫
open Function renaming comp_apply → 𝓭,onFun → 𝔞
open MeasureTheory renaming integral_Icc_eq_integral_Ioc → 𝓜,measure_preimage_add_right → 𝓥
open Nat renaming choose → 𝒜,cast_nonneg → 𝓋,exists_eq_succ_of_ne_zero → 𝓚,add_one_mul_choose_eq → 𝓦,mul_le_mul_right → 𝓰,lt_floor_add_one → 𝓱,succ_pos → 𝓹,floor_le → 𝓺,choose_pos → 𝔁,le_of_mul_le_mul_left → 𝔄,eq_of_mul_eq_mul_left → 𝔅,mul_le_mul_left → 𝔜,cast_one → 𝔦
open Real renaming sqrt → 𝒞,sqrt_nonneg → 𝓧,volume_preimage_mul_left → 𝓽,volume_Icc → 𝓾,sqrt_pos → 𝔃,sq_sqrt → 𝔎,sqrt_lt_sqrt → 𝔡,sqrt_le_sqrt → 𝔢,norm_eq_abs → 𝔣,volume_Ioo → 𝕒,sqrt_sq → 𝕓,sqrt_one → 𝕔,sqrt_mul → 𝕕
open Set renaming mem_ofPred_eq → 𝒲,mem_preimage → 𝒵,mem_inter_iff → 𝒷,mem_Icc → 𝓒,univ → 𝓓,disjoint_left → 𝓔,mem_setOf_eq → 𝓩,mem_Ioo → 𝓮,mem_Ico → 𝓯,mem_union → 𝔊,mem_univ → 𝔑,inter_subset_right → 𝔒,subset_union_left → 𝔗,mem_singleton_iff → 𝔘,inter_subset_left → 𝔙,mem_iUnion → 𝔤,mem_prod → 𝔥,mem_Ioc → 𝔧,uIcc → 𝔨


open MeasureTheory
open scoped ENNReal BigOperators

namespace OMA.S_mo_512617

section Helpers

/-- Elementary upper bound on the central binomial coefficient:
`(2k + 1) * C(2k, k)^2 ≤ (2^(2k))^2`. -/
private lemma choose_even_sq_le : ∀ k : ℕ, (2 * k + 1) * (𝒜          (2 * k) k) ^ 2 ≤ (2 ^ (2 * k)) ^ 2
  | 0 => by norm_num
  | k + 1 => by
    have ih := choose_even_sq_le k
    have h1 : (2 * k + 2) * 𝒜          (2 * k + 1) k =
        𝒜          (2 * k + 2) (k + 1) * (k + 1) := by
      simpa [add_assoc] using 𝓦                         (2 * k + 1) k
    have h2 : (2 * k + 1) * 𝒜          (2 * k) k =
        𝒜          (2 * k + 1) (k + 1) * (k + 1) := by
      exact 𝓦                         (2 * k) k
    have h3 : 𝒜          (2 * k + 1) (k + 1) = 𝒜          (2 * k + 1) k := by
      have := (Nat.choose_symm (show k + 1 ≤ 2 * k + 1 by omega)).symm
      simpa [show 2 * k + 1 - (k + 1) = k by omega] using this
    have h4 : 𝒜          (2 * k + 2) (k + 1) = 2 * 𝒜          (2 * k + 1) k := by
      have : (k + 1) * 𝒜          (2 * k + 2) (k + 1) =
          (k + 1) * (2 * 𝒜          (2 * k + 1) k) := by linarith
      exact 𝔅                         (𝓹            k) this
    have hrec : (k + 1) * 𝒜          (2 * k + 2) (k + 1) =
        2 * (2 * k + 1) * 𝒜          (2 * k) k := by
      calc (k + 1) * 𝒜          (2 * k + 2) (k + 1)
          = 2 * (𝒜          (2 * k + 1) k * (k + 1)) := by rw [h4]; ring
        _ = 2 * (𝒜          (2 * k + 1) (k + 1) * (k + 1)) := by rw [← h3]
        _ = 2 * ((2 * k + 1) * 𝒜          (2 * k) k) := by rw [← h2]
        _ = 2 * (2 * k + 1) * 𝒜          (2 * k) k := by ring
    have hpow : (2 ^ (2 * (k + 1))) ^ 2 = 16 * (2 ^ (2 * k)) ^ 2 := by
      rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]
      ring
    have hmul : (k + 1) ^ 2 * ((2 * (k + 1) + 1) * (𝒜          (2 * (k + 1)) (k + 1)) ^ 2) ≤
        (k + 1) ^ 2 * (2 ^ (2 * (k + 1))) ^ 2 := by
      have hLHS : (k + 1) ^ 2 * ((2 * (k + 1) + 1) * (𝒜          (2 * (k + 1)) (k + 1)) ^ 2) =
          4 * (2 * k + 3) * (2 * k + 1) * ((2 * k + 1) * (𝒜          (2 * k) k) ^ 2) := by
        have : ((k + 1) * 𝒜          (2 * k + 2) (k + 1)) ^ 2 =
            (2 * (2 * k + 1) * 𝒜          (2 * k) k) ^ 2 := by rw [hrec]
        have hstep : (k + 1) ^ 2 * (𝒜          (2 * k + 2) (k + 1)) ^ 2 =
            4 * (2 * k + 1) ^ 2 * (𝒜          (2 * k) k) ^ 2 := by
          linarith [show ((k + 1) * 𝒜          (2 * k + 2) (k + 1)) ^ 2 =
            (k + 1) ^ 2 * (𝒜          (2 * k + 2) (k + 1)) ^ 2 by ring,
            show (2 * (2 * k + 1) * 𝒜          (2 * k) k) ^ 2 =
            4 * (2 * k + 1) ^ 2 * (𝒜          (2 * k) k) ^ 2 by ring]
        calc (k + 1) ^ 2 * ((2 * (k + 1) + 1) * (𝒜          (2 * (k + 1)) (k + 1)) ^ 2)
            = (2 * k + 3) * ((k + 1) ^ 2 * (𝒜          (2 * k + 2) (k + 1)) ^ 2) := by
              rw [show 2 * (k + 1) = 2 * k + 2 by omega]; ring
          _ = (2 * k + 3) * (4 * (2 * k + 1) ^ 2 * (𝒜          (2 * k) k) ^ 2) := by rw [hstep]
          _ = 4 * (2 * k + 3) * (2 * k + 1) * ((2 * k + 1) * (𝒜          (2 * k) k) ^ 2) := by ring
      rw [hLHS, hpow]
      have h1' : 4 * (2 * k + 3) * (2 * k + 1) * ((2 * k + 1) * (𝒜          (2 * k) k) ^ 2) ≤
          4 * (2 * k + 3) * (2 * k + 1) * (2 ^ (2 * k)) ^ 2 :=
        𝔜                   _ ih
      have h2' : 4 * (2 * k + 3) * (2 * k + 1) ≤ (k + 1) ^ 2 * 16 := by nlinarith
      calc 4 * (2 * k + 3) * (2 * k + 1) * ((2 * k + 1) * (𝒜          (2 * k) k) ^ 2)
          ≤ 4 * (2 * k + 3) * (2 * k + 1) * (2 ^ (2 * k)) ^ 2 := h1'
        _ ≤ ((k + 1) ^ 2 * 16) * (2 ^ (2 * k)) ^ 2 := 𝓰                    _ h2'
        _ = (k + 1) ^ 2 * (16 * (2 ^ (2 * k)) ^ 2) := by ring
    exact 𝔄                         hmul (by positivity)

private lemma choose_div_two_pow_le_inv_sqrt (n m : ℕ) (hn : 1 ≤ n) :
    (𝒜          n m : ℝ) / (2 : ℝ) ^ n ≤ 1 / 𝒞         n := by
  have hmid : 𝒜          n m ≤ 𝒜          n (n / 2) := Nat.choose_le_middle m n
  have hnat : n * (𝒜          n (n / 2)) ^ 2 ≤ (2 ^ n) ^ 2 := by
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [show k + k = 2 * k by omega, show (2 * k) / 2 = k by omega]
      calc 2 * k * (𝒜          (2 * k) k) ^ 2
          ≤ (2 * k + 1) * (𝒜          (2 * k) k) ^ 2 := 𝓰                    _ (by omega)
        _ ≤ (2 ^ (2 * k)) ^ 2 := choose_even_sq_le k
    · rw [show (2 * k + 1) / 2 = k by omega]
      have h1 : (2 * k + 2) * 𝒜          (2 * k + 1) k =
          𝒜          (2 * k + 2) (k + 1) * (k + 1) := by
        simpa [add_assoc] using 𝓦                         (2 * k + 1) k
      have h4 : 𝒜          (2 * k + 2) (k + 1) = 2 * 𝒜          (2 * k + 1) k := by
        have : (k + 1) * 𝒜          (2 * k + 2) (k + 1) =
            (k + 1) * (2 * 𝒜          (2 * k + 1) k) := by linarith
        exact 𝔅                         (𝓹            k) this
      have hev := choose_even_sq_le (k + 1)
      rw [show 2 * (k + 1) = 2 * k + 2 by omega] at hev
      rw [h4] at hev
      have hpow : (2 ^ (2 * k + 2)) ^ 2 = 4 * (2 ^ (2 * k + 1)) ^ 2 := by
        rw [show 2 * k + 2 = (2 * k + 1) + 1 by omega, pow_succ]
        ring
      rw [hpow] at hev
      have : 4 * ((2 * k + 1) * (𝒜          (2 * k + 1) k) ^ 2) ≤
          4 * (2 ^ (2 * k + 1)) ^ 2 := by
        calc 4 * ((2 * k + 1) * (𝒜          (2 * k + 1) k) ^ 2)
            = (2 * k + 1) * (2 * 𝒜          (2 * k + 1) k) ^ 2 := by ring
          _ ≤ (2 * k + 2 + 1) * (2 * 𝒜          (2 * k + 1) k) ^ 2 :=
              𝓰                    _ (by omega)
          _ ≤ 4 * (2 ^ (2 * k + 1)) ^ 2 := hev
      exact 𝔄                         this (by norm_num)
  have hnat' : n * (𝒜          n m) ^ 2 ≤ (2 ^ n) ^ 2 :=
    (𝔜                   n (Nat.pow_le_pow_left hmid 2)).trans hnat
  have hreal : (n : ℝ) * (𝒜          n m : ℝ) ^ 2 ≤ ((2 : ℝ) ^ n) ^ 2 := by exact_mod_cast hnat'
  have hsq : (𝒞         n * (𝒜          n m : ℝ)) ^ 2 ≤ ((2 : ℝ) ^ n) ^ 2 := by
    rw [mul_pow, 𝔎            (𝓋               n)]
    exact hreal
  have hle : 𝒞         n * (𝒜          n m : ℝ) ≤ (2 : ℝ) ^ n := by
    nlinarith [𝓧                n, 𝓋               (α := ℝ) (𝒜          n m),
      pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) n]
  have hsqrt_pos : 0 < 𝒞         n := 𝔃.mpr             (by exact_mod_cast hn)
  rw [div_le_div_iff₀ (by positivity) hsqrt_pos]
  linarith

/-- Uniform probability measure on `[0, 1]`. -/
private noncomputable def μ01 : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)

private instance : IsProbabilityMeasure μ01 := by
  constructor
  simp [μ01, 𝓾              ]

/-- Product uniform probability measure on `[0, 1]^ι`. -/
private noncomputable def μCube (ι : Type*) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi (fun _ : ι => μ01)

private instance (ι : Type*) [Fintype ι] : IsProbabilityMeasure (μCube ι) := by
  unfold μCube
  infer_instance

private lemma volume_restrict_Icc_eq_μCube (k : ℕ) :
    (volume : Measure (Fin k → ℝ)).restrict (Set.Icc (0 : Fin k → ℝ) 1) = μCube (Fin k) := by
  have hIcc : Set.Icc (0 : Fin k → ℝ) 1 = 𝓓.pi        (fun _ : Fin k => Set.Icc (0 : ℝ) 1) := by
    ext x
    simp [𝓒          , Pi.le_def]
  rw [hIcc]
  change (Measure.pi fun _ : Fin k => (volume : Measure ℝ)).restrict
    (𝓓.pi        fun _ => Set.Icc (0 : ℝ) 1) = Measure.pi fun _ => μ01
  rw [Measure.restrict_pi_pi]
  rfl

/-- Dyadic decomposition of `μ01` into two halves. -/
private lemma μ01_eq_dyadic :
    μ01 = (1 / 2 : ℝ≥0∞) • μ01.map (fun v : ℝ => v / 2) +
      (1 / 2 : ℝ≥0∞) • μ01.map (fun v : ℝ => (v + 1) / 2) := by
  ext s hs
  simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul,
    Measure.map_apply (by fun_prop : Measurable fun v : ℝ => v / 2) hs,
    Measure.map_apply (by fun_prop : Measurable fun v : ℝ => (v + 1) / 2) hs,
    μ01, Measure.restrict_apply hs,
    Measure.restrict_apply ((by fun_prop : Measurable fun v : ℝ => v / 2) hs),
    Measure.restrict_apply ((by fun_prop : Measurable fun v : ℝ => (v + 1) / 2) hs)]
  have hsplit : s ∩ Set.Icc (0 : ℝ) 1 =
      (s ∩ Set.Icc (0 : ℝ) (1 / 2)) ∪ (s ∩ Set.Ioc (1 / 2 : ℝ) 1) := by
    ext x
    simp only [𝒷                , 𝓒          , 𝔧          , 𝔊            ]
    constructor
    · rintro ⟨hx, h0, h1⟩
      by_cases h : x ≤ 1 / 2
      · exact Or.inl ⟨hx, h0, h⟩
      · exact Or.inr ⟨hx, not_le.mp h, h1⟩
    · rintro (⟨hx, h0, h1⟩ | ⟨hx, h0, h1⟩) <;> exact ⟨hx, by linarith, by linarith⟩
  have hdisj : Disjoint (s ∩ Set.Icc (0 : ℝ) (1 / 2)) (s ∩ Set.Ioc (1 / 2 : ℝ) 1) := by
    rw [𝓔                ]
    intro x hx1 hx2
    linarith [hx1.2.2, hx2.2.1]
  have hmeas2 : MeasurableSet (s ∩ Set.Ioc (1 / 2 : ℝ) 1) := hs.inter measurableSet_Ioc
  rw [hsplit, measure_union hdisj hmeas2]
  have hleft : (1 / 2 : ℝ≥0∞) * volume ((fun v : ℝ => v / 2) ⁻¹' s ∩ Set.Icc 0 1) =
      volume (s ∩ Set.Icc (0 : ℝ) (1 / 2)) := by
    have hpre : (fun v : ℝ => v / 2) ⁻¹' s ∩ Set.Icc (0 : ℝ) 1 =
        (fun x : ℝ => (1 / 2 : ℝ) * x) ⁻¹' (s ∩ Set.Icc (0 : ℝ) (1 / 2)) := by
      ext v
      simp only [𝒷                , 𝒵               , 𝓒          ]
      constructor
      · rintro ⟨hv, h0, h1⟩
        exact ⟨by simpa [div_eq_inv_mul] using hv, by linarith, by linarith⟩
      · rintro ⟨hv, h0, h1⟩
        exact ⟨by simpa [div_eq_inv_mul] using hv, by linarith, by linarith⟩
    rw [hpre, 𝓽                             (by norm_num : (1 / 2 : ℝ) ≠ 0)]
    have h2 : (1 / 2 : ℝ≥0∞) * 𝒢              |(1 / 2 : ℝ)⁻¹| = 1 := by
      rw [show |(1 / 2 : ℝ)⁻¹| = 2 by norm_num, 𝓬                   , one_div,
        𝓐                      (by norm_num) (by norm_num)]
    rw [← mul_assoc, h2, one_mul]
  have hright : (1 / 2 : ℝ≥0∞) * volume ((fun v : ℝ => (v + 1) / 2) ⁻¹' s ∩ Set.Icc 0 1) =
      volume (s ∩ Set.Ioc (1 / 2 : ℝ) 1) := by
    have hpre : (fun v : ℝ => (v + 1) / 2) ⁻¹' s ∩ Set.Icc (0 : ℝ) 1 =
        (fun v : ℝ => v + 1) ⁻¹' ((fun x : ℝ => (1 / 2 : ℝ) * x) ⁻¹' (s ∩ Set.Icc (1 / 2 : ℝ) 1)) := by
      ext v
      simp only [𝒷                , 𝒵               , 𝓒          ]
      constructor
      · rintro ⟨hv, h0, h1⟩
        exact ⟨by simpa [div_eq_inv_mul] using hv, by linarith, by linarith⟩
      · rintro ⟨hv, h0, h1⟩
        exact ⟨by simpa [div_eq_inv_mul] using hv, by linarith, by linarith⟩
    rw [hpre, 𝓥                                       ,
      𝓽                             (by norm_num : (1 / 2 : ℝ) ≠ 0)]
    have h2 : (1 / 2 : ℝ≥0∞) * 𝒢              |(1 / 2 : ℝ)⁻¹| = 1 := by
      rw [show |(1 / 2 : ℝ)⁻¹| = 2 by norm_num, 𝓬                   , one_div,
        𝓐                      (by norm_num) (by norm_num)]
    rw [← mul_assoc, h2, one_mul]
    have hdiff : s ∩ Set.Icc (1 / 2 : ℝ) 1 = (s ∩ Set.Ioc (1 / 2 : ℝ) 1) ∪ (s ∩ {1 / 2}) := by
      ext x
      simp only [𝒷                , 𝓒          , 𝔧          , 𝔊            , 𝔘                    ]
      constructor
      · rintro ⟨hx, h0, h1⟩
        rcases eq_or_lt_of_le h0 with rfl | hlt
        · exact Or.inr ⟨hx, rfl⟩
        · exact Or.inl ⟨hx, hlt, h1⟩
      · rintro (⟨hx, h0, h1⟩ | ⟨hx, rfl⟩)
        · exact ⟨hx, h0.le, h1⟩
        · exact ⟨hx, le_rfl, by norm_num⟩
    rw [hdiff]
    have hnull : volume (s ∩ {1 / 2}) = 0 :=
      measure_mono_null 𝔒                      (by simp)
    exact le_antisymm ((measure_union_le _ _).trans (by rw [hnull, add_zero]))
      (measure_mono 𝔗                    )
  rw [hleft, hright]

private noncomputable def dyadicMap {n : ℕ} (b : Fin n → Bool) (v : Fin n → ℝ) : Fin n → ℝ :=
  fun i => (v i + if b i then 1 else 0) / 2

private lemma measurable_dyadicMap {n : ℕ} (b : Fin n → Bool) : Measurable (dyadicMap b) := by
  unfold dyadicMap
  fun_prop

private lemma sfinite_finsetSum {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (ν : ι → Measure α) [∀ i, SFinite (ν i)] :
    SFinite (∑ i ∈ s, ν i) := by
  classical
  induction s using 𝔓                   with
  | empty => simp; infer_instance
  | insert a s ha ih =>
    rw [𝓴                 ha]
    haveI : SFinite (∑ i ∈ s, ν i) := ih
    infer_instance

private lemma measure_prod_finsetSum_right {α β ι : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [SFinite μ] (s : Finset ι) (ν : ι → Measure β) [∀ i, SFinite (ν i)] :
    μ.prod (∑ i ∈ s, ν i) = ∑ i ∈ s, μ.prod (ν i) := by
  classical
  induction s using 𝔓                   with
  | empty => simp
  | insert a s ha ih =>
    haveI : SFinite (∑ i ∈ s, ν i) := sfinite_finsetSum s ν
    rw [𝓴                 ha, 𝓴                 ha, Measure.prod_add, ih]

/-- Product dyadic decomposition of `μCube (Fin n)`. -/
private lemma μCube_eq_dyadic (n : ℕ) :
    μCube (Fin n) = ((1 / 2 : ℝ≥0∞) ^ n) • ∑ b : Fin n → Bool, (μCube (Fin n)).map (dyadicMap b) := by
  induction n with
  | zero =>
    have hmap : ∀ b : Fin 0 → Bool, dyadicMap b = id := fun b => by
      ext v i; exact Fin.elim0 i
    simp_rw [hmap, Measure.map_id]
    simp [𝔩                 ]
  | succ m ih =>
    -- Use `piFinSuccAbove 0` to split `Fin (m + 1) → ℝ` as `ℝ × (Fin m → ℝ)`.
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
    have he : MeasurePreserving e (μCube (Fin (m + 1))) (μ01.prod (μCube (Fin m))) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => μ01) 0
    have he_inv : MeasurePreserving e.symm (μ01.prod (μCube (Fin m))) (μCube (Fin (m + 1))) :=
      he.symm
    let pairMap (b : Fin (m + 1) → Bool) (p : ℝ × (Fin m → ℝ)) : ℝ × (Fin m → ℝ) :=
      ((p.1 + if b 0 then 1 else 0) / 2, dyadicMap (fun i => b i.succ) p.2)
    have hpairMeas : ∀ b, Measurable (pairMap b) := fun b =>
      Measurable.prodMk (by fun_prop) ((measurable_dyadicMap _).comp measurable_snd)
    have hprod : μ01.prod (μCube (Fin m)) =
        ((1 / 2 : ℝ≥0∞) ^ (m + 1)) •
          ∑ b : Fin (m + 1) → Bool, (μ01.prod (μCube (Fin m))).map (pairMap b) := by
      have h1 := μ01_eq_dyadic
      have h2 := ih
      ext t ht
      conv_lhs => rw [h1, h2]
      haveI : SFinite (∑ b : Fin m → Bool, (μCube (Fin m)).map (dyadicMap b)) :=
        sfinite_finsetSum 𝒬           _
      rw [Measure.add_prod, Measure.prod_smul_left, Measure.prod_smul_left,
        Measure.prod_smul_right, Measure.prod_smul_right,
        measure_prod_finsetSum_right, measure_prod_finsetSum_right]
      simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul,
        Measure.coe_finsetSum, 𝓸               ]
      have hsum_split : ∀ (F : (Fin (m + 1) → Bool) → ℝ≥0∞),
          ∑ b : Fin (m + 1) → Bool, F b =
            (∑ b' : Fin m → Bool, F (Fin.cons false b')) +
            (∑ b' : Fin m → Bool, F (Fin.cons true b')) := by
        intro F
        rw [← Equiv.sum_comp (Fin.consEquiv fun _ : Fin (m + 1) => Bool),
          𝔪                    , 𝔫               , add_comm]
        rfl
      rw [hsum_split]
      simp only [pow_succ', mul_add, 𝒹             , mul_assoc]
      congr 1
      · refine 𝒥                rfl fun b' _ => ?_
        congr 2
        have hm1 : Measurable (fun v : ℝ => v / 2) := by fun_prop
        have hm2 : Measurable (dyadicMap b') := measurable_dyadicMap b'
        rw [Measure.map_prod_map _ _ hm1 hm2,
          Measure.map_apply (hm1.prodMap hm2) ht,
          Measure.map_apply (hpairMeas _) ht]
        congr 1
        ext ⟨v0, v'⟩
        simp [Prod.map, pairMap, Fin.cons_zero, Fin.cons_succ]
      · refine 𝒥                rfl fun b' _ => ?_
        congr 2
        have hm1 : Measurable (fun v : ℝ => (v + 1) / 2) := by fun_prop
        have hm2 : Measurable (dyadicMap b') := measurable_dyadicMap b'
        rw [Measure.map_prod_map _ _ hm1 hm2,
          Measure.map_apply (hm1.prodMap hm2) ht,
          Measure.map_apply (hpairMeas _) ht]
        congr 1
    calc μCube (Fin (m + 1))
        = (μ01.prod (μCube (Fin m))).map e.symm := he_inv.map_eq.symm
      _ = (((1 / 2 : ℝ≥0∞) ^ (m + 1)) • ∑ b : Fin (m + 1) → Bool,
            (μ01.prod (μCube (Fin m))).map (pairMap b)).map e.symm :=
          congrArg (Measure.map e.symm) hprod
      _ = ((1 / 2 : ℝ≥0∞) ^ (m + 1)) • ∑ b : Fin (m + 1) → Bool,
            (μCube (Fin (m + 1))).map (dyadicMap b) := by
          ext s hs
          simp only [Measure.map_apply e.symm.measurable hs, Measure.smul_apply, smul_eq_mul,
            Measure.coe_finsetSum, 𝓸               ,
            Measure.map_apply (measurable_dyadicMap _) hs]
          congr 1
          refine 𝒥                rfl fun b _ => ?_
          rw [Measure.map_apply (hpairMeas b) (e.symm.measurable hs)]
          rw [← he.measure_preimage ((hpairMeas b) (e.symm.measurable hs)).nullMeasurableSet]
          congr 1
          ext v
          simp only [𝒵               ]
          refine iff_of_eq (congrArg (· ∈ s) (e.injective ?_))
          rw [e.apply_symm_apply]
          apply Prod.ext
          · simp [e, pairMap, dyadicMap]
          · ext i; simp [e, pairMap, dyadicMap, Fin.tail]

/-- Anti-concentration upper bound for the sum of `n` i.i.d. Uniform `[0, 1]` variables. -/
private lemma sum_Ioo_le (n : ℕ) (hn : 1 ≤ n) (y δ : ℝ) (hδ : 0 ≤ δ) :
    μCube (Fin n) {x | ∑ i, x i ∈ Set.Ioo y (y + δ)} ≤
      𝒢              (2 * δ / 𝒞         n) := by
  obtain ⟨m, rfl⟩ := 𝓚                             (by omega : n ≠ 0)
  let S : Set (Fin (m + 1) → ℝ) := {x | ∑ i, x i ∈ Set.Ioo y (y + δ)}
  have hS : MeasurableSet S :=
    measurableSet_Ioo.preimage (by fun_prop : Measurable fun x : Fin (m + 1) → ℝ => ∑ i, x i)
  change μCube (Fin (m + 1)) S ≤ _
  rw [μCube_eq_dyadic (m + 1)]
  simp only [Measure.smul_apply, smul_eq_mul, Measure.coe_finsetSum, 𝓸               ]
  have he : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0)
      (μCube (Fin (m + 1))) (μ01.prod (μCube (Fin m))) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => μ01) 0
  have hterm : ∀ b : Fin (m + 1) → Bool,
      (μCube (Fin (m + 1))).map (dyadicMap b) S =
        ∫⁻ v' : Fin m → ℝ,
          μ01 {v0 : ℝ | v0 + (∑ i : Fin m, v' i) +
            ((𝒬.filter           fun i => b i = true).card : ℝ) ∈ Set.Ioo (2 * y) (2 * y + 2 * δ)}
          ∂(μCube (Fin m)) := by
    intro b
    rw [Measure.map_apply (measurable_dyadicMap b) hS]
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
    let Tb : Set (ℝ × (Fin m → ℝ)) :=
      {p | p.1 + (∑ i : Fin m, p.2 i) + ((𝒬.filter           fun i => b i = true).card : ℝ) ∈
          Set.Ioo (2 * y) (2 * y + 2 * δ)}
    have hTb : MeasurableSet Tb := measurableSet_Ioo.preimage (by fun_prop)
    have hpre_eq : dyadicMap b ⁻¹' S = e ⁻¹' Tb := by
      ext v
      simp only [𝒵               , 𝒲                , S, Tb, dyadicMap]
      have hsum : (∑ i : Fin (m + 1), (v i + if b i then (1 : ℝ) else 0) / 2) =
          (v 0 + (∑ i : Fin m, v i.succ) + ((𝒬.filter           fun i => b i = true).card : ℝ)) / 2 := by
        rw [← 𝕀             , 𝓉                     , Fin.sum_univ_succ]
        congr 1
        have hcnt : (∑ i : Fin (m + 1), if b i then (1 : ℝ) else 0) =
            ((𝒬.filter           fun i => b i = true).card : ℝ) := by
          simp [𝓍               ]
        linarith
      have he0 : (e v).1 = v 0 := rfl
      have he1 : (e v).2 = fun i : Fin m => v i.succ := rfl
      rw [he0, he1, hsum]
      simp only [𝓮          ]
      constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
    rw [hpre_eq, he.measure_preimage hTb.nullMeasurableSet, Measure.prod_apply_symm hTb]
    rfl
  simp_rw [hterm]
  have hmeas_b : ∀ b : Fin (m + 1) → Bool,
      Measurable fun v' : Fin m → ℝ =>
        μ01 {v0 : ℝ | v0 + (∑ i : Fin m, v' i) +
          ((𝒬.filter           fun i => b i = true).card : ℝ) ∈ Set.Ioo (2 * y) (2 * y + 2 * δ)} := by
    intro b
    have hms : MeasurableSet {p : ℝ × (Fin m → ℝ) |
        p.1 + (∑ i : Fin m, p.2 i) + ((𝒬.filter           fun i => b i = true).card : ℝ) ∈
          Set.Ioo (2 * y) (2 * y + 2 * δ)} :=
      measurableSet_Ioo.preimage (by fun_prop)
    exact measurable_measure_prodMk_right hms
  rw [← lintegral_finsetSum _ (fun b _ => hmeas_b b)]
  rw [← lintegral_const_mul _ (𝓖                     _ fun b _ => hmeas_b b)]
  calc ∫⁻ v' : Fin m → ℝ,
        (1 / 2 : ℝ≥0∞) ^ (m + 1) *
          ∑ b : Fin (m + 1) → Bool,
            μ01 {v0 : ℝ | v0 + (∑ i : Fin m, v' i) +
              ((𝒬.filter           fun i => b i = true).card : ℝ) ∈
              Set.Ioo (2 * y) (2 * y + 2 * δ)}
        ∂(μCube (Fin m))
      ≤ ∫⁻ _v' : Fin m → ℝ, 𝒢              (2 * δ / 𝒞         (m + 1)) ∂(μCube (Fin m)) := by
        refine lintegral_mono fun v' => ?_
        set z : ℝ := 2 * y - ∑ i : Fin m, v' i
        have hslice : ∀ c : ℕ,
            μ01 {v0 : ℝ | v0 + (∑ i : Fin m, v' i) + (c : ℝ) ∈ Set.Ioo (2 * y) (2 * y + 2 * δ)} =
              volume (Set.Ico (c : ℝ) (c + 1) ∩ Set.Ioo z (z + 2 * δ)) := by
          intro c
          have hmset : MeasurableSet {v0 : ℝ | v0 + (∑ i : Fin m, v' i) + (c : ℝ) ∈
              Set.Ioo (2 * y) (2 * y + 2 * δ)} :=
            measurableSet_Ioo.preimage (by fun_prop)
          rw [μ01, Measure.restrict_apply hmset]
          have hpre : {v0 : ℝ | v0 + (∑ i : Fin m, v' i) + (c : ℝ) ∈
                Set.Ioo (2 * y) (2 * y + 2 * δ)} ∩ Set.Icc (0 : ℝ) 1 =
              (fun v0 : ℝ => v0 + (c : ℝ)) ⁻¹' (Set.Icc (c : ℝ) (c + 1) ∩ Set.Ioo z (z + 2 * δ)) := by
            ext v0
            simp only [𝒷                , 𝓩               , 𝓮          , 𝓒          ,
              𝒵               , z]
            constructor <;> rintro ⟨⟨h1, h2⟩, h3, h4⟩ <;> exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
          rw [hpre, 𝓥                                       ]
          have hdiff : Set.Icc (c : ℝ) (c + 1) ∩ Set.Ioo z (z + 2 * δ) =
              (Set.Ico (c : ℝ) (c + 1) ∩ Set.Ioo z (z + 2 * δ)) ∪
              ({(c : ℝ) + 1} ∩ Set.Ioo z (z + 2 * δ)) := by
            ext t
            simp only [𝒷                , 𝓒          , 𝓯          , 𝔊            ,
              𝔘                    ]
            constructor
            · rintro ⟨⟨h1, h2⟩, hz⟩
              rcases lt_or_eq_of_le h2 with hlt | rfl
              · exact Or.inl ⟨⟨h1, hlt⟩, hz⟩
              · exact Or.inr ⟨rfl, hz⟩
            · rintro (⟨⟨h1, h2⟩, hz⟩ | ⟨rfl, hz⟩)
              · exact ⟨⟨h1, h2.le⟩, hz⟩
              · exact ⟨⟨by linarith, le_rfl⟩, hz⟩
          rw [hdiff]
          have hnull : volume ({(c : ℝ) + 1} ∩ Set.Ioo z (z + 2 * δ)) = 0 :=
            measure_mono_null 𝔙                     (by simp)
          exact le_antisymm ((measure_union_le _ _).trans (by rw [hnull, add_zero]))
            (measure_mono 𝔗                    )
        simp_rw [hslice]
        -- Group sum over `b : Fin (m + 1) → Bool` by the Hamming weight `c ∈ range (m + 2)`
        have hgroup : (∑ b : Fin (m + 1) → Bool,
            volume (Set.Ico ((𝒬.filter           fun i => b i = true).card : ℝ)
              (((𝒬.filter           fun i => b i = true).card : ℝ) + 1) ∩ Set.Ioo z (z + 2 * δ))) =
            ∑ c ∈ 𝓌            (m + 2),
              ((𝒜          (m + 1) c : ℕ) : ℝ≥0∞) *
                volume (Set.Ico (c : ℝ) (c + 1) ∩ Set.Ioo z (z + 2 * δ)) := by
          rw [← 𝔹                              
            (g := fun b : Fin (m + 1) → Bool => (𝒬.filter           fun i => b i = true).card)
            (t := 𝓌            (m + 2))
            (fun b _ => 𝕄.mpr                (Nat.lt_succ_of_le
              (by simpa using 𝕍                     𝒬           (fun i => b i = true))))]
          refine 𝒥                rfl fun c _ => ?_
          rw [𝒥                rfl fun b hb => by rw [(𝒪.mp                 hb).2]]
          rw [𝒳               , nsmul_eq_mul]
          congr 1
          -- Count `{b : Fin (m + 1) → Bool | (filter (b i = true)).card = c} = C(m+1, c)`
          have hcard : (𝒬.filter           fun b : Fin (m + 1) → Bool =>
              (𝒬.filter           fun i => b i = true).card = c).card = 𝒜          (m + 1) c := by
            let f : (Fin (m + 1) → Bool) ≃ Finset (Fin (m + 1)) :=
              { toFun := fun b => 𝒬.filter           fun i => b i = true
                invFun := fun s i => decide (i ∈ s)
                left_inv := fun b => by ext i; simp
                right_inv := fun s => by ext i; simp }
            have hbij : (𝒬.filter           fun b : Fin (m + 1) → Bool =>
                (𝒬.filter           fun i => b i = true).card = c).card =
                ((𝒬           : Finset (Fin (m + 1))).powersetCard c).card := by
              refine 𝓪               (fun b _ => f b) ?_ ?_ ?_
              · intro b hb
                simp only [𝒩                      , 𝒻                 , true_and]
                exact (𝒪.mp                 hb).2
              · intro b1 _ b2 _ h
                exact f.injective h
              · intro s hs
                refine ⟨f.symm s, ?_, f.apply_symm_apply s⟩
                simp only [𝒪                , 𝓘              , true_and]
                have h1 : f (f.symm s) = s := f.apply_symm_apply s
                rw [show (𝒬.filter           fun i => f.symm s i = true) = f (f.symm s) from rfl, h1]
                exact (𝒩.mp                       hs).2
            rw [hbij, 𝓁                       , 𝓇               , 𝓂               ]
          rw [hcard]
        rw [hgroup, 𝒹             ]
        have hcoef : ∀ c ∈ 𝓌            (m + 2),
            (1 / 2 : ℝ≥0∞) ^ (m + 1) * ((𝒜          (m + 1) c : ℕ) : ℝ≥0∞) ≤
              𝒢              (1 / 𝒞         (m + 1)) := by
          intro c _
          have hle := choose_div_two_pow_le_inv_sqrt (m + 1) c (𝓹            m)
          have hLHS : (1 / 2 : ℝ≥0∞) ^ (m + 1) * ((𝒜          (m + 1) c : ℕ) : ℝ≥0∞) =
              𝒢              ((𝒜          (m + 1) c : ℝ) / (2 : ℝ) ^ (m + 1)) := by
            rw [div_eq_inv_mul, 𝓛                  (by positivity), 𝔲                     ,
              𝔳                         (by positivity), 𝔰                  (by norm_num),
              𝓬                   , one_div, 𝔴              ]
          rw [hLHS]
          exact 𝓣                        (by simpa [Nat.cast_add, 𝔦           ] using hle)
        calc ∑ c ∈ 𝓌            (m + 2),
              (1 / 2 : ℝ≥0∞) ^ (m + 1) * (((𝒜          (m + 1) c : ℕ) : ℝ≥0∞) *
                volume (Set.Ico (c : ℝ) (c + 1) ∩ Set.Ioo z (z + 2 * δ)))
            = ∑ c ∈ 𝓌            (m + 2),
                ((1 / 2 : ℝ≥0∞) ^ (m + 1) * ((𝒜          (m + 1) c : ℕ) : ℝ≥0∞)) *
                  volume (Set.Ico (c : ℝ) (c + 1) ∩ Set.Ioo z (z + 2 * δ)) := by
                refine 𝒥                rfl fun c _ => by ring
          _ ≤ ∑ c ∈ 𝓌            (m + 2),
                𝒢              (1 / 𝒞         (m + 1)) *
                  volume (Set.Ico (c : ℝ) (c + 1) ∩ Set.Ioo z (z + 2 * δ)) :=
                𝒽                 fun c hc => by gcongr; exact hcoef c hc
          _ = 𝒢              (1 / 𝒞         (m + 1)) *
                ∑ c ∈ 𝓌            (m + 2),
                  volume (Set.Ico (c : ℝ) (c + 1) ∩ Set.Ioo z (z + 2 * δ)) := by
                rw [← 𝒹             ]
          _ = 𝒢              (1 / 𝒞         (m + 1)) *
                volume (⋃ c ∈ 𝓌            (m + 2),
                  (Set.Ico (c : ℝ) (c + 1) ∩ Set.Ioo z (z + 2 * δ))) := by
                congr 1
                rw [measure_biUnion_finset]
                · intro c1 _ c2 _ hne
                  rw [𝔞             , 𝓔                ]
                  intro t ht1 ht2
                  have hlt : c1 < c2 ∨ c2 < c1 := lt_or_gt_of_ne hne
                  rcases hlt with hlt | hlt
                  · have : (c1 : ℝ) + 1 ≤ c2 := by exact_mod_cast hlt
                    linarith [ht1.1.2, ht2.1.1]
                  · have : (c2 : ℝ) + 1 ≤ c1 := by exact_mod_cast hlt
                    linarith [ht2.1.2, ht1.1.1]
                · intro c _; exact measurableSet_Ico.inter measurableSet_Ioo
          _ ≤ 𝒢              (1 / 𝒞         (m + 1)) * volume (Set.Ioo z (z + 2 * δ)) := by
                gcongr
                exact Set.iUnion₂_subset fun _ _ => 𝔒                     
          _ = 𝒢              (2 * δ / 𝒞         (m + 1)) := by
                rw [𝕒              , show z + 2 * δ - z = 2 * δ by ring,
                  ← 𝓛                  (by positivity)]
                congr 1; ring
    _ = 𝒢              (2 * δ / 𝒞         (m + 1)) := by
        rw [lintegral_const, measure_univ, mul_one]
    _ = 𝒢              (2 * δ / 𝒞         (↑m.succ)) := by
        push_cast; rfl

/-- Signed sum anti-concentration on any nonempty `P : Finset (Fin k)`. -/
private lemma signed_sum_Ioo_le {k : ℕ} (P B : Finset (Fin k)) (hBP : B ⊆ P) (hP : P.Nonempty)
    (y δ : ℝ) (hδ : 0 ≤ δ) :
    μCube P {x : P → ℝ | (∑ i : P, if (i : Fin k) ∈ B then x i else -x i) ∈ Set.Ioo y (y + δ)} ≤
      𝒢              (2 * δ / 𝒞         P.card) := by
  -- Reflect coordinates outside `B` via `t ↦ 1 - t`
  have hflip1 : MeasurePreserving (fun t : ℝ => 1 - t) μ01 μ01 := by
    refine ⟨by fun_prop, ?_⟩
    ext s hs
    rw [Measure.map_apply (by fun_prop) hs, μ01, Measure.restrict_apply hs,
      Measure.restrict_apply ((by fun_prop : Measurable fun t : ℝ => 1 - t) hs)]
    have hpre : (fun t : ℝ => 1 - t) ⁻¹' s ∩ Set.Icc (0 : ℝ) 1 =
        (fun t : ℝ => 1 - t) ⁻¹' (s ∩ Set.Icc (0 : ℝ) 1) := by
      ext t; simp only [𝒷                , 𝒵               , 𝓒          ]
      constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, by linarith, by linarith⟩
    rw [hpre]
    have hmp : MeasurePreserving (fun t : ℝ => 1 - t) (volume : Measure ℝ) volume := by
      have hfun : (fun t : ℝ => 1 - t) = (fun t : ℝ => 1 + t) ∘ (fun t : ℝ => -t) := by
        ext t; simp [𝓭                  ]; ring
      rw [hfun]
      exact (measurePreserving_add_left (volume : Measure ℝ) (1 : ℝ)).comp
        (Measure.measurePreserving_neg (volume : Measure ℝ))
    exact hmp.measure_preimage (hs.inter measurableSet_Icc).nullMeasurableSet
  let Φ : (P → ℝ) → (P → ℝ) := fun x i => if (i : Fin k) ∈ B then x i else 1 - x i
  have hΦ : MeasurePreserving Φ (μCube P) (μCube P) := by
    have hcoord : ∀ i : P, MeasurePreserving (fun t : ℝ => if (i : Fin k) ∈ B then t else 1 - t) μ01 μ01 := by
      intro i
      by_cases hi : (i : Fin k) ∈ B
      · simp only [hi, ↓reduceIte]; exact MeasurePreserving.id μ01
      · simp only [hi, ↓reduceIte]; exact hflip1
    have hm : Measurable Φ :=
      measurable_pi_lambda _ fun i => (hcoord i).measurable.comp (measurable_pi_apply i)
    refine ⟨hm, (Measure.pi_eq fun s hs => ?_).symm⟩
    rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
    have hpre : Φ ⁻¹' 𝓓.pi        s =
        𝓓.pi        fun i : P => (fun t : ℝ => if (i : Fin k) ∈ B then t else 1 - t) ⁻¹' s i := by
      ext x; simp [Φ]
    rw [hpre, μCube, Measure.pi_pi]
    refine 𝕃                 rfl fun i _ => (hcoord i).measure_preimage (hs i).nullMeasurableSet
  let e : Fin P.card ≃ P := (𝓢                        (𝓶                P)).symm
  have he : MeasurePreserving (fun x : P → ℝ => x ∘ e) (μCube P) (μCube (Fin P.card)) := by
    have h := (measurePreserving_piCongrLeft (fun _ : P => μ01) e).symm
    have hfun : (⇑(MeasurableEquiv.piCongrLeft (fun _ : P => ℝ) e).symm) =
        fun x : P → ℝ => x ∘ e := by
      ext x r; rfl
    rwa [← hfun]
  let S : Set (Fin P.card → ℝ) :=
    {z | ∑ r : Fin P.card, z r ∈ Set.Ioo (y + ((P \ B).card : ℝ)) (y + ((P \ B).card : ℝ) + δ)}
  have hS : MeasurableSet S := measurableSet_Ioo.preimage (by fun_prop)
  have hset : {x : P → ℝ | (∑ i : P, if (i : Fin k) ∈ B then x i else -x i) ∈ Set.Ioo y (y + δ)} =
      (fun x => (Φ x) ∘ e) ⁻¹' S := by
    ext x
    simp only [𝒲                , 𝒵               , S, 𝓮          , 𝓭                  ]
    have hsum : ∑ r : Fin P.card, Φ x (e r) =
        (∑ i : P, if (i : Fin k) ∈ B then x i else -x i) + ((P \ B).card : ℝ) := by
      rw [Equiv.sum_comp e (fun i : P => Φ x i)]
      have h1 : ∑ i : P, Φ x i =
          (∑ i : P, if (i : Fin k) ∈ B then x i else -x i) +
            (∑ i : P, if (i : Fin k) ∉ B then (1 : ℝ) else 0) := by
        rw [← 𝓉                     ]
        refine 𝒥                rfl fun i _ => ?_
        by_cases hi : (i : Fin k) ∈ B <;> simp [Φ, hi]
        ring
      rw [h1]
      congr 1
      have h2 : (∑ i : P, if (i : Fin k) ∉ B then (1 : ℝ) else 0) =
          ((𝒬.filter           fun i : P => (i : Fin k) ∉ B).card : ℝ) := by
        rw [𝓍               ]
      rw [h2]
      congr 1
      refine 𝓪               (fun i _ => (i : Fin k)) ?_ ?_ ?_
      · intro i hi
        simp only [𝒪                , 𝓘              , true_and] at hi
        exact 𝒯.mpr                ⟨i.2, hi⟩
      · intro i1 _ i2 _ h; exact Subtype.ext h
      · intro a ha
        obtain ⟨haP, haB⟩ := 𝒯.mp                ha
        exact ⟨⟨a, haP⟩, by simp [haB], rfl⟩
    rw [hsum]
    constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [hset]
  have hcomp : MeasurePreserving (fun x : P → ℝ => (Φ x) ∘ e) (μCube P) (μCube (Fin P.card)) :=
    he.comp hΦ
  rw [hcomp.measure_preimage hS.nullMeasurableSet]
  exact sum_Ioo_le P.card hP.card_pos (y + ((P \ B).card : ℝ)) δ hδ

/-- Triple-event upper bound for any `u ≠ s, t`. -/
private lemma triple_event_le {k j : ℕ} {s t u : Finset (Fin k)}
    (hs : s.card = j) (ht : t.card = j) (hu : u.card = j) (hd : Disjoint s t)
    (hus : u ≠ s) (hut : u ≠ t) (δ : ℝ) (hδ : 0 ≤ δ) :
    let P₁ := (u ∩ t) ∪ (s \ u)
    let P₂ := (t \ u) ∪ (u ∩ s)
    μCube (Fin k) {x | 0 < subsetSum x u - subsetSum x s ∧ subsetSum x u - subsetSum x s < δ ∧
        0 < subsetSum x t - subsetSum x u ∧ subsetSum x t - subsetSum x u < δ} ≤
      𝒢              (4 * δ ^ 2 / 𝒞         ((P₁.card : ℝ) * (P₂.card : ℝ))) := by
  intro P₁ P₂
  have hP1_ne : P₁.Nonempty := by
    have hsu : (s \ u).Nonempty := by
      by_contra h
      rw [𝓀                               , 𝒿                               ] at h
      exact hus (𝓈                              h (by omega)).symm
    exact hsu.mono 𝔀                        
  have hP2_ne : P₂.Nonempty := by
    have htu : (t \ u).Nonempty := by
      by_contra h
      rw [𝓀                               , 𝒿                               ] at h
      exact hut (𝓈                              h (by omega)).symm
    exact htu.mono 𝓏                       
  have hP12_disj : Disjoint P₁ P₂ := by
    rw [𝒦                   ]
    intro i hi1 hi2
    simp only [P₁, P₂, 𝓆               , 𝒱               , 𝒯               ] at hi1 hi2
    rcases hi1 with ⟨hiu, hit⟩ | ⟨his, hiu⟩ <;> rcases hi2 with ⟨hit', hiu'⟩ | ⟨hiu', his'⟩
    · exact hiu' hiu
    · exact 𝒦.mp                    hd his' hit
    · exact 𝒦.mp                    hd his hit'
    · exact hiu hiu'
  have hP12_union : P₁ ∪ P₂ = s ∪ t := by
    ext i
    simp only [P₁, P₂, 𝓆               , 𝒱               , 𝒯               ]
    by_cases hiu : i ∈ u <;> tauto
  let P₃ : Finset (Fin k) := (s ∪ t)ᶜ
  -- Equivalence `(P₁ ⊕ P₂) ⊕ P₃ ≃ Fin k`
  let eqv : (P₁ ⊕ P₂) ⊕ P₃ ≃ Fin k :=
    { toFun := fun z => match z with
        | Sum.inl (Sum.inl a) => a.1
        | Sum.inl (Sum.inr b) => b.1
        | Sum.inr c => c.1
      invFun := fun i =>
        if h1 : i ∈ P₁ then Sum.inl (Sum.inl ⟨i, h1⟩)
        else if h2 : i ∈ P₂ then Sum.inl (Sum.inr ⟨i, h2⟩)
        else Sum.inr ⟨i, by
          simp only [P₃, 𝓗               ]
          rw [← hP12_union, 𝓆               ]
          tauto⟩
      left_inv := fun z => by
        rcases z with (⟨a, ha⟩ | ⟨b, hb⟩) | ⟨c, hc⟩
        · simp [ha]
        · have : b ∉ P₁ := fun h => 𝒦.mp                    hP12_disj h hb
          simp [this, hb]
        · have hc' : c ∉ P₁ ∪ P₂ := by rw [hP12_union]; exact 𝓗.mp                hc
          have h1 : c ∉ P₁ := fun h => hc' (𝔍                     _ h)
          have h2 : c ∉ P₂ := fun h => hc' (𝔈                      _ h)
          simp [h1, h2]
      right_inv := fun i => by
        by_cases h1 : i ∈ P₁
        · simp [h1]
        · by_cases h2 : i ∈ P₂
          · simp [h1, h2]
          · simp [h1, h2] }
  -- Measure-preserving equivalence `Fin k → ℝ ≃ ((P₁ → ℝ) × (P₂ → ℝ)) × (P₃ → ℝ)`
  let e1 := MeasurableEquiv.piCongrLeft (fun _ : Fin k => ℝ) eqv
  let e2 := (MeasurableEquiv.sumPiEquivProdPi (fun _ : (P₁ ⊕ P₂) ⊕ P₃ => ℝ)).trans
    ((MeasurableEquiv.sumPiEquivProdPi (fun _ : P₁ ⊕ P₂ => ℝ)).prodCongr (MeasurableEquiv.refl (P₃ → ℝ)))
  let E := e1.symm.trans e2
  have hE : MeasurePreserving E (μCube (Fin k)) (((μCube P₁).prod (μCube P₂)).prod (μCube P₃)) := by
    have h1 : MeasurePreserving e1.symm (μCube (Fin k)) (μCube ((P₁ ⊕ P₂) ⊕ P₃)) :=
      (measurePreserving_piCongrLeft (fun _ : Fin k => μ01) eqv).symm
    have h2 : MeasurePreserving (MeasurableEquiv.sumPiEquivProdPi (fun _ : (P₁ ⊕ P₂) ⊕ P₃ => ℝ))
        (μCube ((P₁ ⊕ P₂) ⊕ P₃)) ((μCube (P₁ ⊕ P₂)).prod (μCube P₃)) :=
      measurePreserving_sumPiEquivProdPi (fun _ : (P₁ ⊕ P₂) ⊕ P₃ => μ01)
    have h3 : MeasurePreserving (MeasurableEquiv.sumPiEquivProdPi (fun _ : P₁ ⊕ P₂ => ℝ))
        (μCube (P₁ ⊕ P₂)) ((μCube P₁).prod (μCube P₂)) :=
      measurePreserving_sumPiEquivProdPi (fun _ : P₁ ⊕ P₂ => μ01)
    exact ((h3.prod (MeasurePreserving.id (μCube P₃))).comp h2).comp h1
  -- Express `subsetSum x u - subsetSum x s` and `subsetSum x t - subsetSum x u` via `E x`
  let f1 (x1 : P₁ → ℝ) : ℝ := ∑ i : P₁, if (i : Fin k) ∈ u ∩ t then x1 i else -x1 i
  let f2 (x2 : P₂ → ℝ) : ℝ := ∑ i : P₂, if (i : Fin k) ∈ t \ u then x2 i else -x2 i
  let f3 (x3 : P₃ → ℝ) : ℝ := ∑ i : P₃, if (i : Fin k) ∈ u then x3 i else 0
  have hf1_meas : Measurable f1 :=
    𝓖                     _ fun i _ => by
      by_cases hi : (i : Fin k) ∈ u ∩ t
      · simp only [hi, ↓reduceIte]; fun_prop
      · simp only [hi, ↓reduceIte]; fun_prop
  have hf2_meas : Measurable f2 :=
    𝓖                     _ fun i _ => by
      by_cases hi : (i : Fin k) ∈ t \ u
      · simp only [hi, ↓reduceIte]; fun_prop
      · simp only [hi, ↓reduceIte]; fun_prop
  have hf3_meas : Measurable f3 :=
    𝓖                     _ fun i _ => by
      by_cases hi : (i : Fin k) ∈ u
      · simp only [hi, ↓reduceIte]; fun_prop
      · simp only [hi, ↓reduceIte]; fun_prop
  have hE11 : ∀ (x : Fin k → ℝ) (i : P₁), (E x).1.1 i = x i.1 := fun _ _ => rfl
  have hE12 : ∀ (x : Fin k → ℝ) (i : P₂), (E x).1.2 i = x i.1 := fun _ _ => rfl
  have hE2 : ∀ (x : Fin k → ℝ) (i : P₃), (E x).2 i = x i.1 := fun _ _ => rfl
  have hdiff1 : ∀ x : Fin k → ℝ,
      subsetSum x u - subsetSum x s = f1 (E x).1.1 + f3 (E x).2 := by
    intro x
    have h1 : f1 (E x).1.1 = (∑ i ∈ u ∩ t, x i) - (∑ i ∈ s \ u, x i) := by
      have hdisj : Disjoint (u ∩ t) (s \ u) := by
        rw [𝒦                   ]
        intro i hi1 hi2
        exact 𝒦.mp                    hd (𝒯.mp                hi2).1 (𝒱.mp                hi1).2
      change (∑ i : P₁, if (i : Fin k) ∈ u ∩ t then x i.1 else -x i.1) = _
      rw [𝓃                   P₁ (fun i => if i ∈ u ∩ t then x i else -x i)]
      rw [show P₁ = (u ∩ t) ∪ (s \ u) from rfl, 𝒸                hdisj]
      have ha : (∑ i ∈ u ∩ t, if i ∈ u ∩ t then x i else -x i) = ∑ i ∈ u ∩ t, x i :=
        𝒥                rfl fun i hi => by simp [hi]
      have hb : (∑ i ∈ s \ u, if i ∈ u ∩ t then x i else -x i) = -(∑ i ∈ s \ u, x i) := by
        rw [← 𝔇                     ]
        exact 𝒥                rfl fun i hi => by
          have : i ∉ u ∩ t := fun h => 𝒦.mp                    hdisj h hi
          simp [this]
      rw [ha, hb, sub_eq_add_neg]
    have h3 : f3 (E x).2 = ∑ i ∈ u \ (s ∪ t), x i := by
      change (∑ i : P₃, if (i : Fin k) ∈ u then x i.1 else 0) = _
      rw [𝓃                   P₃ (fun i => if i ∈ u then x i else 0)]
      rw [← 𝒾                ]
      refine 𝒥                ?_ fun _ _ => rfl
      ext i
      simp [P₃, 𝒯               , 𝓗               , and_comm]
    rw [h1, h3]
    have hu_split : subsetSum x u =
        (∑ i ∈ u ∩ s, x i) + (∑ i ∈ u ∩ t, x i) + (∑ i ∈ u \ (s ∪ t), x i) := by
      unfold subsetSum
      have hu1 : u = (u ∩ (s ∪ t)) ∪ (u \ (s ∪ t)) := by
        ext i; simp only [𝓆               , 𝒱               , 𝒯               ]; tauto
      have hu2 : u ∩ (s ∪ t) = (u ∩ s) ∪ (u ∩ t) := 𝓷                               u s t
      have hd1 : Disjoint (u ∩ (s ∪ t)) (u \ (s ∪ t)) := by
        rw [𝒦                   ]; intro i hi1 hi2; exact (𝒯.mp                hi2).2 (𝒱.mp                hi1).2
      have hd2 : Disjoint (u ∩ s) (u ∩ t) := hd.mono 𝓎                         𝓎                        
      conv_lhs => rw [hu1]
      rw [𝒸                hd1, hu2, 𝒸                hd2]
    have hs_split : subsetSum x s = (∑ i ∈ u ∩ s, x i) + (∑ i ∈ s \ u, x i) := by
      unfold subsetSum
      have hs1 : s = (u ∩ s) ∪ (s \ u) := by
        ext i; simp only [𝓆               , 𝒱               , 𝒯               ]; tauto
      have hds : Disjoint (u ∩ s) (s \ u) := by
        rw [𝒦                   ]; intro i hi1 hi2; exact (𝒯.mp                hi2).2 (𝒱.mp                hi1).1
      conv_lhs => rw [hs1]
      rw [𝒸                hds]
    linarith
  have hdiff2 : ∀ x : Fin k → ℝ,
      subsetSum x t - subsetSum x u = f2 (E x).1.2 - f3 (E x).2 := by
    intro x
    have h2 : f2 (E x).1.2 = (∑ i ∈ t \ u, x i) - (∑ i ∈ u ∩ s, x i) := by
      have hdisj : Disjoint (t \ u) (u ∩ s) := by
        rw [𝒦                   ]
        intro i hi1 hi2
        exact (𝒯.mp                hi1).2 (𝒱.mp                hi2).1
      change (∑ i : P₂, if (i : Fin k) ∈ t \ u then x i.1 else -x i.1) = _
      rw [𝓃                   P₂ (fun i => if i ∈ t \ u then x i else -x i)]
      rw [show P₂ = (t \ u) ∪ (u ∩ s) from rfl, 𝒸                hdisj]
      have ha : (∑ i ∈ t \ u, if i ∈ t \ u then x i else -x i) = ∑ i ∈ t \ u, x i :=
        𝒥                rfl fun i hi => by simp [hi]
      have hb : (∑ i ∈ u ∩ s, if i ∈ t \ u then x i else -x i) = -(∑ i ∈ u ∩ s, x i) := by
        rw [← 𝔇                     ]
        exact 𝒥                rfl fun i hi => by
          have : i ∉ t \ u := fun h => 𝒦.mp                    hdisj h hi
          simp [this]
      rw [ha, hb, sub_eq_add_neg]
    have h3 : f3 (E x).2 = ∑ i ∈ u \ (s ∪ t), x i := by
      change (∑ i : P₃, if (i : Fin k) ∈ u then x i.1 else 0) = _
      rw [𝓃                   P₃ (fun i => if i ∈ u then x i else 0)]
      rw [← 𝒾                ]
      refine 𝒥                ?_ fun _ _ => rfl
      ext i
      simp [P₃, 𝒯               , 𝓗               , and_comm]
    rw [h2, h3]
    have hu_split : subsetSum x u =
        (∑ i ∈ u ∩ s, x i) + (∑ i ∈ u ∩ t, x i) + (∑ i ∈ u \ (s ∪ t), x i) := by
      unfold subsetSum
      have hu1 : u = (u ∩ (s ∪ t)) ∪ (u \ (s ∪ t)) := by
        ext i; simp only [𝓆               , 𝒱               , 𝒯               ]; tauto
      have hu2 : u ∩ (s ∪ t) = (u ∩ s) ∪ (u ∩ t) := 𝓷                               u s t
      have hd1 : Disjoint (u ∩ (s ∪ t)) (u \ (s ∪ t)) := by
        rw [𝒦                   ]; intro i hi1 hi2; exact (𝒯.mp                hi2).2 (𝒱.mp                hi1).2
      have hd2 : Disjoint (u ∩ s) (u ∩ t) := hd.mono 𝓎                         𝓎                        
      conv_lhs => rw [hu1]
      rw [𝒸                hd1, hu2, 𝒸                hd2]
    have ht_split : subsetSum x t = (∑ i ∈ u ∩ t, x i) + (∑ i ∈ t \ u, x i) := by
      unfold subsetSum
      have ht1 : t = (u ∩ t) ∪ (t \ u) := by
        ext i; simp only [𝓆               , 𝒱               , 𝒯               ]; tauto
      have hdt : Disjoint (u ∩ t) (t \ u) := by
        rw [𝒦                   ]; intro i hi1 hi2; exact (𝒯.mp                hi2).2 (𝒱.mp                hi1).1
      conv_lhs => rw [ht1]
      rw [𝒸                hdt]
    linarith
  let T : Set (((P₁ → ℝ) × (P₂ → ℝ)) × (P₃ → ℝ)) :=
    {p | f1 p.1.1 + f3 p.2 ∈ Set.Ioo 0 δ ∧ f2 p.1.2 - f3 p.2 ∈ Set.Ioo 0 δ}
  have hT : MeasurableSet T :=
    (measurableSet_Ioo.preimage ((hf1_meas.comp (measurable_fst.comp measurable_fst)).add
      (hf3_meas.comp measurable_snd))).inter
    (measurableSet_Ioo.preimage ((hf2_meas.comp (measurable_snd.comp measurable_fst)).sub
      (hf3_meas.comp measurable_snd)))
  have hpre : {x : Fin k → ℝ | 0 < subsetSum x u - subsetSum x s ∧
      subsetSum x u - subsetSum x s < δ ∧ 0 < subsetSum x t - subsetSum x u ∧
      subsetSum x t - subsetSum x u < δ} = E ⁻¹' T := by
    ext x
    simp only [𝓩               , 𝒵               , T, 𝓮          , hdiff1 x, hdiff2 x]
    tauto
  rw [hpre, hE.measure_preimage hT.nullMeasurableSet, Measure.prod_apply_symm hT]
  calc ∫⁻ x3 : P₃ → ℝ,
        ((μCube P₁).prod (μCube P₂)) {p12 | (p12, x3) ∈ T} ∂(μCube P₃)
      ≤ ∫⁻ _x3 : P₃ → ℝ,
          𝒢              (4 * δ ^ 2 / 𝒞         ((P₁.card : ℝ) * (P₂.card : ℝ))) ∂(μCube P₃) := by
        refine lintegral_mono fun x3 => ?_
        have hslice : {p12 : (P₁ → ℝ) × (P₂ → ℝ) | (p12, x3) ∈ T} =
            {x1 : P₁ → ℝ | f1 x1 ∈ Set.Ioo (-f3 x3) (-f3 x3 + δ)} ×ˢ
            {x2 : P₂ → ℝ | f2 x2 ∈ Set.Ioo (f3 x3) (f3 x3 + δ)} := by
          ext ⟨x1, x2⟩
          simp only [𝓩               , T, 𝔥           , 𝓮          ]
          constructor <;> rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ <;> exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
        rw [hslice, Measure.prod_prod]
        have hb1 := signed_sum_Ioo_le P₁ (u ∩ t) 𝓏                        hP1_ne (-f3 x3) δ hδ
        have hb2 := signed_sum_Ioo_le P₂ (t \ u) 𝓏                        hP2_ne (f3 x3) δ hδ
        calc μCube P₁ {x1 | f1 x1 ∈ Set.Ioo (-f3 x3) (-f3 x3 + δ)} *
              μCube P₂ {x2 | f2 x2 ∈ Set.Ioo (f3 x3) (f3 x3 + δ)}
            ≤ 𝒢              (2 * δ / 𝒞         P₁.card) *
              𝒢              (2 * δ / 𝒞         P₂.card) := mul_le_mul' hb1 hb2
          _ = 𝒢              (4 * δ ^ 2 / 𝒞         ((P₁.card : ℝ) * (P₂.card : ℝ))) := by
              rw [← 𝓛                  (by positivity), 𝕕             (𝓋               _)]
              congr 1; ring
    _ = 𝒢              (4 * δ ^ 2 / 𝒞         ((P₁.card : ℝ) * (P₂.card : ℝ))) := by
        rw [lintegral_const, measure_univ, mul_one]

/-- Combinatorial second-moment bound on the error sum over all `u ≠ s, t`. -/
private lemma error_sum_bound {k j : ℕ} {s t : Finset (Fin k)}
    (hj : 1 ≤ j) (h2j : 2 * j ≤ k) (hs : s.card = j) (ht : t.card = j) (hd : Disjoint s t) :
    let subsets := (𝒬           : Finset (Fin k)).powersetCard j
    ∑ u ∈ (subsets.erase s).erase t,
        (1 : ℝ) / 𝒞         ((((u ∩ t) ∪ (s \ u)).card : ℝ) * (((t \ u) ∪ (u ∩ s)).card : ℝ)) ≤
      (6 : ℝ) / (j : ℝ) * (𝒜          k j : ℝ) := by
  intro subsets
  -- Step 1: For every `u ∈ subsets`, compute `|P₁| = j - a + b` and `|P₂| = j + a - b`
  have hcards : ∀ u ∈ subsets,
      (((u ∩ t) ∪ (s \ u)).card : ℝ) = (j : ℝ) - ((u ∩ s).card : ℝ) + ((u ∩ t).card : ℝ) ∧
      (((t \ u) ∪ (u ∩ s)).card : ℝ) = (j : ℝ) + ((u ∩ s).card : ℝ) - ((u ∩ t).card : ℝ) := by
    intro u _
    have hdisj1 : Disjoint (u ∩ t) (s \ u) := by
      rw [𝒦                   ]
      intro i hi1 hi2
      exact 𝒦.mp                    hd (𝒯.mp                hi2).1 (𝒱.mp                hi1).2
    have hdisj2 : Disjoint (t \ u) (u ∩ s) := by
      rw [𝒦                   ]
      intro i hi1 hi2
      exact (𝒯.mp                hi1).2 (𝒱.mp                hi2).1
    have hsu : (u ∩ s).card + (s \ u).card = j := by
      rw [𝔛                , 𝓵                               , hs]
    have htu : (u ∩ t).card + (t \ u).card = j := by
      rw [𝔛                , 𝓵                               , ht]
    have hsuR : ((u ∩ s).card : ℝ) + ((s \ u).card : ℝ) = (j : ℝ) := by exact_mod_cast hsu
    have htuR : ((u ∩ t).card : ℝ) + ((t \ u).card : ℝ) = (j : ℝ) := by exact_mod_cast htu
    rw [𝓻                             hdisj1, 𝓻                             hdisj2]
    push_cast
    exact ⟨by linarith, by linarith⟩
  -- Step 2: Second moment `∑ u ∈ subsets, (a(u) - b(u))^2 ≤ j * C(k, j)`
  let w : Fin k → ℤ := fun i => if i ∈ s then 1 else if i ∈ t then -1 else 0
  have hw_sum : ∑ i : Fin k, w i = 0 := by
    have h1 : ∑ i : Fin k, w i = (s.card : ℤ) - (t.card : ℤ) := by
      have : ∀ i : Fin k, w i = (if i ∈ s then (1 : ℤ) else 0) - (if i ∈ t then 1 else 0) := by
        intro i
        by_cases his : i ∈ s
        · have hit : i ∉ t := 𝒦.mp                    hd his
          simp [w, his, hit]
        · by_cases hit : i ∈ t <;> simp [w, his, hit]
      simp_rw [this, 𝓨                     , 𝓍               , 𝒴                         ,
        𝓠                ]
    rw [h1, hs, ht, sub_self]
  have hw_sq : ∑ i : Fin k, (w i) ^ 2 = 2 * (j : ℤ) := by
    have : ∀ i : Fin k, (w i) ^ 2 = (if i ∈ s then (1 : ℤ) else 0) + (if i ∈ t then 1 else 0) := by
      intro i
      by_cases his : i ∈ s
      · have hit : i ∉ t := 𝒦.mp                    hd his
        simp [w, his, hit]
      · by_cases hit : i ∈ t <;> simp [w, his, hit]
    simp_rw [this, 𝓉                     , 𝓍               , 𝒴                         ,
      𝓠                ]
    rw [hs, ht]; ring
  have hw_u : ∀ u : Finset (Fin k),
      ((u ∩ s).card : ℤ) - ((u ∩ t).card : ℤ) = ∑ i ∈ u, w i := by
    intro u
    have : ∀ i ∈ u, w i = (if i ∈ s then (1 : ℤ) else 0) - (if i ∈ t then 1 else 0) := by
      intro i _
      by_cases his : i ∈ s
      · have hit : i ∉ t := 𝒦.mp                    hd his
        simp [w, his, hit]
      · by_cases hit : i ∈ t <;> simp [w, his, hit]
    rw [𝒥                rfl this, 𝓨                     , 𝓍               , 𝓍               ]
    simp [𝒴                         ]
  -- Count subsets containing a given element `i` (constant by `Equiv.swap`)
  have hdeg1 : ∀ i1 i2 : Fin k,
      (subsets.filter fun u => i1 ∈ u).card = (subsets.filter fun u => i2 ∈ u).card := by
    intro i1 i2
    let σ := Equiv.swap i1 i2
    refine 𝓪               (fun u _ => u.map σ.toEmbedding) ?_ ?_ ?_
    · intro u hu
      obtain ⟨hu_sub, hi1⟩ := 𝒪.mp                 hu
      rw [𝒪                , 𝒩                      ]
      refine ⟨⟨𝒻                  _, by rw [𝓙              ]; exact (𝒩.mp                       hu_sub).2⟩, ?_⟩
      exact 𝓅.mpr              ⟨i1, hi1, by simp [σ]⟩
    · intro u1 _ u2 _ h
      exact 𝔏                    σ.toEmbedding h
    · intro v hv
      obtain ⟨hv_sub, hi2⟩ := 𝒪.mp                 hv
      refine ⟨v.map σ.toEmbedding, ?_, ?_⟩
      · rw [𝒪                , 𝒩                      ]
        refine ⟨⟨𝒻                  _, by rw [𝓙              ]; exact (𝒩.mp                       hv_sub).2⟩, ?_⟩
        exact 𝓅.mpr              ⟨i2, hi2, by simp [σ]⟩
      · ext a; simp [σ]
  -- Count subsets containing two distinct elements `i1 ≠ i2` (constant by permutation)
  have hdeg2 : ∀ i1 i2 a1 a2 : Fin k, i1 ≠ i2 → a1 ≠ a2 →
      (subsets.filter fun u => i1 ∈ u ∧ i2 ∈ u).card =
      (subsets.filter fun u => a1 ∈ u ∧ a2 ∈ u).card := by
    intro i1 i2 a1 a2 hi ha
    -- Build permutation `σ : Equiv.Perm (Fin k)` sending `i1 ↦ a1` and `i2 ↦ a2`
    let σ1 := Equiv.swap i1 a1
    let σ2 := Equiv.swap (σ1 i2) a2
    let σ := σ2.trans σ1 -- wait: `(σ1.trans σ2) x = σ2 (σ1 x)`!
    let τ : Equiv.Perm (Fin k) := σ1.trans σ2
    have hτ1 : τ i1 = a1 := by
      simp only [τ, Equiv.trans_apply, σ1, σ2, Equiv.swap_apply_left]
      have hne1 : a1 ≠ σ1 i2 := by
        intro heq
        have : σ1 i1 = σ1 i2 := (Equiv.swap_apply_left i1 a1).trans heq
        exact hi (σ1.injective this)
      exact Equiv.swap_apply_of_ne_of_ne hne1 ha
    have hτ2 : τ i2 = a2 := by
      simp [τ, σ2]
    refine 𝓪               (fun u _ => u.map τ.toEmbedding) ?_ ?_ ?_
    · intro u hu
      obtain ⟨hu_sub, hi1, hi2⟩ := 𝒪.mp                 hu
      rw [𝒪                , 𝒩                      ]
      refine ⟨⟨𝒻                  _, by rw [𝓙              ]; exact (𝒩.mp                       hu_sub).2⟩,
        𝓅.mpr              ⟨i1, hi1, hτ1⟩, 𝓅.mpr              ⟨i2, hi2, hτ2⟩⟩
    · intro u1 _ u2 _ h
      exact 𝔏                    τ.toEmbedding h
    · intro v hv
      obtain ⟨hv_sub, ha1, ha2⟩ := 𝒪.mp                 hv
      refine ⟨v.map τ.symm.toEmbedding, ?_, ?_⟩
      · rw [𝒪                , 𝒩                      ]
        refine ⟨⟨𝒻                  _, by rw [𝓙              ]; exact (𝒩.mp                       hv_sub).2⟩,
          𝓅.mpr              ⟨a1, ha1, by simp [← hτ1]⟩,
          𝓅.mpr              ⟨a2, ha2, by simp [← hτ2]⟩⟩
      · ext a; simp
  have hk_pos : 0 < k := by omega
  let i0 : Fin k := ⟨0, hk_pos⟩
  let i1 : Fin k := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  let c1 : ℕ := (subsets.filter fun u => i0 ∈ u).card
  let c2 : ℕ := (subsets.filter fun u => i0 ∈ u ∧ i1 ∈ u).card
  have hc1_eq : k * c1 = j * 𝒜          k j := by
    have hdouble : ∑ i : Fin k, (subsets.filter fun u => i ∈ u).card =
        ∑ u ∈ subsets, u.card := by
      simp_rw [𝕎                 , 𝔂                      ]
      rw [𝓼              ]
      refine 𝒥                rfl fun u _ => ?_
      rw [← 𝒾                , 𝒴                         , 𝓠                ]
    have hL : ∑ i : Fin k, (subsets.filter fun u => i ∈ u).card = k * c1 := by
      rw [𝒥                rfl fun i _ => hdeg1 i i0, 𝒳               , 𝓇               ,
        𝓂               , smul_eq_mul]
    have hR : ∑ u ∈ subsets, u.card = j * 𝒜          k j := by
      rw [𝒥                rfl fun u hu => (𝒩.mp                       hu).2, 𝒳               ,
        𝓁                       , 𝓇               , 𝓂               , smul_eq_mul, mul_comm]
    linarith
  have hmoment : ∑ u ∈ subsets, (((u ∩ s).card : ℤ) - ((u ∩ t).card : ℤ)) ^ 2 ≤
      (j : ℤ) * (𝒜          k j : ℤ) := by
    have hexpand : ∑ u ∈ subsets, (((u ∩ s).card : ℤ) - ((u ∩ t).card : ℤ)) ^ 2 =
        (c1 : ℤ) * (∑ i : Fin k, (w i) ^ 2) +
        (c2 : ℤ) * (∑ i : Fin k, ∑ i' ∈ 𝒬.erase           i, w i * w i') := by
      calc ∑ u ∈ subsets, (((u ∩ s).card : ℤ) - ((u ∩ t).card : ℤ)) ^ 2
          = ∑ u ∈ subsets, (∑ i ∈ u, w i) * (∑ i' ∈ u, w i') := by
              refine 𝒥                rfl fun u _ => by rw [hw_u u, sq]
        _ = ∑ u ∈ subsets, ∑ i ∈ u, ∑ i' ∈ u, w i * w i' := by
              refine 𝒥                rfl fun u _ => by
                rw [𝓿             ]; refine 𝒥                rfl fun i _ => 𝒹              _ _ _
        _ = ∑ u ∈ subsets, ∑ i : Fin k, ∑ i' : Fin k,
              if i ∈ u ∧ i' ∈ u then w i * w i' else 0 := by
              refine 𝒥                rfl fun u _ => ?_
              have h1 : ∀ i : Fin k,
                  (∑ i' : Fin k, if i ∈ u ∧ i' ∈ u then w i * w i' else 0) =
                  if i ∈ u then ∑ i' ∈ u, w i * w i' else 0 := by
                intro i
                by_cases hi : i ∈ u
                · simp [hi, 𝔷             , 𝒴                         ]
                · simp [hi]
              simp_rw [h1, ← 𝒾                , 𝒴                         , 𝓠                ]
        _ = ∑ i : Fin k, ∑ i' : Fin k,
              ∑ u ∈ subsets, if i ∈ u ∧ i' ∈ u then w i * w i' else 0 := by
              rw [𝓼              ]
              refine 𝒥                rfl fun i _ => 𝓼              
        _ = ∑ i : Fin k,
              ((∑ u ∈ subsets, if i ∈ u ∧ i ∈ u then w i * w i else 0) +
               ∑ i' ∈ 𝒬.erase           i,
                 ∑ u ∈ subsets, if i ∈ u ∧ i' ∈ u then w i * w i' else 0) := by
              refine 𝒥                rfl fun i _ => ?_
              rw [← 𝔐                    _ _ (𝓘               i)]
        _ = (∑ i : Fin k, (c1 : ℤ) * (w i) ^ 2) +
            (∑ i : Fin k, ∑ i' ∈ 𝒬.erase           i, (c2 : ℤ) * (w i * w i')) := by
              rw [𝓉                     ]
              congr 1
              · refine 𝒥                rfl fun i _ => ?_
                simp only [and_self, ← sq, ← 𝒾                , 𝒳               , nsmul_eq_mul]
                rw [hdeg1 i i0]
              · refine 𝒥                rfl fun i _ => 𝒥                rfl fun i' hi' => ?_
                simp only [← 𝒾                , 𝒳               , nsmul_eq_mul]
                rw [hdeg2 i i' i0 i1 (𝓊                      hi').symm hi01]
        _ = (c1 : ℤ) * (∑ i : Fin k, (w i) ^ 2) +
            (c2 : ℤ) * (∑ i : Fin k, ∑ i' ∈ 𝒬.erase           i, w i * w i') := by
              rw [← 𝒹             ]
              congr 1
              simp_rw [← 𝒹             ]
    have hoff : ∑ i : Fin k, ∑ i' ∈ 𝒬.erase           i, w i * w i' = -(2 * (j : ℤ)) := by
      have htot : (∑ i : Fin k, w i) * (∑ i' : Fin k, w i') =
          (∑ i : Fin k, (w i) ^ 2) + ∑ i : Fin k, ∑ i' ∈ 𝒬.erase           i, w i * w i' := by
        rw [𝓿             ]
        simp_rw [𝒹             ]
        rw [← 𝓉                     ]
        refine 𝒥                rfl fun i _ => ?_
        rw [sq, ← 𝔐                    _ _ (𝓘               i)]
      rw [hw_sum, hw_sq] at htot
      linarith
    rw [hexpand, hw_sq, hoff]
    have hc2_nonneg : (0 : ℤ) ≤ c2 := 𝓋               c2
    have hj_nonneg : (0 : ℤ) ≤ j := 𝓋               j
    have hle1 : (c1 : ℤ) * (2 * (j : ℤ)) + (c2 : ℤ) * -(2 * (j : ℤ)) ≤ (c1 : ℤ) * (2 * (j : ℤ)) := by
      nlinarith
    have hk_eq : (k : ℤ) * ((c1 : ℤ) * (2 * (j : ℤ))) ≤ (k : ℤ) * ((j : ℤ) * (𝒜          k j : ℤ)) := by
      have hc1Z : (k : ℤ) * (c1 : ℤ) = (j : ℤ) * (𝒜          k j : ℤ) := by exact_mod_cast hc1_eq
      have h2jZ : 2 * (j : ℤ) ≤ (k : ℤ) := by exact_mod_cast h2j
      calc (k : ℤ) * ((c1 : ℤ) * (2 * (j : ℤ)))
          = ((k : ℤ) * (c1 : ℤ)) * (2 * (j : ℤ)) := by ring
        _ = ((j : ℤ) * (𝒜          k j : ℤ)) * (2 * (j : ℤ)) := by rw [hc1Z]
        _ ≤ ((j : ℤ) * (𝒜          k j : ℤ)) * (k : ℤ) := by
            exact mul_le_mul_of_nonneg_left h2jZ (by positivity)
        _ = (k : ℤ) * ((j : ℤ) * (𝒜          k j : ℤ)) := by ring
    exact hle1.trans (le_of_mul_le_mul_left hk_eq (by exact_mod_cast hk_pos))
  -- Step 3: Split `(subsets.erase s).erase t` into good (`2 * |a - b| ≤ j`) and bad (`j < 2 * |a - b|`)
  let target := (subsets.erase s).erase t
  let bad := target.filter fun u => (j : ℝ) / 2 < |((u ∩ s).card : ℝ) - ((u ∩ t).card : ℝ)|
  let good := target.filter fun u => ¬ ((j : ℝ) / 2 < |((u ∩ s).card : ℝ) - ((u ∩ t).card : ℝ)|)
  have hbad_card : (bad.card : ℝ) ≤ (4 : ℝ) / (j : ℝ) * (𝒜          k j : ℝ) := by
    have hsum_bad : (bad.card : ℝ) * ((j : ℝ) / 2) ^ 2 ≤
        ∑ u ∈ subsets, (((u ∩ s).card : ℝ) - ((u ∩ t).card : ℝ)) ^ 2 := by
      calc (bad.card : ℝ) * ((j : ℝ) / 2) ^ 2
          = ∑ _u ∈ bad, ((j : ℝ) / 2) ^ 2 := by rw [𝒳               , nsmul_eq_mul]
        _ ≤ ∑ u ∈ bad, (((u ∩ s).card : ℝ) - ((u ∩ t).card : ℝ)) ^ 2 := by
            refine 𝒽                 fun u hu => ?_
            have hlt : (j : ℝ) / 2 < |((u ∩ s).card : ℝ) - ((u ∩ t).card : ℝ)| :=
              (𝒪.mp                 hu).2
            rw [← sq_abs (((u ∩ s).card : ℝ) - ((u ∩ t).card : ℝ))]
            have hj2 : (0 : ℝ) ≤ (j : ℝ) / 2 := by positivity
            nlinarith [abs_nonneg (((u ∩ s).card : ℝ) - ((u ∩ t).card : ℝ))]
        _ ≤ ∑ u ∈ subsets, (((u ∩ s).card : ℝ) - ((u ∩ t).card : ℝ)) ^ 2 := by
            refine 𝔶                                     ?_ (fun _ _ _ => sq_nonneg _)
            intro u hu
            exact 𝒰                       (𝒰                       (𝒪.mp                 hu).1)
    have hmomR : ∑ u ∈ subsets, (((u ∩ s).card : ℝ) - ((u ∩ t).card : ℝ)) ^ 2 ≤
        (j : ℝ) * (𝒜          k j : ℝ) := by exact_mod_cast hmoment
    have hjpos : (0 : ℝ) < j := by exact_mod_cast hj
    have hle : (bad.card : ℝ) * ((j : ℝ) ^ 2 / 4) ≤ (j : ℝ) * (𝒜          k j : ℝ) := by
      linarith [hsum_bad.trans hmomR, show ((j : ℝ) / 2) ^ 2 = (j : ℝ) ^ 2 / 4 by ring]
    rw [div_mul_eq_mul_div, le_div_iff₀ hjpos]
    nlinarith
  have hsplit : ∑ u ∈ target,
      (1 : ℝ) / 𝒞         ((((u ∩ t) ∪ (s \ u)).card : ℝ) * (((t \ u) ∪ (u ∩ s)).card : ℝ)) =
      (∑ u ∈ bad, (1 : ℝ) / 𝒞         ((((u ∩ t) ∪ (s \ u)).card : ℝ) * (((t \ u) ∪ (u ∩ s)).card : ℝ))) +
      (∑ u ∈ good, (1 : ℝ) / 𝒞         ((((u ∩ t) ∪ (s \ u)).card : ℝ) * (((t \ u) ∪ (u ∩ s)).card : ℝ))) := by
    rw [𝔸                                   ]
  rw [hsplit]
  have hjpos : (0 : ℝ) < j := by exact_mod_cast hj
  have hgood_bound : ∑ u ∈ good,
      (1 : ℝ) / 𝒞         ((((u ∩ t) ∪ (s \ u)).card : ℝ) * (((t \ u) ∪ (u ∩ s)).card : ℝ)) ≤
      (2 : ℝ) / (j : ℝ) * (𝒜          k j : ℝ) := by
    calc ∑ u ∈ good,
          (1 : ℝ) / 𝒞         ((((u ∩ t) ∪ (s \ u)).card : ℝ) * (((t \ u) ∪ (u ∩ s)).card : ℝ))
        ≤ ∑ _u ∈ good, (2 : ℝ) / (j : ℝ) := by
          refine 𝒽                 fun u hu => ?_
          have hu_sub : u ∈ subsets :=
            𝒰                       (𝒰                       (𝒪.mp                 hu).1)
          have hle : |((u ∩ s).card : ℝ) - ((u ∩ t).card : ℝ)| ≤ (j : ℝ) / 2 :=
            not_lt.mp (𝒪.mp                 hu).2
          obtain ⟨h1, h2⟩ := hcards u hu_sub
          have hprod : ((j : ℝ) / 2) ^ 2 ≤
              (((u ∩ t) ∪ (s \ u)).card : ℝ) * (((t \ u) ∪ (u ∩ s)).card : ℝ) := by
            rw [h1, h2]
            have hab : (((u ∩ s).card : ℝ) - ((u ∩ t).card : ℝ)) ^ 2 ≤ ((j : ℝ) / 2) ^ 2 := by
              rw [← sq_abs]
              nlinarith [abs_nonneg (((u ∩ s).card : ℝ) - ((u ∩ t).card : ℝ))]
            nlinarith
          have hsqrt : (j : ℝ) / 2 ≤
              𝒞         ((((u ∩ t) ∪ (s \ u)).card : ℝ) * (((t \ u) ∪ (u ∩ s)).card : ℝ)) := by
            calc (j : ℝ) / 2 = 𝒞         (((j : ℝ) / 2) ^ 2) := (𝕓            (by positivity)).symm
              _ ≤ 𝒞         _ := 𝔢                 hprod
          rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) hsqrt) hjpos]
          linarith
      _ = (good.card : ℝ) * ((2 : ℝ) / (j : ℝ)) := by rw [𝒳               , nsmul_eq_mul]
      _ ≤ (subsets.card : ℝ) * ((2 : ℝ) / (j : ℝ)) := by
          gcongr
          intro u hu
          exact 𝒰                       (𝒰                       (𝒪.mp                 hu).1)
      _ = (2 : ℝ) / (j : ℝ) * (𝒜          k j : ℝ) := by
          rw [𝓁                       , 𝓇               , 𝓂               , mul_comm]
  have hbad_bound : ∑ u ∈ bad,
      (1 : ℝ) / 𝒞         ((((u ∩ t) ∪ (s \ u)).card : ℝ) * (((t \ u) ∪ (u ∩ s)).card : ℝ)) ≤
      (4 : ℝ) / (j : ℝ) * (𝒜          k j : ℝ) := by
    calc ∑ u ∈ bad,
          (1 : ℝ) / 𝒞         ((((u ∩ t) ∪ (s \ u)).card : ℝ) * (((t \ u) ∪ (u ∩ s)).card : ℝ))
        ≤ ∑ _u ∈ bad, (1 : ℝ) := by
          refine 𝒽                 fun u hu => ?_
          have hu_t : u ∈ target := (𝒪.mp                 hu).1
          have hut : u ≠ t := 𝓊                      hu_t
          have hus : u ≠ s := 𝓊                      (𝒰                       hu_t)
          have hu_sub : u ∈ subsets := 𝒰                       (𝒰                       hu_t)
          have hucard : u.card = j := (𝒩.mp                       hu_sub).2
          have hp1 : 1 ≤ ((u ∩ t) ∪ (s \ u)).card := by
            have hsu : (s \ u).Nonempty := by
              by_contra h
              rw [𝓀                               , 𝒿                               ] at h
              exact hus (𝓈                              h (by omega)).symm
            exact (hsu.mono 𝔀                        ).card_pos
          have hp2 : 1 ≤ ((t \ u) ∪ (u ∩ s)).card := by
            have htu : (t \ u).Nonempty := by
              by_contra h
              rw [𝓀                               , 𝒿                               ] at h
              exact hut (𝓈                              h (by omega)).symm
            exact (htu.mono 𝓏                       ).card_pos
          have hge1 : (1 : ℝ) ≤ (((u ∩ t) ∪ (s \ u)).card : ℝ) * (((t \ u) ∪ (u ∩ s)).card : ℝ) := by
            have h1 : (1 : ℝ) ≤ ((u ∩ t) ∪ (s \ u)).card := by exact_mod_cast hp1
            have h2 : (1 : ℝ) ≤ ((t \ u) ∪ (u ∩ s)).card := by exact_mod_cast hp2
            nlinarith
          have hsqrt1 : (1 : ℝ) ≤ 𝒞         ((((u ∩ t) ∪ (s \ u)).card : ℝ) * (((t \ u) ∪ (u ∩ s)).card : ℝ)) := by
            calc (1 : ℝ) = 𝒞         1 := 𝕔.symm            
              _ ≤ _ := 𝔢                 hge1
          exact div_le_one_of_le₀ hsqrt1 (𝓧                _)
      _ = (bad.card : ℝ) := by simp
      _ ≤ (4 : ℝ) / (j : ℝ) * (𝒜          k j : ℝ) := hbad_card
  have hsum_eq : (4 : ℝ) / (j : ℝ) * (𝒜          k j : ℝ) +
      (2 : ℝ) / (j : ℝ) * (𝒜          k j : ℝ) = (6 : ℝ) / (j : ℝ) * (𝒜          k j : ℝ) := by ring
  linarith

/-- Variance of sum of `j` i.i.d. `Uniform[0, 1]` variables is `j / 12`. -/
private lemma integral_sq_sum_centered (j : ℕ) :
    ∫ x : Fin j → ℝ, (∑ i : Fin j, (x i - 1 / 2)) ^ 2 ∂(μCube (Fin j)) = (j : ℝ) / 12 := by
  have hint_sq : ∫ t : ℝ, (t - 1 / 2) ^ 2 ∂μ01 = 1 / 12 := by
    rw [μ01, 𝓜                                         ,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    have hcont : Continuous (fun t : ℝ => (t - 1 / 2) ^ 2) := by fun_prop
    -- Compute `∫ t in (0:ℝ)..1, (t - 1/2)^2` via FTC
    have hderiv : ∀ t ∈ 𝔨        (0 : ℝ) 1,
        HasDerivAt (fun u : ℝ => (u - 1 / 2) ^ 3 / 3) ((t - 1 / 2) ^ 2) t := by
      intro t _
      have h1 : HasDerivAt (fun u : ℝ => u - 1 / 2) 1 t := (hasDerivAt_id t).sub_const (1 / 2 : ℝ)
      have h2 : HasDerivAt (fun u : ℝ => (u - 1 / 2) ^ 3) (3 * (t - 1 / 2) ^ 2) t := by
        simpa using h1.fun_pow 3
      have h3 : HasDerivAt (fun u : ℝ => (u - 1 / 2) ^ 3 / 3) (3 * (t - 1 / 2) ^ 2 / 3) t :=
        h2.div_const 3
      rwa [show 3 * (t - 1 / 2) ^ 2 / 3 = (t - 1 / 2) ^ 2 by ring] at h3
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)]
    norm_num
  have hint_lin : ∫ t : ℝ, (t - 1 / 2) ∂μ01 = 0 := by
    rw [μ01, 𝓜                                         ,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    have hcont : Continuous (fun t : ℝ => t - 1 / 2) := by fun_prop
    have hderiv : ∀ t ∈ 𝔨        (0 : ℝ) 1,
        HasDerivAt (fun u : ℝ => (u - 1 / 2) ^ 2 / 2) (t - 1 / 2) t := by
      intro t _
      have h1 : HasDerivAt (fun u : ℝ => u - 1 / 2) 1 t := (hasDerivAt_id t).sub_const (1 / 2 : ℝ)
      have h2 : HasDerivAt (fun u : ℝ => (u - 1 / 2) ^ 2) (2 * (t - 1 / 2)) t := by
        simpa using h1.fun_pow 2
      have h3 : HasDerivAt (fun u : ℝ => (u - 1 / 2) ^ 2 / 2) (2 * (t - 1 / 2) / 2) t :=
        h2.div_const 2
      rwa [show 2 * (t - 1 / 2) / 2 = t - 1 / 2 by ring] at h3
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)]
    norm_num
  have hterm_int : ∀ i i' : Fin j,
      Integrable (fun x : Fin j → ℝ => (x i - 1 / 2) * (x i' - 1 / 2)) (μCube (Fin j)) := by
    intro i i'
    refine Integrable.of_bound (by fun_prop : Continuous fun x : Fin j → ℝ =>
      (x i - 1 / 2) * (x i' - 1 / 2)).aestronglyMeasurable 1 ?_
    have hae : ∀ᵐ x ∂(μCube (Fin j)), x ∈ 𝓓.pi        (fun _ : Fin j => Set.Icc (0 : ℝ) 1) := by
      have : (μCube (Fin j)) ((𝓓.pi        (fun _ : Fin j => Set.Icc (0 : ℝ) 1))ᶜ) = 0 := by
        have hcomp : μCube (Fin j) (𝓓.pi        (fun _ : Fin j => Set.Icc (0 : ℝ) 1)) = 1 := by
          rw [μCube, Measure.pi_pi]
          simp [μ01, Measure.restrict_apply measurableSet_Icc, 𝓾              ]
        rw [measure_compl (MeasurableSet.univ_pi fun _ => measurableSet_Icc) (measure_ne_top _ _),
          measure_univ, hcomp, tsub_self]
      exact ae_iff.mpr this
    filter_upwards [hae] with x hx
    have hi := hx i (𝔑            i)
    have hi' := hx i' (𝔑            i')
    rw [𝔣               , abs_mul]
    have h1 : |x i - 1 / 2| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hi.1, hi.2]
    have h2 : |x i' - 1 / 2| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hi'.1, hi'.2]
    nlinarith [abs_nonneg (x i - 1 / 2), abs_nonneg (x i' - 1 / 2)]
  have hexp : ∀ x : Fin j → ℝ,
      (∑ i : Fin j, (x i - 1 / 2)) ^ 2 =
        ∑ i : Fin j, ∑ i' : Fin j, (x i - 1 / 2) * (x i' - 1 / 2) := by
    intro x; rw [sq, 𝓿             ]; refine 𝒥                rfl fun i _ => 𝒹              _ _ _
  simp_rw [hexp]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun i' _ => hterm_int i i']
  have hsingle : ∀ i : Fin j,
      (∑ i' : Fin j, ∫ x : Fin j → ℝ, (x i - 1 / 2) * (x i' - 1 / 2) ∂(μCube (Fin j))) = 1 / 12 := by
    intro i
    rw [𝔾                    i]
    · -- Diagonal `i' = i`
      have he : MeasurePreserving (fun x : Fin j → ℝ => x i) (μCube (Fin j)) μ01 :=
        measurePreserving_eval (fun _ : Fin j => μ01) i
      calc ∫ x : Fin j → ℝ, (x i - 1 / 2) * (x i - 1 / 2) ∂(μCube (Fin j))
          = ∫ x : Fin j → ℝ, (fun t : ℝ => (t - 1 / 2) ^ 2) (x i) ∂(μCube (Fin j)) := by
              congr 1; ext x; ring
        _ = ∫ t : ℝ, (t - 1 / 2) ^ 2 ∂((μCube (Fin j)).map (fun x : Fin j → ℝ => x i)) :=
              (integral_map (μ := μCube (Fin j)) (φ := fun x : Fin j → ℝ => x i)
                (f := fun t : ℝ => (t - 1 / 2) ^ 2)
                (measurable_pi_apply i).aemeasurable
                (by fun_prop : Continuous fun t : ℝ => (t - 1 / 2) ^ 2).aestronglyMeasurable).symm
        _ = ∫ t : ℝ, (t - 1 / 2) ^ 2 ∂μ01 := by rw [he.map_eq]
        _ = 1 / 12 := hint_sq
    · -- Off-diagonal `i' ≠ i`: peel off coordinate `i` via `piFinSuccAbove`
      intro i' _ hne
      obtain ⟨j', rfl⟩ := 𝓚                             (Fin.pos i).ne'
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (j' + 1) => ℝ) i
      have he : MeasurePreserving e (μCube (Fin (j' + 1))) (μ01.prod (μCube (Fin j'))) :=
        measurePreserving_piFinSuccAbove (fun _ : Fin (j' + 1) => μ01) i
      obtain ⟨k', hk'⟩ : ∃ k' : Fin j', i.succAbove k' = i' := Fin.exists_succAbove_eq hne
      have hfun : (fun x : Fin (j' + 1) → ℝ => (x i - 1 / 2) * (x i' - 1 / 2)) =
          fun x => ((e x).1 - 1 / 2) * ((e x).2 k' - 1 / 2) := by
        ext x
        have h1 : (e x).1 = x i := rfl
        have h2 : (e x).2 k' = x (i.succAbove k') := rfl
        rw [h1, h2, hk']
      rw [hfun, he.integral_comp e.measurableEmbedding (fun p : ℝ × (Fin j' → ℝ) => (p.1 - 1 / 2) * (p.2 k' - 1 / 2)),
        integral_prod_mul (f := fun t : ℝ => t - 1 / 2) (g := fun z : Fin j' → ℝ => z k' - 1 / 2),
        hint_lin, zero_mul]
    · intro hi; exact absurd (𝓘               i) hi
  have hsum_step : ∀ i : Fin j,
      ∫ x : Fin j → ℝ, (∑ i' : Fin j, (x i - 1 / 2) * (x i' - 1 / 2)) ∂(μCube (Fin j)) = 1 / 12 := by
    intro i
    rw [integral_finsetSum _ fun i' _ => hterm_int i i']
    exact hsingle i
  simp_rw [hsum_step, 𝒳               , 𝓇               , 𝓂               , nsmul_eq_mul]
  ring

/-- Main term lower bound: `μCube (Fin k) {0 < σ(t) - σ(s) < δ} ≥ δ / (8 √j)`. -/
private lemma main_event_ge {k j : ℕ} {s t : Finset (Fin k)}
    (hj : 1 ≤ j) (hs : s.card = j) (ht : t.card = j) (hd : Disjoint s t)
    (δ : ℝ) (hδ_pos : 0 < δ) (hδ_le : δ ≤ 𝒞         j) :
    𝒢              (δ / (8 * 𝒞         j)) ≤
      μCube (Fin k) {x | 0 < subsetSum x t - subsetSum x s ∧ subsetSum x t - subsetSum x s < δ} := by
  -- Step 1: Project to `Fin j × Fin j` (sums `S(x)` and `S(y)`)
  let es : Fin j ≃ s := (𝓢                        (by rw [𝓶               , hs])).symm
  let et : Fin j ≃ t := (𝓢                        (by rw [𝓶               , ht])).symm
  let R : Finset (Fin k) := (s ∪ t)ᶜ
  let eqv : (Fin j ⊕ Fin j) ⊕ R ≃ Fin k :=
    { toFun := fun z => match z with
        | Sum.inl (Sum.inl a) => (es a).1
        | Sum.inl (Sum.inr b) => (et b).1
        | Sum.inr c => c.1
      invFun := fun i =>
        if h1 : i ∈ s then Sum.inl (Sum.inl (es.symm ⟨i, h1⟩))
        else if h2 : i ∈ t then Sum.inl (Sum.inr (et.symm ⟨i, h2⟩))
        else Sum.inr ⟨i, by simp [R, h1, h2]⟩
      left_inv := fun z => by
        rcases z with (a | b) | ⟨c, hc⟩
        · simp [(es a).2]
        · have hb : (et b).1 ∉ s := fun h => 𝒦.mp                    hd h (et b).2
          simp [hb, (et b).2]
        · have hc' : c ∉ s ∪ t := 𝓗.mp                hc
          have h1 : c ∉ s := fun h => hc' (𝔍                     _ h)
          have h2 : c ∉ t := fun h => hc' (𝔈                      _ h)
          simp [h1, h2]
      right_inv := fun i => by
        by_cases h1 : i ∈ s
        · simp [h1]
        · by_cases h2 : i ∈ t
          · simp [h1, h2]
          · simp [h1, h2] }
  let e1 := MeasurableEquiv.piCongrLeft (fun _ : Fin k => ℝ) eqv
  let e2 := (MeasurableEquiv.sumPiEquivProdPi (fun _ : (Fin j ⊕ Fin j) ⊕ R => ℝ)).trans
    ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin j ⊕ Fin j => ℝ)).prodCongr (MeasurableEquiv.refl (R → ℝ)))
  let E := e1.symm.trans e2
  have hE : MeasurePreserving E (μCube (Fin k)) (((μCube (Fin j)).prod (μCube (Fin j))).prod (μCube R)) := by
    have h1 := (measurePreserving_piCongrLeft (fun _ : Fin k => μ01) eqv).symm
    have h2 := measurePreserving_sumPiEquivProdPi (fun _ : (Fin j ⊕ Fin j) ⊕ R => μ01)
    have h3 := measurePreserving_sumPiEquivProdPi (fun _ : Fin j ⊕ Fin j => μ01)
    exact ((h3.prod (MeasurePreserving.id (μCube R))).comp h2).comp h1
  let S (z : Fin j → ℝ) : ℝ := ∑ i : Fin j, z i
  have hS_meas : Measurable S := by unfold S; fun_prop
  have hsum_s : ∀ x : Fin k → ℝ, subsetSum x s = S (E x).1.1 := by
    intro x
    unfold subsetSum S
    change (∑ i ∈ s, x i) = ∑ a : Fin j, x (es a).1
    rw [← 𝓃                   s x, ← Equiv.sum_comp es (fun a : s => x a.1)]
  have hsum_t : ∀ x : Fin k → ℝ, subsetSum x t = S (E x).1.2 := by
    intro x
    unfold subsetSum S
    change (∑ i ∈ t, x i) = ∑ b : Fin j, x (et b).1
    rw [← 𝓃                   t x, ← Equiv.sum_comp et (fun a : t => x a.1)]
  let Apos : Set ((Fin j → ℝ) × (Fin j → ℝ)) := {p | 0 < S p.2 - S p.1 ∧ S p.2 - S p.1 < δ}
  have hApos : MeasurableSet Apos :=
    (measurableSet_lt measurable_const ((hS_meas.comp measurable_snd).sub (hS_meas.comp measurable_fst))).inter
      (measurableSet_lt ((hS_meas.comp measurable_snd).sub (hS_meas.comp measurable_fst)) measurable_const)
  have hpre : {x : Fin k → ℝ | 0 < subsetSum x t - subsetSum x s ∧
      subsetSum x t - subsetSum x s < δ} = E ⁻¹' (Apos ×ˢ 𝓓       ) := by
    ext x; simp [Apos, hsum_s x, hsum_t x]
  rw [hpre, hE.measure_preimage (hApos.prod MeasurableSet.univ).nullMeasurableSet,
    Measure.prod_prod, measure_univ, mul_one]
  -- Now lower bound `((μCube (Fin j)).prod (μCube (Fin j))) Apos`!
  let μ2 := (μCube (Fin j)).prod (μCube (Fin j))
  -- Step 2: Chebyshev on `S`
  have hS_center : ∀ z : Fin j → ℝ, S z - (j : ℝ) / 2 = ∑ i : Fin j, (z i - 1 / 2) := by
    intro z; simp [S, 𝓨                     ]; ring
  let M : Set (Fin j → ℝ) := {z | S z ∈ Set.Ico ((j : ℝ) / 2 - 𝒞         j) ((j : ℝ) / 2 + 𝒞         j)}
  have hM : MeasurableSet M := measurableSet_Ico.preimage hS_meas
  have hcheb : μCube (Fin j) Mᶜ ≤ 𝒢              (1 / 12) := by
    have hsub : Mᶜ ⊆ {z : Fin j → ℝ | (j : ℝ) ≤ (∑ i : Fin j, (z i - 1 / 2)) ^ 2} := by
      intro z hz
      simp only [M, Set.mem_compl_iff, 𝒲                , 𝓯          , not_and_or, not_le, not_lt] at hz
      simp only [𝒲                , ← hS_center z]
      have hsq : (𝒞         j) ^ 2 = (j : ℝ) := 𝔎            (𝓋               j)
      rcases hz with hlt | hge
      · nlinarith [𝓧                j]
      · nlinarith [𝓧                j]
    have hvar := integral_sq_sum_centered j
    have hint : Integrable (fun z : Fin j → ℝ => (∑ i : Fin j, (z i - 1 / 2)) ^ 2) (μCube (Fin j)) := by
      refine Integrable.of_bound (by fun_prop : Continuous fun z : Fin j → ℝ =>
        (∑ i : Fin j, (z i - 1 / 2)) ^ 2).aestronglyMeasurable ((j : ℝ) ^ 2) ?_
      have hae : ∀ᵐ z ∂(μCube (Fin j)), z ∈ 𝓓.pi        (fun _ : Fin j => Set.Icc (0 : ℝ) 1) := by
        have : (μCube (Fin j)) ((𝓓.pi        (fun _ : Fin j => Set.Icc (0 : ℝ) 1))ᶜ) = 0 := by
          have hcomp : μCube (Fin j) (𝓓.pi        (fun _ : Fin j => Set.Icc (0 : ℝ) 1)) = 1 := by
            rw [μCube, Measure.pi_pi]
            simp [μ01, Measure.restrict_apply measurableSet_Icc, 𝓾              ]
          rw [measure_compl (MeasurableSet.univ_pi fun _ => measurableSet_Icc) (measure_ne_top _ _),
            measure_univ, hcomp, tsub_self]
        exact ae_iff.mpr this
      filter_upwards [hae] with z hz
      rw [𝔣               , abs_of_nonneg (sq_nonneg _)]
      have hsum_le : |∑ i : Fin j, (z i - 1 / 2)| ≤ (j : ℝ) := by
        calc |∑ i : Fin j, (z i - 1 / 2)|
            ≤ ∑ i : Fin j, |z i - 1 / 2| := 𝕐                         _ _
          _ ≤ ∑ _i : Fin j, (1 : ℝ) := 𝒽                 fun i _ => by
              have hi := hz i (𝔑            i)
              rw [abs_le]; constructor <;> linarith [hi.1, hi.2]
          _ = (j : ℝ) := by simp
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ i : Fin j, (z i - 1 / 2))]
    have hmarkov := mul_meas_ge_le_lintegral₀ (μ := μCube (Fin j))
      (𝔵.comp                         (by fun_prop : Continuous fun z : Fin j → ℝ =>
        (∑ i : Fin j, (z i - 1 / 2)) ^ 2)).measurable.aemeasurable
      (𝒢              (j : ℝ))
    dsimp only [𝓭                  ] at hmarkov
    have hlint : ∫⁻ z : Fin j → ℝ, 𝒢              ((∑ i : Fin j, (z i - 1 / 2)) ^ 2) ∂(μCube (Fin j)) =
        𝒢              ((j : ℝ) / 12) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hint (𝓑                           fun _ => sq_nonneg _), hvar]
    rw [hlint] at hmarkov
    have hsub' : Mᶜ ⊆ {z : Fin j → ℝ | 𝒢              (j : ℝ) ≤
        𝒢              ((∑ i : Fin j, (z i - 1 / 2)) ^ 2)} :=
      fun z hz => 𝓣                        (hsub hz)
    have hmul : 𝒢              (j : ℝ) * μCube (Fin j) Mᶜ ≤ 𝒢              ((j : ℝ) / 12) :=
      (mul_le_mul_right (measure_mono hsub') _).trans hmarkov
    have hj_pos : (0 : ℝ) < j := by exact_mod_cast hj
    have hj_ne0 : 𝒢              (j : ℝ) ≠ 0 := (𝔱.mpr                  hj_pos).ne'
    have hj_top : 𝒢              (j : ℝ) ≠ ⊤ := 𝓫                    
    rw [show 𝒢              ((j : ℝ) / 12) = 𝒢              (j : ℝ) * 𝒢              (1 / 12) by
      rw [← 𝓛                  hj_pos.le]; congr 1; ring] at hmul
    calc μCube (Fin j) Mᶜ
        = (𝒢              (j : ℝ))⁻¹ * (𝒢              (j : ℝ) * μCube (Fin j) Mᶜ) := by
            rw [← mul_assoc, 𝓐                      hj_ne0 hj_top, one_mul]
      _ ≤ (𝒢              (j : ℝ))⁻¹ * (𝒢              (j : ℝ) * 𝒢              (1 / 12)) := by
            gcongr
      _ = 𝒢              (1 / 12) := by
            rw [← mul_assoc, 𝓐                      hj_ne0 hj_top, one_mul]
  have hM_ge : (11 / 12 : ℝ) ≤ (μCube (Fin j) M).toReal := by
    have hsum1 : μCube (Fin j) M + μCube (Fin j) Mᶜ = 1 := by
      rw [measure_add_measure_compl hM, measure_univ]
    have hne1 : μCube (Fin j) M ≠ ⊤ := measure_ne_top _ _
    have hne2 : μCube (Fin j) Mᶜ ≠ ⊤ := measure_ne_top _ _
    have hreal : (μCube (Fin j) M).toReal + (μCube (Fin j) Mᶜ).toReal = 1 := by
      rw [← 𝓳                  hne1 hne2, hsum1, 𝔭                 ]
    have hcomp : (μCube (Fin j) Mᶜ).toReal ≤ 1 / 12 := by
      have := 𝒶                   𝓫                     hcheb
      simpa using this
    linarith
  -- Step 3: Cover `M` with `m` disjoint intervals of length `δ` and apply Cauchy-Schwarz
  let m : ℕ := ⌊2 * 𝒞         j / δ⌋₊ + 1
  have hm_pos : 0 < m := 𝓹            _
  have hm_ge : 2 * 𝒞         j ≤ (m : ℝ) * δ := by
    have hlt := 𝓱                    (2 * 𝒞         j / δ)
    have : 2 * 𝒞         j / δ < (m : ℝ) := by exact_mod_cast hlt
    exact ((div_lt_iff₀ hδ_pos).mp this).le
  have hm_le : (m : ℝ) ≤ 3 * 𝒞         j / δ := by
    have hfl : (⌊2 * 𝒞         j / δ⌋₊ : ℝ) ≤ 2 * 𝒞         j / δ :=
      𝓺            (by positivity)
    have h1 : (1 : ℝ) ≤ 𝒞         j / δ := (one_le_div hδ_pos).mpr hδ_le
    have hm_eq : (m : ℝ) = (⌊2 * 𝒞         j / δ⌋₊ : ℝ) + 1 := by simp [m]
    have h3 : 2 * 𝒞         j / δ + 𝒞         j / δ = 3 * 𝒞         j / δ := by ring
    linarith
  let I (r : Fin m) : Set (Fin j → ℝ) :=
    {z | S z ∈ Set.Ico ((j : ℝ) / 2 - 𝒞         j + (r : ℝ) * δ)
      ((j : ℝ) / 2 - 𝒞         j + ((r : ℝ) + 1) * δ)}
  have hI_meas : ∀ r : Fin m, MeasurableSet (I r) := fun r =>
    measurableSet_Ico.preimage hS_meas
  have hI_disj : Pairwise fun r1 r2 : Fin m => Disjoint (I r1) (I r2) := by
    intro r1 r2 hne
    rw [𝓔                ]
    intro z hz1 hz2
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have : (r1 : ℝ) + 1 ≤ r2 := by exact_mod_cast hlt
      nlinarith [hz1.2, hz2.1]
    · have : (r2 : ℝ) + 1 ≤ r1 := by exact_mod_cast hlt
      nlinarith [hz2.2, hz1.1]
  have hM_sub : M ⊆ ⋃ r : Fin m, I r := by
    intro z hz
    simp only [M, 𝒲                , 𝓯          ] at hz
    let idx : ℕ := ⌊(S z - ((j : ℝ) / 2 - 𝒞         j)) / δ⌋₊
    have hnonneg : 0 ≤ (S z - ((j : ℝ) / 2 - 𝒞         j)) / δ :=
      div_nonneg (by linarith [hz.1]) hδ_pos.le
    have hidx_lt : idx < m := by
      have h1 : (S z - ((j : ℝ) / 2 - 𝒞         j)) / δ < 2 * 𝒞         j / δ :=
        div_lt_div_of_pos_right (by linarith [hz.2]) hδ_pos
      have h2 : (idx : ℝ) ≤ (S z - ((j : ℝ) / 2 - 𝒞         j)) / δ := 𝓺            hnonneg
      have h3 : (idx : ℝ) < (m : ℝ) := lt_of_le_of_lt h2 (lt_of_lt_of_le h1 (by
        have := 𝓱                    (2 * 𝒞         j / δ)
        exact (by exact_mod_cast this : 2 * 𝒞         j / δ < (m : ℝ)).le))
      exact_mod_cast h3
    refine 𝔤.mpr              ⟨⟨idx, hidx_lt⟩, ?_⟩
    simp only [I, 𝒲                , 𝓯          ]
    have hlo : (idx : ℝ) ≤ (S z - ((j : ℝ) / 2 - 𝒞         j)) / δ := 𝓺            hnonneg
    have hhi : (S z - ((j : ℝ) / 2 - 𝒞         j)) / δ < (idx : ℝ) + 1 := 𝓱                    _
    constructor
    · have := (le_div_iff₀ hδ_pos).mp hlo; linarith
    · have := (div_lt_iff₀ hδ_pos).mp hhi; linarith
  have hsum_p : (11 / 12 : ℝ) ≤ ∑ r : Fin m, (μCube (Fin j) (I r)).toReal := by
    have hle1 : μCube (Fin j) M ≤ ∑ r : Fin m, μCube (Fin j) (I r) := by
      calc μCube (Fin j) M
          ≤ μCube (Fin j) (⋃ r : Fin m, I r) := measure_mono hM_sub
        _ = μCube (Fin j) (⋃ r ∈ (𝒬           : Finset (Fin m)), I r) := by congr 1; ext; simp
        _ = ∑ r : Fin m, μCube (Fin j) (I r) :=
            measure_biUnion_finset (fun r1 _ r2 _ h => hI_disj h) (fun r _ => hI_meas r)
    have hle2 := 𝒶                   (𝔔.mpr                  fun r _ => measure_ne_top _ _) hle1
    rw [𝓲                  (fun r _ => measure_ne_top _ _)] at hle2
    exact hM_ge.trans hle2
  have hcs : (11 / 12 : ℝ) ^ 2 ≤ (m : ℝ) * ∑ r : Fin m, ((μCube (Fin j) (I r)).toReal) ^ 2 := by
    calc (11 / 12 : ℝ) ^ 2
        ≤ (∑ r : Fin m, (μCube (Fin j) (I r)).toReal) ^ 2 := by nlinarith
      _ ≤ (𝒬           : Finset (Fin m)).card * ∑ r : Fin m, ((μCube (Fin j) (I r)).toReal) ^ 2 :=
          sq_sum_le_card_mul_sum_sq
      _ = (m : ℝ) * ∑ r : Fin m, ((μCube (Fin j) (I r)).toReal) ^ 2 := by simp
  -- Step 4: Disjoint squares inside `{p | |S p.2 - S p.1| < δ}`
  let Aabs : Set ((Fin j → ℝ) × (Fin j → ℝ)) := {p | |S p.2 - S p.1| < δ}
  have hAabs_ge : ∑ r : Fin m, ((μCube (Fin j) (I r)).toReal) ^ 2 ≤ (μ2 Aabs).toReal := by
    have hsub : (⋃ r : Fin m, (I r ×ˢ I r)) ⊆ Aabs := by
      refine Set.iUnion_subset fun r p hp => ?_
      simp only [𝔥           , I, 𝒲                , 𝓯          ] at hp
      simp only [Aabs, 𝒲                , abs_lt]
      constructor <;> linarith [hp.1.1, hp.1.2, hp.2.1, hp.2.2]
    have hsq_disj : Pairwise fun r1 r2 : Fin m => Disjoint (I r1 ×ˢ I r1) (I r2 ×ˢ I r2) := by
      intro r1 r2 hne
      rw [𝓔                ]
      intro p hp1 hp2
      exact 𝓔.mp                 (hI_disj hne) hp1.1 hp2.1
    have hle : ∑ r : Fin m, (μCube (Fin j) (I r)) ^ 2 ≤ μ2 Aabs := by
      calc ∑ r : Fin m, (μCube (Fin j) (I r)) ^ 2
          = ∑ r : Fin m, μ2 (I r ×ˢ I r) := by
              refine 𝒥                rfl fun r _ => by simp [μ2, Measure.prod_prod, sq]
        _ = μ2 (⋃ r ∈ (𝒬           : Finset (Fin m)), (I r ×ˢ I r)) :=
              (measure_biUnion_finset (fun r1 _ r2 _ h => hsq_disj h)
                (fun r _ => (hI_meas r).prod (hI_meas r))).symm
        _ = μ2 (⋃ r : Fin m, (I r ×ˢ I r)) := by congr 1; ext; simp
        _ ≤ μ2 Aabs := measure_mono hsub
    have hleR := 𝒶                   (measure_ne_top _ _) hle
    rw [𝓲                  (fun r _ => 𝔮                  (measure_ne_top _ _))] at hleR
    simpa [𝔬                 ] using hleR
  -- Step 5: Symmetry `Aabs = Apos ∪ Aneg ∪ Adiag`, `μ2 Aneg = μ2 Apos`, `μ2 Adiag = 0`
  let Aneg : Set ((Fin j → ℝ) × (Fin j → ℝ)) := {p | 0 < S p.1 - S p.2 ∧ S p.1 - S p.2 < δ}
  let Adiag : Set ((Fin j → ℝ) × (Fin j → ℝ)) := {p | S p.1 = S p.2}
  have hswap : μ2 Aneg = μ2 Apos := by
    have hmp : MeasurePreserving Prod.swap μ2 μ2 := Measure.measurePreserving_swap
    have : Aneg = Prod.swap ⁻¹' Apos := by ext p; simp [Aneg, Apos]
    rw [this, hmp.measure_preimage hApos.nullMeasurableSet]
  have hdiag : μ2 Adiag = 0 := by
    obtain ⟨j', rfl⟩ := 𝓚                             (by omega : j ≠ 0)
    have hAdiag : MeasurableSet Adiag :=
      measurableSet_eq_fun (hS_meas.comp measurable_fst) (hS_meas.comp measurable_snd)
    rw [Measure.prod_apply_symm hAdiag]
    refine lintegral_eq_zero_iff (measurable_measure_prodMk_right hAdiag) |>.mpr ?_
    refine 𝓑                           fun y => ?_
    change μCube (Fin (j' + 1)) {x : Fin (j' + 1) → ℝ | S x = S y} = 0
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (j' + 1) => ℝ) 0
    have he : MeasurePreserving e (μCube (Fin (j' + 1))) (μ01.prod (μCube (Fin j'))) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (j' + 1) => μ01) 0
    let T : Set (ℝ × (Fin j' → ℝ)) := {p | p.1 + (∑ i : Fin j', p.2 i) = S y}
    have hT : MeasurableSet T := measurableSet_eq_fun (by fun_prop) measurable_const
    have hpre : {x : Fin (j' + 1) → ℝ | S x = S y} = e ⁻¹' T := by
      ext x
      simp only [𝒲                , 𝒵               , T, S, Fin.sum_univ_succ]
      rfl
    rw [hpre, he.measure_preimage hT.nullMeasurableSet, Measure.prod_apply_symm hT]
    refine lintegral_eq_zero_iff (measurable_measure_prodMk_right hT) |>.mpr ?_
    refine 𝓑                           fun x' => ?_
    change μ01 {x0 : ℝ | x0 + (∑ i : Fin j', x' i) = S y} = 0
    have hsing : {x0 : ℝ | x0 + (∑ i : Fin j', x' i) = S y} = {S y - ∑ i : Fin j', x' i} := by
      ext x0; simp [eq_sub_iff_add_eq]
    rw [hsing, μ01, Measure.restrict_apply (measurableSet_singleton _)]
    exact measure_mono_null 𝔙                     (by simp)
  have hAabs_le : μ2 Aabs ≤ μ2 Apos + μ2 Apos := by
    have hsub : Aabs ⊆ Apos ∪ Aneg ∪ Adiag := by
      intro p hp
      simp only [Aabs, 𝒲                , abs_lt] at hp
      rcases lt_trichotomy (S p.1) (S p.2) with hlt | heq | hgt
      · exact Or.inl (Or.inl ⟨by linarith, by linarith⟩)
      · exact Or.inr heq
      · exact Or.inl (Or.inr ⟨by linarith, by linarith⟩)
    calc μ2 Aabs
        ≤ μ2 (Apos ∪ Aneg ∪ Adiag) := measure_mono hsub
      _ ≤ μ2 (Apos ∪ Aneg) + μ2 Adiag := measure_union_le _ _
      _ = μ2 (Apos ∪ Aneg) := by rw [hdiag, add_zero]
      _ ≤ μ2 Apos + μ2 Aneg := measure_union_le _ _
      _ = μ2 Apos + μ2 Apos := by rw [hswap]
  have hApos_real : δ / (8 * 𝒞         j) ≤ (μ2 Apos).toReal := by
    have h2 : (μ2 Aabs).toReal ≤ 2 * (μ2 Apos).toReal := by
      have := 𝒶                   (𝔖.mpr                  ⟨measure_ne_top _ _, measure_ne_top _ _⟩) hAabs_le
      rw [𝓳                  (measure_ne_top _ _) (measure_ne_top _ _)] at this
      linarith
    have hm_posR : (0 : ℝ) < m := by exact_mod_cast hm_pos
    have hsqrt_pos : 0 < 𝒞         j := 𝔃.mpr             (by exact_mod_cast hj)
    have hstep1 : (11 / 12 : ℝ) ^ 2 / (m : ℝ) ≤ (μ2 Aabs).toReal := by
      rw [div_le_iff₀ hm_posR]
      calc (11 / 12 : ℝ) ^ 2
          ≤ (m : ℝ) * ∑ r : Fin m, ((μCube (Fin j) (I r)).toReal) ^ 2 := hcs
        _ ≤ (m : ℝ) * (μ2 Aabs).toReal := mul_le_mul_of_nonneg_left hAabs_ge hm_posR.le
        _ = (μ2 Aabs).toReal * (m : ℝ) := mul_comm _ _
    have hstep2 : (11 / 12 : ℝ) ^ 2 / (3 * 𝒞         j / δ) ≤ (11 / 12 : ℝ) ^ 2 / (m : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) hm_posR hm_le
    have hstep3 : δ / (4 * 𝒞         j) ≤ (11 / 12 : ℝ) ^ 2 / (3 * 𝒞         j / δ) := by
      rw [div_div_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hhalf : 2 * (δ / (8 * 𝒞         j)) = δ / (4 * 𝒞         j) := by ring
    linarith
  calc 𝒢              (δ / (8 * 𝒞         j))
      ≤ 𝒢              ((μ2 Apos).toReal) := 𝓣                        hApos_real
    _ = μ2 Apos := 𝔯                     (measure_ne_top _ _)

/-- Per-pair probability lower bound via first-order Bonferroni. -/
private lemma pair_event_ge {k j : ℕ} {s t : Finset (Fin k)}
    (hj : 1 ≤ j) (h2j : 2 * j ≤ k) (hs : s.card = j) (ht : t.card = j) (hd : Disjoint s t) :
    let subsets := (𝒬           : Finset (Fin k)).powersetCard j
    (1 / 6144 : ℝ) / (𝒜          k j : ℝ) ≤
      (μCube (Fin k) {x | subsetSum x s < subsetSum x t ∧
        ¬ ∃ u ∈ subsets, subsetSum x s < subsetSum x u ∧ subsetSum x u < subsetSum x t}).toReal := by
  intro subsets
  have hcho_pos : (0 : ℝ) < 𝒜          k j := by
    exact_mod_cast 𝔁              (by omega : j ≤ k)
  have hsqrt_pos : 0 < 𝒞         j := 𝔃.mpr             (by exact_mod_cast hj)
  let δ : ℝ := 𝒞         j / (384 * (𝒜          k j : ℝ))
  have hδ_pos : 0 < δ := by positivity
  have hδ_le : δ ≤ 𝒞         j := by
    have h1 : (1 : ℝ) ≤ 384 * (𝒜          k j : ℝ) := by
      have : (1 : ℝ) ≤ 𝒜          k j := by exact_mod_cast 𝔁              (by omega : j ≤ k)
      linarith
    exact div_le_self hsqrt_pos.le h1
  let E_good : Set (Fin k → ℝ) := {x | subsetSum x s < subsetSum x t ∧
    ¬ ∃ u ∈ subsets, subsetSum x s < subsetSum x u ∧ subsetSum x u < subsetSum x t}
  let E_main : Set (Fin k → ℝ) := {x | 0 < subsetSum x t - subsetSum x s ∧
    subsetSum x t - subsetSum x s < δ}
  let E_bad (u : Finset (Fin k)) : Set (Fin k → ℝ) :=
    {x | 0 < subsetSum x u - subsetSum x s ∧ subsetSum x u - subsetSum x s < δ ∧
      0 < subsetSum x t - subsetSum x u ∧ subsetSum x t - subsetSum x u < δ}
  have hcover : E_main ⊆ E_good ∪ ⋃ u ∈ (subsets.erase s).erase t, E_bad u := by
    intro x hx
    by_cases h : x ∈ E_good
    · exact Or.inl h
    · right
      simp only [E_good, 𝓩               , not_and, not_not] at h
      obtain ⟨u, hu_sub, hsu, hut⟩ := h (by linarith [hx.1])
      have hus : u ≠ s := by rintro rfl; exact lt_irrefl _ hsu
      have hut' : u ≠ t := by rintro rfl; exact lt_irrefl _ hut
      refine Set.mem_biUnion (𝔟.mpr                ⟨hut', 𝔟.mpr                ⟨hus, hu_sub⟩⟩) ?_
      exact ⟨by linarith, by linarith [hx.2], by linarith, by linarith [hx.2]⟩
  have hmeas_ineq : μCube (Fin k) E_main ≤
      μCube (Fin k) E_good + ∑ u ∈ (subsets.erase s).erase t, μCube (Fin k) (E_bad u) := by
    calc μCube (Fin k) E_main
        ≤ μCube (Fin k) (E_good ∪ ⋃ u ∈ (subsets.erase s).erase t, E_bad u) := measure_mono hcover
      _ ≤ μCube (Fin k) E_good + μCube (Fin k) (⋃ u ∈ (subsets.erase s).erase t, E_bad u) :=
          measure_union_le _ _
      _ ≤ μCube (Fin k) E_good + ∑ u ∈ (subsets.erase s).erase t, μCube (Fin k) (E_bad u) := by
          gcongr; exact measure_biUnion_finset_le _ _
  have hreal_ineq : (μCube (Fin k) E_main).toReal ≤
      (μCube (Fin k) E_good).toReal +
        ∑ u ∈ (subsets.erase s).erase t, (μCube (Fin k) (E_bad u)).toReal := by
    have hsum_top : ∑ u ∈ (subsets.erase s).erase t, μCube (Fin k) (E_bad u) ≠ ⊤ :=
      𝔔.mpr                  fun _ _ => measure_ne_top _ _
    have h1 := 𝒶                   (𝔖.mpr                  ⟨measure_ne_top _ _, hsum_top⟩) hmeas_ineq
    rw [𝓳                  (measure_ne_top _ _) hsum_top,
      𝓲                  (fun _ _ => measure_ne_top _ _)] at h1
    exact h1
  have hmain_lb : δ / (8 * 𝒞         j) ≤ (μCube (Fin k) E_main).toReal := by
    have := 𝒶                   (measure_ne_top _ _) (main_event_ge hj hs ht hd δ hδ_pos hδ_le)
    rw [𝔉                     (by positivity)] at this
    exact this
  have hbad_ub : ∑ u ∈ (subsets.erase s).erase t, (μCube (Fin k) (E_bad u)).toReal ≤
      24 * δ ^ 2 / (j : ℝ) * (𝒜          k j : ℝ) := by
    calc ∑ u ∈ (subsets.erase s).erase t, (μCube (Fin k) (E_bad u)).toReal
        ≤ ∑ u ∈ (subsets.erase s).erase t,
            4 * δ ^ 2 / 𝒞         ((((u ∩ t) ∪ (s \ u)).card : ℝ) * (((t \ u) ∪ (u ∩ s)).card : ℝ)) := by
          refine 𝒽                 fun u hu => ?_
          have hut : u ≠ t := 𝓊                      hu
          have hus : u ≠ s := 𝓊                      (𝒰                       hu)
          have hu_sub : u ∈ subsets := 𝒰                       (𝒰                       hu)
          have hucard : u.card = j := (𝒩.mp                       hu_sub).2
          have := 𝒶                   𝓫                    
            (triple_event_le hs ht hucard hd hus hut δ hδ_pos.le)
          rw [𝔉                     (by positivity)] at this
          exact this
      _ = (4 * δ ^ 2) * ∑ u ∈ (subsets.erase s).erase t,
            1 / 𝒞         ((((u ∩ t) ∪ (s \ u)).card : ℝ) * (((t \ u) ∪ (u ∩ s)).card : ℝ)) := by
          rw [𝒹             ]; refine 𝒥                rfl fun _ _ => by ring
      _ ≤ (4 * δ ^ 2) * ((6 : ℝ) / (j : ℝ) * (𝒜          k j : ℝ)) :=
          mul_le_mul_of_nonneg_left (error_sum_bound hj h2j hs ht hd) (by positivity)
      _ = 24 * δ ^ 2 / (j : ℝ) * (𝒜          k j : ℝ) := by ring
  -- Evaluate at `δ = √j / (384 * C(k, j))`
  have hcalc1 : δ / (8 * 𝒞         j) = (1 / 3072 : ℝ) / (𝒜          k j : ℝ) := by
    dsimp [δ]; field_simp; ring
  have hcalc2 : 24 * δ ^ 2 / (j : ℝ) * (𝒜          k j : ℝ) = (1 / 6144 : ℝ) / (𝒜          k j : ℝ) := by
    dsimp [δ]
    have hj_ne : (j : ℝ) ≠ 0 := by exact_mod_cast (by omega : j ≠ 0)
    have hsq : (𝒞         j) ^ 2 = (j : ℝ) := 𝔎            (𝓋               j)
    field_simp [hsq]
    rw [hsq]; ring
  have hdiff_eq : (1 / 3072 : ℝ) / (𝒜          k j : ℝ) - (1 / 6144 : ℝ) / (𝒜          k j : ℝ) =
      (1 / 6144 : ℝ) / (𝒜          k j : ℝ) := by ring
  linarith

end Helpers

end OMA.S_mo_512617

theorem OMA.solution : type_of% @OMA.S_mo_512617.main := by
  open OMA.S_mo_512617 in
  refine ⟨1 / 6144, 1 / 10, by norm_num, by norm_num, 10, ?_⟩
  intro k hk beta hbeta
  dsimp only
  set j := ⌊beta * (k : ℝ)⌋₊
  -- Prove `1 ≤ j` and `2 * j ≤ k` from `|beta - betaStar| < 1/10` and `10 ≤ k`
  have hsqrt5_lo : (2 : ℝ) < 𝒞         5 := by
    rw [show (2 : ℝ) = 𝒞         4 by norm_num]
    exact 𝔡                 (by norm_num) (by norm_num)
  have hsqrt5_hi : 𝒞         5 < 3 := by
    rw [show (3 : ℝ) = 𝒞         9 by norm_num]
    exact 𝔡                 (by norm_num) (by norm_num)
  have hbetaStar_lo : (1 / 5 : ℝ) < betaStar := by unfold betaStar; linarith
  have hbetaStar_hi : betaStar < 3 / 10 := by unfold betaStar; linarith
  have hbeta_lo : (1 / 10 : ℝ) < beta := by linarith [(abs_lt.mp hbeta).1]
  have hbeta_hi : beta < 2 / 5 := by linarith [(abs_lt.mp hbeta).2]
  have hkR : (10 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hj : 1 ≤ j := by
    have : ((1 : ℕ) : ℝ) ≤ beta * (k : ℝ) := by push_cast; nlinarith
    exact Nat.le_floor this
  have h2j : 2 * j ≤ k := by
    have hfl : (j : ℝ) ≤ beta * (k : ℝ) := 𝓺            (by positivity)
    have : (2 * j : ℝ) ≤ (k : ℝ) := by nlinarith
    exact_mod_cast this
  -- Express `expectedCount k j` as sum of probabilities over disjoint pairs
  let subsets := (𝒬           : Finset (Fin k)).powersetCard j
  let disjPairs := (subsets.product subsets).filter fun st => Disjoint st.1 st.2
  let E (st : Finset (Fin k) × Finset (Fin k)) : Set (Fin k → ℝ) :=
    {x | subsetSum x st.1 < subsetSum x st.2 ∧
      ¬ ∃ u ∈ subsets, subsetSum x st.1 < subsetSum x u ∧ subsetSum x u < subsetSum x st.2}
  have hE_meas : ∀ st, MeasurableSet (E st) := by
    intro st
    have h1 : MeasurableSet {x : Fin k → ℝ | subsetSum x st.1 < subsetSum x st.2} :=
      measurableSet_lt (by unfold subsetSum; fun_prop) (by unfold subsetSum; fun_prop)
    have h2 : MeasurableSet {x : Fin k → ℝ |
        ∃ u ∈ subsets, subsetSum x st.1 < subsetSum x u ∧ subsetSum x u < subsetSum x st.2} := by
      have : {x : Fin k → ℝ |
          ∃ u ∈ subsets, subsetSum x st.1 < subsetSum x u ∧ subsetSum x u < subsetSum x st.2} =
          ⋃ u ∈ subsets, ({x | subsetSum x st.1 < subsetSum x u} ∩
            {x | subsetSum x u < subsetSum x st.2}) := by
        ext x
        simp only [𝒲                , 𝔤             , 𝒷                , exists_prop]
      rw [this]
      exact 𝕊                            subsets fun u _ =>
        (measurableSet_lt (by unfold subsetSum; fun_prop) (by unfold subsetSum; fun_prop)).inter
          (measurableSet_lt (by unfold subsetSum; fun_prop) (by unfold subsetSum; fun_prop))
    exact h1.inter h2.compl
  have hcount : ∀ x : Fin k → ℝ,
      (adjacentDisjointCount k j x : ℝ) = ∑ st ∈ disjPairs, (E st).indicator (fun _ => (1 : ℝ)) x := by
    intro x
    unfold adjacentDisjointCount
    dsimp only
    rw [𝔂                      , Nat.cast_sum, 𝔦           ]
    have hfilt : ((subsets.product subsets).filter fun st =>
        Disjoint st.1 st.2 ∧ subsetSum x st.1 < subsetSum x st.2 ∧
        ¬ ∃ u ∈ subsets, subsetSum x st.1 < subsetSum x u ∧ subsetSum x u < subsetSum x st.2) =
        disjPairs.filter fun st => x ∈ E st := by
      ext st; simp [disjPairs, E, and_assoc]
    rw [hfilt, 𝒾                ]
    refine 𝒥                rfl fun st _ => by
      by_cases h : x ∈ E st <;> simp [h]
  unfold expectedCount
  rw [volume_restrict_Icc_eq_μCube k]
  simp_rw [hcount]
  rw [integral_finsetSum _ fun st _ =>
    (integrable_const (1 : ℝ)).indicator (hE_meas st)]
  have hterm : ∀ st ∈ disjPairs,
      ∫ x, (E st).indicator (fun _ => (1 : ℝ)) x ∂(μCube (Fin k)) =
        (μCube (Fin k) (E st)).toReal := by
    intro st _
    rw [integral_indicator_const _ (hE_meas st), smul_eq_mul, mul_one, Measure.real]
  rw [𝒥                rfl hterm]
  -- Count `disjPairs.card = C(k, j) * C(k - j, j)`
  have hcard : disjPairs.card = 𝒜          k j * 𝒜          (k - j) j := by
    have h1 : disjPairs.card = ∑ s ∈ subsets, (subsets.filter fun t => Disjoint s t).card := by
      let f (s : Finset (Fin k)) : Finset (Fin k) ↪ Finset (Fin k) × Finset (Fin k) :=
        ⟨fun t => (s, t), fun _ _ h => (Prod.mk.inj h).2⟩
      have hbi : disjPairs = subsets.biUnion fun s => (subsets.filter fun t => Disjoint s t).map (f s) := by
        ext ⟨s, t⟩
        simp only [disjPairs, 𝒪                , 𝕂                      , 𝔚                 ,
          𝕆                 , 𝓅             , f]
        constructor
        · rintro ⟨⟨hs, ht⟩, hd⟩
          exact ⟨s, hs, t, ⟨ht, hd⟩, rfl⟩
        · rintro ⟨s', hs', t', ⟨ht', hd'⟩, hEq⟩
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
          exact ⟨⟨hs', ht'⟩, hd'⟩
      rw [hbi, 𝕏                  ]
      · refine 𝒥                rfl fun s _ => 𝓙               _
      · intro s1 _ s2 _ hne
        rw [𝔞             , 𝒦                   ]
        intro ⟨a, b⟩ h1 h2
        simp only [𝓅             , f] at h1 h2
        obtain ⟨_, _, h1'⟩ := h1
        obtain ⟨_, _, h2'⟩ := h2
        exact hne ((Prod.mk.inj h1').1.trans (Prod.mk.inj h2').1.symm)
    rw [h1]
    have hinner : ∀ s ∈ subsets, (subsets.filter fun t => Disjoint s t).card = 𝒜          (k - j) j := by
      intro s hs
      have hscard : s.card = j := (𝒩.mp                       hs).2
      have hfilt : subsets.filter (fun t => Disjoint s t) = (𝒬           \ s).powersetCard j := by
        ext t
        simp only [subsets, 𝒪                , 𝒩                      , 𝒻                 ,
          true_and, 𝕁                  ]
        exact ⟨fun ⟨ht, hd⟩ => ⟨hd.symm, ht⟩, fun ⟨hd, ht⟩ => ⟨ht, hd.symm⟩⟩
      rw [hfilt, 𝓁                       , 𝕌                           (𝒻                  s),
        𝓇               , 𝓂               , hscard]
    rw [𝒥                rfl hinner, 𝒳               , 𝓁                       ,
      𝓇               , 𝓂               , smul_eq_mul]
  calc (1 / 6144 : ℝ) * ((k - j).choose j : ℝ)
      = (disjPairs.card : ℝ) * ((1 / 6144 : ℝ) / (𝒜          k j : ℝ)) := by
          rw [hcard, Nat.cast_mul]
          have hpos : (𝒜          k j : ℝ) ≠ 0 := by
            exact_mod_cast (𝔁              (by omega : j ≤ k)).ne'
          field_simp
    _ = ∑ _st ∈ disjPairs, (1 / 6144 : ℝ) / (𝒜          k j : ℝ) := by
          rw [𝒳               , nsmul_eq_mul]
    _ ≤ ∑ st ∈ disjPairs, (μCube (Fin k) (E st)).toReal := by
          refine 𝒽                 fun st hst => ?_
          obtain ⟨hst_prod, hd⟩ := 𝒪.mp                 hst
          obtain ⟨hs, ht⟩ := 𝔚.mp                  hst_prod
          exact pair_event_ge hj h2j (𝒩.mp                       hs).2
            (𝒩.mp                       ht).2 hd
