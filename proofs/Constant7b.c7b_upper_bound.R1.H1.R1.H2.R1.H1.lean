import OMAReductions.R_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H1

open Real NumberField

private lemma card_tri (D : ℕ) :
    2 * ((Finset.range (D + 1) ×ˢ Finset.range (D + 1)).filter (fun p => p.1 + p.2 ≤ D)).card =
      (D + 1) * (D + 2) := by
  induction D with
  | zero => decide
  | succ D ih =>
    let S : ℕ → Finset (ℕ × ℕ) := fun n =>
      (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter (fun p => p.1 + p.2 ≤ n)
    let L : Finset (ℕ × ℕ) := (Finset.range (D + 2)).image (fun a => (a, D + 1 - a))
    have hdisj : Disjoint (S D) L := by
      rw [Finset.disjoint_left]
      intro p hp hL
      rw [Finset.mem_filter] at hp
      rw [Finset.mem_image] at hL
      rcases hL with ⟨a, ha, rfl⟩
      rw [Finset.mem_range] at ha
      omega
    have hunion : S (D + 1) = S D ∪ L := by
      ext ⟨a, b⟩
      simp only [S, L, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
        Finset.mem_range, Finset.mem_image, Prod.mk.injEq]
      constructor
      · intro ⟨⟨ha, hb⟩, hab⟩
        by_cases hle : a + b ≤ D
        · left
          exact ⟨⟨by omega, by omega⟩, hle⟩
        · right
          exact ⟨a, by omega, rfl, by omega⟩
      · rintro (⟨⟨ha, hb⟩, hab⟩ | ⟨k, hk, rfl, rfl⟩)
        · exact ⟨⟨by omega, by omega⟩, by omega⟩
        · exact ⟨⟨by omega, by omega⟩, by omega⟩
    have hLcard : L.card = D + 2 := by
      rw [Finset.card_image_of_injective]
      · exact Finset.card_range (D + 2)
      · intro a b h
        exact congrArg Prod.fst h
    change 2 * (S (D + 1)).card = (D + 1 + 1) * (D + 1 + 2)
    rw [hunion, Finset.card_union_of_disjoint hdisj, hLcard]
    change 2 * (S D).card = (D + 1) * (D + 2) at ih
    linarith

private noncomputable def bin (M : ℝ) (K₀ : ℕ) (hK : 0 < K₀) (x : ℝ) : Fin K₀ :=
  ⟨min (K₀ - 1) (Nat.floor ((x + M) / (2 * M) * (K₀ : ℝ))), by omega⟩

private lemma abs_sub_le_of_bin_eq {M : ℝ} {K₀ : ℕ} {x y : ℝ}
    (hM : 0 < M) (hK : 0 < K₀)
    (hxlo : -M ≤ x) (hxhi : x ≤ M) (hylo : -M ≤ y) (hyhi : y ≤ M)
    (heq : bin M K₀ hK x = bin M K₀ hK y) :
    |x - y| ≤ 2 * M / (K₀ : ℝ) := by
  have hK_pos : (0 : ℝ) < (K₀ : ℝ) := by exact_mod_cast hK
  set u : ℝ := (x + M) / (2 * M) * (K₀ : ℝ)
  set v : ℝ := (y + M) / (2 * M) * (K₀ : ℝ)
  have hu0 : 0 ≤ u := by
    dsimp [u]
    exact mul_nonneg (div_nonneg (by linarith) (by linarith)) hK_pos.le
  have hv0 : 0 ≤ v := by
    dsimp [v]
    exact mul_nonneg (div_nonneg (by linarith) (by linarith)) hK_pos.le
  have huK : u ≤ (K₀ : ℝ) := by
    dsimp [u]
    have hfrac : (x + M) / (2 * M) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    calc (x + M) / (2 * M) * (K₀ : ℝ) ≤ 1 * (K₀ : ℝ) :=
          mul_le_mul_of_nonneg_right hfrac hK_pos.le
      _ = (K₀ : ℝ) := one_mul _
  have hvK : v ≤ (K₀ : ℝ) := by
    dsimp [v]
    have hfrac : (y + M) / (2 * M) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    calc (y + M) / (2 * M) * (K₀ : ℝ) ≤ 1 * (K₀ : ℝ) :=
          mul_le_mul_of_nonneg_right hfrac hK_pos.le
      _ = (K₀ : ℝ) := one_mul _
  have hval : min (K₀ - 1) ⌊u⌋₊ = min (K₀ - 1) ⌊v⌋₊ := by
    have h1 := congrArg Fin.val heq
    simpa only [bin, u, v] using h1
  have huv : |u - v| ≤ 1 := by
    by_cases hlt : min (K₀ - 1) ⌊u⌋₊ < K₀ - 1
    · have hfu : ⌊u⌋₊ = min (K₀ - 1) ⌊u⌋₊ := by omega
      have hfv : ⌊v⌋₊ = min (K₀ - 1) ⌊v⌋₊ := by omega
      have hfeq : ⌊u⌋₊ = ⌊v⌋₊ := by omega
      have hu1 : (⌊u⌋₊ : ℝ) ≤ u := Nat.floor_le hu0
      have hu2 : u < (⌊u⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one u
      have hv1 : (⌊v⌋₊ : ℝ) ≤ v := Nat.floor_le hv0
      have hv2 : v < (⌊v⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one v
      rw [hfeq] at hu1 hu2
      rw [abs_le]
      constructor <;> linarith
    · have hfu : K₀ - 1 ≤ ⌊u⌋₊ := by omega
      have hfv : K₀ - 1 ≤ ⌊v⌋₊ := by omega
      have hKcast : ((K₀ - 1 : ℕ) : ℝ) = (K₀ : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ K₀), Nat.cast_one]
      have hu1 : (K₀ : ℝ) - 1 ≤ u := by
        calc (K₀ : ℝ) - 1 = ((K₀ - 1 : ℕ) : ℝ) := hKcast.symm
          _ ≤ (⌊u⌋₊ : ℝ) := by exact_mod_cast hfu
          _ ≤ u := Nat.floor_le hu0
      have hv1 : (K₀ : ℝ) - 1 ≤ v := by
        calc (K₀ : ℝ) - 1 = ((K₀ - 1 : ℕ) : ℝ) := hKcast.symm
          _ ≤ (⌊v⌋₊ : ℝ) := by exact_mod_cast hfv
          _ ≤ v := Nat.floor_le hv0
      rw [abs_le]
      constructor <;> linarith
  have hdiff : u - v = (x - y) * ((K₀ : ℝ) / (2 * M)) := by
    dsimp [u, v]
    ring
  rw [hdiff, abs_mul, abs_of_pos (div_pos hK_pos (by linarith))] at huv
  have hmul := mul_le_mul_of_nonneg_right huv (div_nonneg (by linarith : (0 : ℝ) ≤ 2 * M) hK_pos.le)
  have hcancel : (K₀ : ℝ) / (2 * M) * (2 * M / (K₀ : ℝ)) = 1 := by
    field_simp [hM.ne', hK_pos.ne']
  calc |x - y| = |x - y| * ((K₀ : ℝ) / (2 * M) * (2 * M / (K₀ : ℝ))) := by rw [hcancel, mul_one]
    _ = |x - y| * ((K₀ : ℝ) / (2 * M)) * (2 * M / (K₀ : ℝ)) := by ring
    _ ≤ 1 * (2 * M / (K₀ : ℝ)) := hmul
    _ = 2 * M / (K₀ : ℝ) := one_mul _

private lemma finitePlace_sum_le {K : Type*} [Field K] [NumberField K]
    (v : FinitePlace K) {ι : Type*} (s : Finset ι) (f : ι → K) {C : ℝ}
    (hC : 0 ≤ C) (hf : ∀ i ∈ s, v (f i) ≤ C) :
    v (∑ i ∈ s, f i) ≤ C := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, map_zero]
    exact hC
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have h1 := FinitePlace.add_le v (f a) (∑ i ∈ s, f i)
    refine le_trans h1 (max_le ?_ ?_)
    · exact hf a (Finset.mem_insert_self a s)
    · exact ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma mulSupport_max_finite {K : Type*} [Field K] [NumberField K] (x : K) :
    (fun v : FinitePlace K => max (v x) 1).mulSupport.Finite := by
  by_cases hx : x = 0
  · subst hx
    have : (fun v : FinitePlace K => max (v 0) (1 : ℝ)).mulSupport = ∅ := by
      ext v
      simp
    rw [this]
    exact Set.finite_empty
  · refine (FinitePlace.hasFiniteMulSupport hx).subset ?_
    intro v hv
    simp only [Function.mem_mulSupport, ne_eq] at hv ⊢
    intro h1
    apply hv
    rw [h1, max_self]

private lemma finprod_le_finprod_max {K : Type*} [Field K] [NumberField K]
    {z α β : K} {D : ℕ} (hz : z ≠ 0)
    (hbound : ∀ v : FinitePlace K, v z ≤ max (v α) 1 ^ D * max (v β) 1 ^ D) :
    (∏ᶠ v : FinitePlace K, v z) ≤
      (∏ᶠ v : FinitePlace K, max (v α) 1) ^ D * (∏ᶠ v : FinitePlace K, max (v β) 1) ^ D := by
  classical
  have hfz : (fun v : FinitePlace K => v z).mulSupport.Finite :=
    FinitePlace.hasFiniteMulSupport hz
  have hfα : (fun v : FinitePlace K => max (v α) 1).mulSupport.Finite :=
    mulSupport_max_finite α
  have hfβ : (fun v : FinitePlace K => max (v β) 1).mulSupport.Finite :=
    mulSupport_max_finite β
  let S : Finset (FinitePlace K) := hfz.toFinset ∪ (hfα.toFinset ∪ hfβ.toFinset)
  have hSz : (fun v : FinitePlace K => v z).mulSupport ⊆ (S : Set (FinitePlace K)) := by
    intro v hv
    exact Finset.mem_coe.mpr (Finset.mem_union_left _ (hfz.mem_toFinset.mpr hv))
  have hSα : (fun v : FinitePlace K => max (v α) 1).mulSupport ⊆ (S : Set (FinitePlace K)) := by
    intro v hv
    exact Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_union_left _ (hfα.mem_toFinset.mpr hv)))
  have hSβ : (fun v : FinitePlace K => max (v β) 1).mulSupport ⊆ (S : Set (FinitePlace K)) := by
    intro v hv
    exact Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_union_right _ (hfβ.mem_toFinset.mpr hv)))
  rw [finprod_eq_prod_of_mulSupport_subset _ hSz,
    finprod_eq_prod_of_mulSupport_subset _ hSα,
    finprod_eq_prod_of_mulSupport_subset _ hSβ,
    ← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod (fun v _ => apply_nonneg v z) (fun v _ => hbound v)

private lemma mulHeight₁_le_exp {K : Type*} [Field K] [NumberField K]
    (x : K) {d : ℕ} {h : ℝ} (hd : d = Module.finrank ℚ K)
    (hx : Height.logHeight₁ x / (d : ℝ) ≤ h) :
    Height.mulHeight₁ x ≤ Real.exp ((d : ℝ) * h) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by
    rw [hd]
    exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
  have hlog : Height.logHeight₁ x ≤ (d : ℝ) * h := by
    have := (div_le_iff₀ hd_pos).mp hx
    linarith
  have hm_pos : 0 < Height.mulHeight₁ x := lt_of_lt_of_le zero_lt_one (Height.one_le_mulHeight₁ x)
  calc Height.mulHeight₁ x = Real.exp (Real.log (Height.mulHeight₁ x)) := (Real.exp_log hm_pos).symm
    _ = Real.exp (Height.logHeight₁ x) := rfl
    _ ≤ Real.exp ((d : ℝ) * h) := Real.exp_le_exp.mpr hlog

private lemma exp_ge_five_mul_sq {D : ℕ} {h : ℝ} (hD : 3 ≤ D) (hh : 10 ≤ h) :
    5 * ((D + 1 : ℕ) : ℝ) ^ 2 ≤ Real.exp ((D : ℝ) * h) := by
  have hDr : (3 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have h1 : 5 * (D : ℝ) + 1 ≤ Real.exp (5 * (D : ℝ)) := by
    linarith [Real.add_one_le_exp (5 * (D : ℝ))]
  have hsq : (5 * (D : ℝ) + 1) ^ 2 ≤ Real.exp (10 * (D : ℝ)) := by
    calc (5 * (D : ℝ) + 1) ^ 2 ≤ Real.exp (5 * (D : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (by linarith) h1 2
      _ = Real.exp (5 * (D : ℝ)) * Real.exp (5 * (D : ℝ)) := sq _
      _ = Real.exp (10 * (D : ℝ)) := by rw [← Real.exp_add]; ring_nf
  have h2 : 5 * ((D + 1 : ℕ) : ℝ) ^ 2 ≤ (5 * (D : ℝ) + 1) ^ 2 := by
    push_cast
    nlinarith
  have h3 : Real.exp (10 * (D : ℝ)) ≤ Real.exp ((D : ℝ) * h) :=
    Real.exp_le_exp.mpr (by nlinarith)
  linarith

private lemma inf_eval_le {K : Type*} [Field K] [NumberField K]
    (α β : K) (D B : ℕ) (I : Finset (ℕ × ℕ)) (hI : ∀ p ∈ I, p.1 + p.2 ≤ D)
    (c : I → Fin (B + 1)) (w : InfinitePlace K) :
    w (∑ p : I, ((c p : ℕ) : K) * (α ^ p.1.1 * β ^ p.1.2)) ≤
      (I.card : ℝ) * (B : ℝ) * max (w α) 1 ^ D * max (w β) 1 ^ D := by
  have hsum : w (∑ p : I, ((c p : ℕ) : K) * (α ^ p.1.1 * β ^ p.1.2)) ≤
      ∑ p : I, w (((c p : ℕ) : K) * (α ^ p.1.1 * β ^ p.1.2)) := by
    rw [← InfinitePlace.norm_embedding_eq, map_sum]
    refine le_trans (norm_sum_le _ _) ?_
    simp_rw [InfinitePlace.norm_embedding_eq]
    exact le_rfl
  refine le_trans hsum ?_
  have hterm : ∀ p : I,
      w (((c p : ℕ) : K) * (α ^ p.1.1 * β ^ p.1.2)) ≤
        (B : ℝ) * max (w α) 1 ^ D * max (w β) 1 ^ D := by
    intro p
    have hp_deg : p.1.1 + p.1.2 ≤ D := hI p.1 p.2
    rw [map_mul, map_mul, map_pow, map_pow]
    have hwc : w ((c p : ℕ) : K) ≤ (B : ℝ) := by
      rw [InfinitePlace.map_natCast w (c p : ℕ)]
      exact_mod_cast Nat.lt_succ_iff.mp (c p).2
    have hα0 : 0 ≤ w α := apply_nonneg w α
    have hβ0 : 0 ≤ w β := apply_nonneg w β
    have hmα1 : (1 : ℝ) ≤ max (w α) 1 := le_max_right _ _
    have hmβ1 : (1 : ℝ) ≤ max (w β) 1 := le_max_right _ _
    have hmα0 : 0 ≤ max (w α) 1 := le_trans zero_le_one hmα1
    have hαp : w α ^ p.1.1 ≤ max (w α) 1 ^ D := by
      calc w α ^ p.1.1 ≤ max (w α) 1 ^ p.1.1 := pow_le_pow_left₀ hα0 (le_max_left _ _) _
        _ ≤ max (w α) 1 ^ D := pow_le_pow_right₀ hmα1 (by omega)
    have hβp : w β ^ p.1.2 ≤ max (w β) 1 ^ D := by
      calc w β ^ p.1.2 ≤ max (w β) 1 ^ p.1.2 := pow_le_pow_left₀ hβ0 (le_max_left _ _) _
        _ ≤ max (w β) 1 ^ D := pow_le_pow_right₀ hmβ1 (by omega)
    have hprod : w α ^ p.1.1 * w β ^ p.1.2 ≤ max (w α) 1 ^ D * max (w β) 1 ^ D :=
      mul_le_mul hαp hβp (pow_nonneg hβ0 _) (pow_nonneg hmα0 _)
    have hprod0 : 0 ≤ w α ^ p.1.1 * w β ^ p.1.2 :=
      mul_nonneg (pow_nonneg hα0 _) (pow_nonneg hβ0 _)
    calc w ((c p : ℕ) : K) * (w α ^ p.1.1 * w β ^ p.1.2)
        ≤ (B : ℝ) * (max (w α) 1 ^ D * max (w β) 1 ^ D) :=
          mul_le_mul hwc hprod hprod0 (Nat.cast_nonneg B)
      _ = (B : ℝ) * max (w α) 1 ^ D * max (w β) 1 ^ D := by ring
  calc ∑ p : I, w (((c p : ℕ) : K) * (α ^ p.1.1 * β ^ p.1.2))
      ≤ ∑ _p : I, ((B : ℝ) * max (w α) 1 ^ D * max (w β) 1 ^ D) :=
        Finset.sum_le_sum fun p _ => hterm p
    _ = (I.card : ℝ) * ((B : ℝ) * max (w α) 1 ^ D * max (w β) 1 ^ D) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    _ = (I.card : ℝ) * (B : ℝ) * max (w α) 1 ^ D * max (w β) 1 ^ D := by ring

private lemma exists_pigeonhole_pair {K : Type*} [Field K] [NumberField K]
    (α β : K) (D B K₀ : ℕ) (I : Finset (ℕ × ℕ)) (hI : ∀ p ∈ I, p.1 + p.2 ≤ D)
    (hI_pos : 0 < I.card) (hB_pos : 0 < B) (hK₀_pos : 0 < K₀)
    (hcard_lt : K₀ ^ Module.finrank ℚ K < (B + 1) ^ I.card) :
    ∃ c₁ c₂ : I → Fin (B + 1), c₁ ≠ c₂ ∧
      ∀ w : InfinitePlace K,
        w ((∑ p : I, ((c₁ p : ℕ) : K) * (α ^ p.1.1 * β ^ p.1.2)) -
            (∑ p : I, ((c₂ p : ℕ) : K) * (α ^ p.1.1 * β ^ p.1.2))) ≤
          4 * ((I.card : ℝ) * (B : ℝ) * max (w α) 1 ^ D * max (w β) 1 ^ D) / (K₀ : ℝ) := by
  classical
  let M_w : InfinitePlace K → ℝ := fun w =>
    (I.card : ℝ) * (B : ℝ) * max (w α) 1 ^ D * max (w β) 1 ^ D
  have hMw_pos : ∀ w : InfinitePlace K, 0 < M_w w := by
    intro w
    have hI0 : (0 : ℝ) < (I.card : ℝ) := by exact_mod_cast hI_pos
    have hB0 : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB_pos
    have h1 : (0 : ℝ) < max (w α) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have h2 : (0 : ℝ) < max (w β) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    exact mul_pos (mul_pos (mul_pos hI0 hB0) (pow_pos h1 D)) (pow_pos h2 D)
  let evalK : (I → Fin (B + 1)) → K := fun c =>
    ∑ p : I, ((c p : ℕ) : K) * (α ^ p.1.1 * β ^ p.1.2)
  let Cell : InfinitePlace K → Type := fun w =>
    Fin K₀ × Fin (if w.IsReal then 1 else K₀)
  let φ : (I → Fin (B + 1)) → (w : InfinitePlace K) → Cell w := fun c w =>
    if hw : w.IsReal then
      (bin (M_w w) K₀ hK₀_pos (w.embedding_of_isReal hw (evalK c)), ⟨0, by rw [if_pos hw]; omega⟩)
    else
      (bin (M_w w) K₀ hK₀_pos (w.embedding (evalK c)).re,
        ⟨(bin (M_w w) K₀ hK₀_pos (w.embedding (evalK c)).im).1, by
          rw [if_neg hw]
          exact (bin (M_w w) K₀ hK₀_pos (w.embedding (evalK c)).im).2⟩)
  have hcard_cod : Fintype.card ((w : InfinitePlace K) → Cell w) = K₀ ^ Module.finrank ℚ K := by
    rw [Fintype.card_pi]
    have hcw : ∀ w : InfinitePlace K, Fintype.card (Cell w) = K₀ ^ w.mult := by
      intro w
      dsimp [Cell]
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      by_cases hw : w.IsReal
      · rw [InfinitePlace.IsReal.mult_eq_one hw, pow_one, if_pos hw, mul_one]
      · have hcx : w.IsComplex := InfinitePlace.not_isReal_iff_isComplex.mp hw
        rw [InfinitePlace.IsComplex.mult_eq_two hcx, sq, if_neg hw]
    rw [Finset.prod_congr rfl (fun w _ => hcw w), Finset.prod_pow_eq_pow_sum,
      InfinitePlace.sum_mult_eq]
  have hcard_dom : Fintype.card (I → Fin (B + 1)) = (B + 1) ^ I.card := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
  obtain ⟨c₁, c₂, hc_ne, hφ_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt φ (by omega)
  refine ⟨c₁, c₂, hc_ne, fun w => ?_⟩
  change w (evalK c₁ - evalK c₂) ≤ 4 * M_w w / (K₀ : ℝ)
  have hw_eq := congrFun hφ_eq w
  have he1 : w (evalK c₁) ≤ M_w w := inf_eval_le α β D B I hI c₁ w
  have he2 : w (evalK c₂) ≤ M_w w := inf_eval_le α β D B I hI c₂ w
  by_cases hw : w.IsReal
  · have hbin_eq : bin (M_w w) K₀ hK₀_pos (w.embedding_of_isReal hw (evalK c₁)) =
        bin (M_w w) K₀ hK₀_pos (w.embedding_of_isReal hw (evalK c₂)) := by
      dsimp [φ] at hw_eq
      rw [dif_pos hw, dif_pos hw] at hw_eq
      exact congrArg Prod.fst hw_eq
    have h1 : |w.embedding_of_isReal hw (evalK c₁)| ≤ M_w w := by
      rw [← Real.norm_eq_abs, InfinitePlace.norm_embedding_of_isReal hw]
      exact he1
    have h2 : |w.embedding_of_isReal hw (evalK c₂)| ≤ M_w w := by
      rw [← Real.norm_eq_abs, InfinitePlace.norm_embedding_of_isReal hw]
      exact he2
    have hsub := abs_sub_le_of_bin_eq (hMw_pos w) hK₀_pos
      (abs_le.mp h1).1 (abs_le.mp h1).2 (abs_le.mp h2).1 (abs_le.mp h2).2 hbin_eq
    have hwz : w (evalK c₁ - evalK c₂) =
        |w.embedding_of_isReal hw (evalK c₁) - w.embedding_of_isReal hw (evalK c₂)| := by
      rw [← InfinitePlace.norm_embedding_of_isReal hw, Real.norm_eq_abs, map_sub]
    rw [hwz]
    have hpos : 0 ≤ 2 * M_w w / (K₀ : ℝ) := div_nonneg (by linarith [hMw_pos w]) (Nat.cast_nonneg K₀)
    have h4 : 2 * M_w w / (K₀ : ℝ) + 2 * M_w w / (K₀ : ℝ) = 4 * M_w w / (K₀ : ℝ) := by ring
    linarith
  · have hre_eq : bin (M_w w) K₀ hK₀_pos (w.embedding (evalK c₁)).re =
        bin (M_w w) K₀ hK₀_pos (w.embedding (evalK c₂)).re := by
      dsimp [φ] at hw_eq
      rw [dif_neg hw, dif_neg hw] at hw_eq
      exact congrArg Prod.fst hw_eq
    have him_eq : bin (M_w w) K₀ hK₀_pos (w.embedding (evalK c₁)).im =
        bin (M_w w) K₀ hK₀_pos (w.embedding (evalK c₂)).im := by
      dsimp [φ] at hw_eq
      rw [dif_neg hw, dif_neg hw] at hw_eq
      exact Fin.ext (congrArg (fun p : Cell w => p.2.1) hw_eq)
    have h1 : ‖w.embedding (evalK c₁)‖ ≤ M_w w := by
      rw [InfinitePlace.norm_embedding_eq]; exact he1
    have h2 : ‖w.embedding (evalK c₂)‖ ≤ M_w w := by
      rw [InfinitePlace.norm_embedding_eq]; exact he2
    have hre1 : |(w.embedding (evalK c₁)).re| ≤ M_w w := le_trans (Complex.abs_re_le_norm _) h1
    have hre2 : |(w.embedding (evalK c₂)).re| ≤ M_w w := le_trans (Complex.abs_re_le_norm _) h2
    have him1 : |(w.embedding (evalK c₁)).im| ≤ M_w w := le_trans (Complex.abs_im_le_norm _) h1
    have him2 : |(w.embedding (evalK c₂)).im| ≤ M_w w := le_trans (Complex.abs_im_le_norm _) h2
    have hre := abs_sub_le_of_bin_eq (hMw_pos w) hK₀_pos
      (abs_le.mp hre1).1 (abs_le.mp hre1).2 (abs_le.mp hre2).1 (abs_le.mp hre2).2 hre_eq
    have him := abs_sub_le_of_bin_eq (hMw_pos w) hK₀_pos
      (abs_le.mp him1).1 (abs_le.mp him1).2 (abs_le.mp him2).1 (abs_le.mp him2).2 him_eq
    have hwz : w (evalK c₁ - evalK c₂) ≤
        |(w.embedding (evalK c₁)).re - (w.embedding (evalK c₂)).re| +
          |(w.embedding (evalK c₁)).im - (w.embedding (evalK c₂)).im| := by
      rw [← InfinitePlace.norm_embedding_eq w, map_sub]
      have := Complex.norm_le_abs_re_add_abs_im (w.embedding (evalK c₁) - w.embedding (evalK c₂))
      simpa only [Complex.sub_re, Complex.sub_im] using this
    have h4 : 2 * M_w w / (K₀ : ℝ) + 2 * M_w w / (K₀ : ℝ) = 4 * M_w w / (K₀ : ℝ) := by ring
    linarith

private lemma fin_eval_sub_le {K : Type*} [Field K] [NumberField K]
    (α β : K) (D B : ℕ) (I : Finset (ℕ × ℕ)) (hI : ∀ p ∈ I, p.1 + p.2 ≤ D)
    (c₁ c₂ : I → Fin (B + 1)) (v : FinitePlace K) :
    v (∑ p : I, (((c₁ p : ℤ) - (c₂ p : ℤ)) : K) * (α ^ p.1.1 * β ^ p.1.2)) ≤
      max (v α) 1 ^ D * max (v β) 1 ^ D := by
  have hmα1 : (1 : ℝ) ≤ max (v α) 1 := le_max_right _ _
  have hmβ1 : (1 : ℝ) ≤ max (v β) 1 := le_max_right _ _
  have hmα0 : 0 ≤ max (v α) 1 := le_trans zero_le_one hmα1
  have hmβ0 : 0 ≤ max (v β) 1 := le_trans zero_le_one hmβ1
  refine finitePlace_sum_le v Finset.univ _ (mul_nonneg (pow_nonneg hmα0 D) (pow_nonneg hmβ0 D))
    fun p _ => ?_
  have hp_deg : p.1.1 + p.1.2 ≤ D := hI p.1 p.2
  rw [map_mul, map_mul, map_pow, map_pow]
  have hvc : v (((c₁ p : ℤ) - (c₂ p : ℤ)) : K) ≤ 1 := by
    have h1 : v ((((c₁ p : ℕ) : ℤ) - ((c₂ p : ℕ) : ℤ) : ℤ) : K) ≤ 1 :=
      IsNonarchimedean.apply_intCast_le_one (FinitePlace.add_le v)
    simpa only [Int.cast_sub, Int.cast_natCast] using h1
  have hα0 : 0 ≤ v α := apply_nonneg v α
  have hβ0 : 0 ≤ v β := apply_nonneg v β
  have hαp : v α ^ p.1.1 ≤ max (v α) 1 ^ D := by
    calc v α ^ p.1.1 ≤ max (v α) 1 ^ p.1.1 := pow_le_pow_left₀ hα0 (le_max_left _ _) _
      _ ≤ max (v α) 1 ^ D := pow_le_pow_right₀ hmα1 (by omega)
  have hβp : v β ^ p.1.2 ≤ max (v β) 1 ^ D := by
    calc v β ^ p.1.2 ≤ max (v β) 1 ^ p.1.2 := pow_le_pow_left₀ hβ0 (le_max_left _ _) _
      _ ≤ max (v β) 1 ^ D := pow_le_pow_right₀ hmβ1 (by omega)
  have hprod : v α ^ p.1.1 * v β ^ p.1.2 ≤ max (v α) 1 ^ D * max (v β) 1 ^ D :=
    mul_le_mul hαp hβp (pow_nonneg hβ0 _) (pow_nonneg hmα0 _)
  have hprod0 : 0 ≤ v α ^ p.1.1 * v β ^ p.1.2 :=
    mul_nonneg (pow_nonneg hα0 _) (pow_nonneg hβ0 _)
  calc v (((c₁ p : ℤ) - (c₂ p : ℤ)) : K) * (v α ^ p.1.1 * v β ^ p.1.2)
      ≤ 1 * (max (v α) 1 ^ D * max (v β) 1 ^ D) := mul_le_mul hvc hprod hprod0 zero_le_one
    _ = max (v α) 1 ^ D * max (v β) 1 ^ D := one_mul _

private lemma eq_zero_of_place_bounds {K : Type*} [Field K] [NumberField K]
    (α β z : K) (D N B K₀ : ℕ) (h : ℝ) (hK₀_pos : 0 < K₀)
    (hα : Height.logHeight₁ α / (Module.finrank ℚ K : ℝ) ≤ h)
    (hβ : Height.logHeight₁ β / (Module.finrank ℚ K : ℝ) ≤ h)
    (hK₀_gt : 4 * (N : ℝ) * (B : ℝ) * Real.exp (2 * (D : ℝ) * h) < (K₀ : ℝ))
    (hz_inf : ∀ w : InfinitePlace K,
      w z ≤ 4 * ((N : ℝ) * (B : ℝ) * max (w α) 1 ^ D * max (w β) 1 ^ D) / (K₀ : ℝ))
    (hz_fin : ∀ v : FinitePlace K, v z ≤ max (v α) 1 ^ D * max (v β) 1 ^ D) :
    z = 0 := by
  set d : ℕ := Module.finrank ℚ K
  have hd_pos : 0 < d := Module.finrank_pos (R := ℚ) (M := K)
  by_contra hz
  have hprod1 := NumberField.prod_abs_eq_one hz
  have hbase_nn : 0 ≤ 4 * (N : ℝ) * (B : ℝ) / (K₀ : ℝ) :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg N)) (Nat.cast_nonneg B))
      (Nat.cast_nonneg K₀)
  have hinf_prod : (∏ w : InfinitePlace K, w z ^ w.mult) ≤
      (4 * (N : ℝ) * (B : ℝ) / (K₀ : ℝ)) ^ d *
        (∏ w : InfinitePlace K, max (w α) 1 ^ w.mult) ^ D *
        (∏ w : InfinitePlace K, max (w β) 1 ^ w.mult) ^ D := by
    calc (∏ w : InfinitePlace K, w z ^ w.mult)
        ≤ ∏ w : InfinitePlace K,
            (4 * ((N : ℝ) * (B : ℝ) * max (w α) 1 ^ D * max (w β) 1 ^ D) / (K₀ : ℝ)) ^ w.mult :=
          Finset.prod_le_prod (fun w _ => pow_nonneg (apply_nonneg w z) _)
            (fun w _ => pow_le_pow_left₀ (apply_nonneg w z) (hz_inf w) _)
      _ = ∏ w : InfinitePlace K,
            ((4 * (N : ℝ) * (B : ℝ) / (K₀ : ℝ)) ^ w.mult *
              ((max (w α) 1 ^ w.mult) ^ D * (max (w β) 1 ^ w.mult) ^ D)) := by
          refine Finset.prod_congr rfl fun w _ => ?_
          have heq : 4 * ((N : ℝ) * (B : ℝ) * max (w α) 1 ^ D * max (w β) 1 ^ D) / (K₀ : ℝ) =
              (4 * (N : ℝ) * (B : ℝ) / (K₀ : ℝ)) * (max (w α) 1 ^ D * max (w β) 1 ^ D) := by
            ring
          rw [heq, mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm D w.mult, pow_mul, pow_mul]
      _ = (4 * (N : ℝ) * (B : ℝ) / (K₀ : ℝ)) ^ d *
            ((∏ w : InfinitePlace K, max (w α) 1 ^ w.mult) ^ D *
              (∏ w : InfinitePlace K, max (w β) 1 ^ w.mult) ^ D) := by
          rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib,
            Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq,
            Finset.prod_pow, Finset.prod_pow]
      _ = (4 * (N : ℝ) * (B : ℝ) / (K₀ : ℝ)) ^ d *
            (∏ w : InfinitePlace K, max (w α) 1 ^ w.mult) ^ D *
            (∏ w : InfinitePlace K, max (w β) 1 ^ w.mult) ^ D := by ring
  have hfin_prod := finprod_le_finprod_max hz hz_fin
  have hfin_nonneg : 0 ≤ ∏ᶠ v : FinitePlace K, v z :=
    finprod_nonneg fun v => apply_nonneg v z
  have hα_inf_nn : 0 ≤ ∏ w : InfinitePlace K, max (w α) 1 ^ w.mult :=
    Finset.prod_nonneg fun w _ => pow_nonneg (le_trans zero_le_one (le_max_right _ _)) _
  have hβ_inf_nn : 0 ≤ ∏ w : InfinitePlace K, max (w β) 1 ^ w.mult :=
    Finset.prod_nonneg fun w _ => pow_nonneg (le_trans zero_le_one (le_max_right _ _)) _
  have hrhs_nn : 0 ≤ (4 * (N : ℝ) * (B : ℝ) / (K₀ : ℝ)) ^ d *
      (∏ w : InfinitePlace K, max (w α) 1 ^ w.mult) ^ D *
      (∏ w : InfinitePlace K, max (w β) 1 ^ w.mult) ^ D :=
    mul_nonneg (mul_nonneg (pow_nonneg hbase_nn d) (pow_nonneg hα_inf_nn D)) (pow_nonneg hβ_inf_nn D)
  have hcomb : (1 : ℝ) ≤
      (4 * (N : ℝ) * (B : ℝ) / (K₀ : ℝ)) ^ d *
        (Height.mulHeight₁ α ^ D * Height.mulHeight₁ β ^ D) := by
    have hmul := mul_le_mul hinf_prod hfin_prod hfin_nonneg hrhs_nn
    rw [hprod1] at hmul
    calc (1 : ℝ) ≤ _ := hmul
      _ = (4 * (N : ℝ) * (B : ℝ) / (K₀ : ℝ)) ^ d *
            (((∏ w : InfinitePlace K, max (w α) 1 ^ w.mult) *
                ∏ᶠ v : FinitePlace K, max (v α) 1) ^ D *
              ((∏ w : InfinitePlace K, max (w β) 1 ^ w.mult) *
                ∏ᶠ v : FinitePlace K, max (v β) 1) ^ D) := by
          rw [mul_pow, mul_pow]
          ring
      _ = (4 * (N : ℝ) * (B : ℝ) / (K₀ : ℝ)) ^ d *
            (Height.mulHeight₁ α ^ D * Height.mulHeight₁ β ^ D) := by
          rw [← NumberField.mulHeight₁_eq α, ← NumberField.mulHeight₁_eq β]
  have hHα := mulHeight₁_le_exp α rfl hα
  have hHβ := mulHeight₁_le_exp β rfl hβ
  have hHprod : Height.mulHeight₁ α ^ D * Height.mulHeight₁ β ^ D ≤
      Real.exp (2 * (D : ℝ) * h) ^ d := by
    have h1 : Height.mulHeight₁ α ^ D ≤ Real.exp ((d : ℝ) * h) ^ D :=
      pow_le_pow_left₀ (le_trans zero_le_one (Height.one_le_mulHeight₁ α)) hHα D
    have h2 : Height.mulHeight₁ β ^ D ≤ Real.exp ((d : ℝ) * h) ^ D :=
      pow_le_pow_left₀ (le_trans zero_le_one (Height.one_le_mulHeight₁ β)) hHβ D
    calc Height.mulHeight₁ α ^ D * Height.mulHeight₁ β ^ D
        ≤ Real.exp ((d : ℝ) * h) ^ D * Real.exp ((d : ℝ) * h) ^ D :=
          mul_le_mul h1 h2 (pow_nonneg (le_trans zero_le_one (Height.one_le_mulHeight₁ β)) D)
            (pow_nonneg (Real.exp_pos _).le D)
      _ = Real.exp (2 * (D : ℝ) * h) ^ d := by
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
          congr 1
          ring
  have hlt1 : 4 * (N : ℝ) * (B : ℝ) / (K₀ : ℝ) * Real.exp (2 * (D : ℝ) * h) < 1 := by
    have hK₀_r : (0 : ℝ) < (K₀ : ℝ) := by exact_mod_cast hK₀_pos
    rw [div_mul_eq_mul_div, div_lt_one hK₀_r]
    exact hK₀_gt
  have hfinal : (1 : ℝ) < 1 := by
    calc (1 : ℝ) ≤ (4 * (N : ℝ) * (B : ℝ) / (K₀ : ℝ)) ^ d *
          (Height.mulHeight₁ α ^ D * Height.mulHeight₁ β ^ D) := hcomb
      _ ≤ (4 * (N : ℝ) * (B : ℝ) / (K₀ : ℝ)) ^ d * Real.exp (2 * (D : ℝ) * h) ^ d :=
          mul_le_mul_of_nonneg_left hHprod (pow_nonneg hbase_nn d)
      _ = (4 * (N : ℝ) * (B : ℝ) / (K₀ : ℝ) * Real.exp (2 * (D : ℝ) * h)) ^ d :=
          (mul_pow _ _ _).symm
      _ < 1 ^ d := pow_lt_pow_left₀ hlt1 (mul_nonneg hbase_nn (Real.exp_pos _).le) hd_pos.ne'
      _ = 1 := one_pow d
  exact lt_irrefl _ hfinal

private lemma build_vanishing_poly {K : IntermediateField ℚ ℝ}
    (α β : K) (D B : ℕ) (I : Finset (ℕ × ℕ)) (hI : ∀ p ∈ I, p.1 + p.2 ≤ D)
    (c₁ c₂ : I → Fin (B + 1)) (hc_ne : c₁ ≠ c₂)
    (hzero : ∑ p : I, (((c₁ p : ℤ) - (c₂ p : ℤ)) : K) * (α ^ p.1.1 * β ^ p.1.2) = 0)
    (M : ℝ) (hB_le : (B : ℝ) ≤ M) (hM0 : 0 ≤ M) :
    ∃ P : MvPolynomial (Fin 2) ℤ,
      P ≠ 0 ∧
      P.totalDegree ≤ D ∧
      MvPolynomial.aeval ![((α : ℝ)), ((β : ℝ))] P = 0 ∧
      ∀ m : Fin 2 →₀ ℕ, |((P.coeff m : ℤ) : ℝ)| ≤ M := by
  classical
  let toExp : ℕ × ℕ → (Fin 2 →₀ ℕ) := fun p =>
    Finsupp.single (0 : Fin 2) p.1 + Finsupp.single (1 : Fin 2) p.2
  have htoExp_inj : Function.Injective toExp := by
    intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
    have h0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h
    have h1 := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h
    simp [toExp] at h0 h1
    exact Prod.ext h0 h1
  let P : MvPolynomial (Fin 2) ℤ :=
    ∑ p : I, MvPolynomial.monomial (toExp p.1) ((c₁ p : ℤ) - (c₂ p : ℤ))
  have hP_coeff : ∀ p : I, P.coeff (toExp p.1) = (c₁ p : ℤ) - (c₂ p : ℤ) := by
    intro p
    dsimp [P]
    rw [MvPolynomial.coeff_sum]
    simp_rw [MvPolynomial.coeff_monomial]
    rw [Finset.sum_eq_single p]
    · simp
    · intro q _ hqp
      rw [if_neg]
      intro heq
      exact hqp (Subtype.ext (htoExp_inj heq))
    · intro hp
      exact absurd (Finset.mem_univ p) hp
  refine ⟨P, ?_, ?_, ?_, ?_⟩
  · intro hP0
    apply hc_ne
    funext p
    have h0 : (c₁ p : ℤ) - (c₂ p : ℤ) = 0 := by
      rw [← hP_coeff p, hP0, MvPolynomial.coeff_zero]
    have hnat : (c₁ p : ℕ) = (c₂ p : ℕ) := by omega
    exact Fin.ext hnat
  · refine MvPolynomial.totalDegree_finsetSum_le fun p _ => ?_
    refine le_trans (MvPolynomial.totalDegree_monomial_le _ _) ?_
    have hp_deg : p.1.1 + p.1.2 ≤ D := hI p.1 p.2
    have hsum : (toExp p.1).sum (fun _ => id) = p.1.1 + p.1.2 := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
      simp [toExp]
    rw [hsum]
    exact hp_deg
  · have hcast : ((∑ p : I, (((c₁ p : ℤ) - (c₂ p : ℤ)) : K) * (α ^ p.1.1 * β ^ p.1.2) : K) : ℝ) = 0 := by
      rw [hzero]
      rfl
    rw [← hcast]
    dsimp [P]
    rw [map_sum]
    push_cast
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Fin.prod_univ_two]
    simp [toExp]
  · intro m
    by_cases hmem : ∃ p : I, toExp p.1 = m
    · rcases hmem with ⟨p, rfl⟩
      rw [hP_coeff p]
      have h1 : (c₁ p : ℕ) ≤ B := Nat.lt_succ_iff.mp (c₁ p).2
      have h2 : (c₂ p : ℕ) ≤ B := Nat.lt_succ_iff.mp (c₂ p).2
      have habs : |((((c₁ p : ℤ) - (c₂ p : ℤ)) : ℤ) : ℝ)| ≤ (B : ℝ) := by
        rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, abs_le]
        have h1r : ((c₁ p : ℕ) : ℝ) ≤ (B : ℝ) := by exact_mod_cast h1
        have h2r : ((c₂ p : ℕ) : ℝ) ≤ (B : ℝ) := by exact_mod_cast h2
        have h10 : (0 : ℝ) ≤ ((c₁ p : ℕ) : ℝ) := Nat.cast_nonneg _
        have h20 : (0 : ℝ) ≤ ((c₂ p : ℕ) : ℝ) := Nat.cast_nonneg _
        constructor <;> linarith
      exact le_trans habs hB_le
    · push Not at hmem
      have hc0 : P.coeff m = 0 := by
        dsimp [P]
        rw [MvPolynomial.coeff_sum]
        refine Finset.sum_eq_zero fun p _ => ?_
        rw [MvPolynomial.coeff_monomial, if_neg (hmem p)]
      rw [hc0, Int.cast_zero, abs_zero]
      exact hM0

end OMA.P_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H1

open Real NumberField OMA.P_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1.H1 := by
  intro K _ α β h d D hh hα hβ
  have hd_pos_nat : 1 ≤ d := Module.finrank_pos (R := ℚ) (M := K)
  have hD_ge3 : 3 ≤ D := by
    have hs1 : 1 ≤ Nat.sqrt d := Nat.sqrt_pos.mpr hd_pos_nat
    dsimp [D]
    omega
  let I : Finset (ℕ × ℕ) :=
    (Finset.range (D + 1) ×ˢ Finset.range (D + 1)).filter (fun p => p.1 + p.2 ≤ D)
  have hI : ∀ p ∈ I, p.1 + p.2 ≤ D := fun p hp => (Finset.mem_filter.mp hp).2
  set N : ℕ := I.card
  have h2N : 2 * N = (D + 1) * (D + 2) := card_tri D
  have hN_gt_2d : 2 * d < N := by
    have hlt : d < (Nat.sqrt d + 1) ^ 2 := by
      have := Nat.lt_succ_sqrt d
      nlinarith
    have hDdef : D = 2 * Nat.sqrt d + 1 := rfl
    nlinarith
  have hN_pos : 0 < N := by omega
  have hN_le : N ≤ (D + 1) ^ 2 := by
    calc N ≤ (Finset.range (D + 1) ×ˢ Finset.range (D + 1)).card := Finset.card_filter_le _ _
      _ = (D + 1) ^ 2 := by rw [Finset.card_product, Finset.card_range]; ring
  set B : ℕ := Nat.ceil (4 * (N : ℝ) * Real.exp (2 * (D : ℝ) * h))
  have hB_ge : 4 * (N : ℝ) * Real.exp (2 * (D : ℝ) * h) ≤ (B : ℝ) := Nat.le_ceil _
  have hB_pos : 0 < B := by
    have hN_r : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
    exact Nat.ceil_pos.mpr (mul_pos (mul_pos (by norm_num) hN_r) (Real.exp_pos _))
  have hB_le_exp : (B : ℝ) ≤ Real.exp (3 * (D : ℝ) * h) := by
    have hlt : (B : ℝ) < 4 * (N : ℝ) * Real.exp (2 * (D : ℝ) * h) + 1 :=
      Nat.ceil_lt_add_one (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg N)) (Real.exp_pos _).le)
    have h1le : (1 : ℝ) ≤ (N : ℝ) * Real.exp (2 * (D : ℝ) * h) := by
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_pos
      have he1 : (1 : ℝ) ≤ Real.exp (2 * (D : ℝ) * h) :=
        Real.one_le_exp (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg D)) (by linarith))
      nlinarith
    have hN_r : (N : ℝ) ≤ ((D + 1 : ℕ) : ℝ) ^ 2 := by exact_mod_cast hN_le
    have h5 := exp_ge_five_mul_sq hD_ge3 hh
    calc (B : ℝ) ≤ 5 * (N : ℝ) * Real.exp (2 * (D : ℝ) * h) := by linarith
      _ ≤ 5 * ((D + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * (D : ℝ) * h) := by
          have : 5 * (N : ℝ) ≤ 5 * ((D + 1 : ℕ) : ℝ) ^ 2 := by linarith
          exact mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
      _ ≤ Real.exp ((D : ℝ) * h) * Real.exp (2 * (D : ℝ) * h) :=
          mul_le_mul_of_nonneg_right h5 (Real.exp_pos _).le
      _ = Real.exp (3 * (D : ℝ) * h) := by rw [← Real.exp_add]; ring_nf
  set K₀ : ℕ := Nat.floor (4 * (N : ℝ) * (B : ℝ) * Real.exp (2 * (D : ℝ) * h)) + 1
  have hK₀_pos : 0 < K₀ := Nat.succ_pos _
  have hK₀_gt : 4 * (N : ℝ) * (B : ℝ) * Real.exp (2 * (D : ℝ) * h) < (K₀ : ℝ) := by
    dsimp [K₀]
    push_cast
    exact Nat.lt_floor_add_one _
  have hK₀_lt_sq : K₀ < (B + 1) ^ 2 := by
    have harg_nn : 0 ≤ 4 * (N : ℝ) * (B : ℝ) * Real.exp (2 * (D : ℝ) * h) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg N)) (Nat.cast_nonneg B))
        (Real.exp_pos _).le
    have hfl : (Nat.floor (4 * (N : ℝ) * (B : ℝ) * Real.exp (2 * (D : ℝ) * h)) : ℝ) ≤
        4 * (N : ℝ) * (B : ℝ) * Real.exp (2 * (D : ℝ) * h) :=
      Nat.floor_le harg_nn
    have hle_Bsq : 4 * (N : ℝ) * (B : ℝ) * Real.exp (2 * (D : ℝ) * h) ≤ (B : ℝ) ^ 2 := by
      calc 4 * (N : ℝ) * (B : ℝ) * Real.exp (2 * (D : ℝ) * h)
          = (4 * (N : ℝ) * Real.exp (2 * (D : ℝ) * h)) * (B : ℝ) := by ring
        _ ≤ (B : ℝ) * (B : ℝ) := mul_le_mul_of_nonneg_right hB_ge (Nat.cast_nonneg B)
        _ = (B : ℝ) ^ 2 := (sq _).symm
    have hle_nat : Nat.floor (4 * (N : ℝ) * (B : ℝ) * Real.exp (2 * (D : ℝ) * h)) ≤ B ^ 2 := by
      have : (Nat.floor (4 * (N : ℝ) * (B : ℝ) * Real.exp (2 * (D : ℝ) * h)) : ℝ) ≤ ((B ^ 2 : ℕ) : ℝ) := by
        push_cast
        linarith
      exact_mod_cast this
    dsimp [K₀]
    nlinarith
  have hcard_lt : K₀ ^ Module.finrank ℚ K < (B + 1) ^ I.card := by
    change K₀ ^ d < (B + 1) ^ N
    calc K₀ ^ d < ((B + 1) ^ 2) ^ d := Nat.pow_lt_pow_left hK₀_lt_sq (by omega)
      _ = (B + 1) ^ (2 * d) := by rw [← pow_mul]
      _ ≤ (B + 1) ^ N := Nat.pow_le_pow_right (by omega) hN_gt_2d.le
  obtain ⟨c₁, c₂, hc_ne, hz_inf⟩ :=
    exists_pigeonhole_pair α β D B K₀ I hI hN_pos hB_pos hK₀_pos hcard_lt
  set z : K := (∑ p : I, ((c₁ p : ℕ) : K) * (α ^ p.1.1 * β ^ p.1.2)) -
    (∑ p : I, ((c₂ p : ℕ) : K) * (α ^ p.1.1 * β ^ p.1.2))
  have hz_eq : z = ∑ p : I, (((c₁ p : ℤ) - (c₂ p : ℤ)) : K) * (α ^ p.1.1 * β ^ p.1.2) := by
    dsimp [z]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    push_cast
    ring
  have hz_fin : ∀ v : FinitePlace K, v z ≤ max (v α) 1 ^ D * max (v β) 1 ^ D := by
    intro v
    rw [hz_eq]
    exact fin_eval_sub_le α β D B I hI c₁ c₂ v
  have hz_zero : z = 0 :=
    eq_zero_of_place_bounds α β z D N B K₀ h hK₀_pos hα hβ hK₀_gt hz_inf hz_fin
  rw [hz_eq] at hz_zero
  exact build_vanishing_poly α β D B I hI c₁ c₂ hc_ne hz_zero
    (Real.exp (3 * (D : ℝ) * h)) hB_le_exp (Real.exp_pos _).le
