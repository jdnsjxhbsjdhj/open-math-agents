import OMAStatements.S_mo_188161

namespace OMA.R_mo_188161_R2

open scoped BigOperators

private lemma card_lt_pairs (n : ℕ) :
    2 * (Finset.univ.filter (fun ij : Fin n × Fin n => ij.1 < ij.2)).card = n * (n - 1) := by
  classical
  let L := Finset.univ.filter (fun ij : Fin n × Fin n => ij.1 < ij.2)
  let R := Finset.univ.filter (fun ij : Fin n × Fin n => ij.2 < ij.1)
  have hLR : L.card = R.card := by
    refine Finset.card_bij (fun ij _ => (ij.2, ij.1)) ?_ ?_ ?_
    · intro ij hij
      simp only [L, R, Finset.mem_filter, Finset.mem_univ, true_and] at hij ⊢
      exact hij
    · intro a _ b _ h
      exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro ij hij
      refine ⟨(ij.2, ij.1), ?_, rfl⟩
      simp only [L, R, Finset.mem_filter, Finset.mem_univ, true_and] at hij ⊢
      exact hij
  have hdisj : Disjoint L R := by
    rw [Finset.disjoint_left]
    intro ij h1 h2
    simp only [L, R, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact lt_asymm h1 h2
  have hunion : L ∪ R = Finset.univ.filter (fun ij : Fin n × Fin n => ij.1 ≠ ij.2) := by
    ext ij
    simp only [L, R, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ne_iff_lt_or_gt.symm
  have hcard_ne :
      (Finset.univ.filter (fun ij : Fin n × Fin n => ij.1 ≠ ij.2)).card = n * (n - 1) := by
    have hdiag :
        (Finset.univ.filter (fun ij : Fin n × Fin n => ij.1 = ij.2)).card = n := by
      have : (Finset.univ.filter (fun ij : Fin n × Fin n => ij.1 = ij.2)) =
          Finset.univ.image (fun i : Fin n => (i, i)) := by
        ext ⟨a, b⟩
        simp [eq_comm]
      rw [this, Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)]
      simp
    have hsum : (Finset.univ.filter (fun ij : Fin n × Fin n => ij.1 = ij.2)).card +
        (Finset.univ.filter (fun ij : Fin n × Fin n => ij.1 ≠ ij.2)).card =
        (Finset.univ : Finset (Fin n × Fin n)).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1
        ext ij
        simp [em]
      · rw [Finset.disjoint_left]
        intro ij h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact h2 h1
    have htot : (Finset.univ : Finset (Fin n × Fin n)).card = n * n := by simp
    rw [hdiag, htot] at hsum
    have hsub : n * n - n = n * (n - 1) := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_one]
    omega
  have h2 : 2 * L.card = (L ∪ R).card := by
    rw [Finset.card_union_of_disjoint hdisj, ← hLR]
    omega
  rw [h2, hunion, hcard_ne]

private lemma card_tuple_pair_filter {A : Type*} [Fintype A] [DecidableEq A] {n : ℕ}
    (Bad : Finset (A × A)) {i j : Fin n} (hij : i ≠ j) :
    (Finset.univ.filter (fun f : Fin n → A => (f i, f j) ∈ Bad)).card =
      Bad.card * (Fintype.card A) ^ (n - 2) := by
  classical
  let Rest := {k : Fin n // k ≠ i ∧ k ≠ j}
  let e : (Fin n → A) ≃ (A × A) × (Rest → A) :=
    { toFun := fun f => ((f i, f j), fun k => f k.1)
      invFun := fun p k =>
        if h1 : k = i then p.1.1 else if h2 : k = j then p.1.2 else p.2 ⟨k, h1, h2⟩
      left_inv := fun f => by
        funext k
        by_cases h1 : k = i
        · simp [h1]
        · by_cases h2 : k = j
          · subst h2; simp [h1]
          · simp [h1, h2]
      right_inv := fun ⟨⟨a, b⟩, g⟩ => by
        apply Prod.ext
        · apply Prod.ext
          · simp
          · simp [hij.symm]
        · funext ⟨k, hk1, hk2⟩
          simp [hk1, hk2] }
  have hcard_rest : Fintype.card Rest = n - 2 := by
    have hset : (Finset.univ.filter (fun k : Fin n => k ≠ i ∧ k ≠ j)) =
        (Finset.univ.erase i).erase j := by
      ext k
      simp [and_comm]
    have h1 : Fintype.card Rest = (Finset.univ.filter (fun k : Fin n => k ≠ i ∧ k ≠ j)).card := by
      rw [Fintype.card_subtype]
    rw [h1, hset, Finset.card_erase_of_mem, Finset.card_erase_of_mem]
    · simp; omega
    · simp
    · simp [hij.symm]
  have hbij :
      (Finset.univ.filter (fun f : Fin n → A => (f i, f j) ∈ Bad)).card =
        (Bad ×ˢ (Finset.univ : Finset (Rest → A))).card := by
    refine Finset.card_bij (fun f _ => e f) ?_ ?_ ?_
    · intro f hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
      simp [e, hf]
    · intro f1 _ f2 _ h
      exact e.injective h
    · intro p hp
      refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
      simp only [Finset.mem_product, Finset.mem_univ, and_true] at hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hpair : (e.symm p i, e.symm p j) = p.1 := by
        have := congrArg Prod.fst (e.apply_symm_apply p)
        simpa [e] using this
      rw [hpair]
      exact hp
  rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fun, hcard_rest]

private lemma clique_extraction {A X : Type*} [Fintype A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (p : A → X) {r ε : ℝ} (hr : 0 < r) {n : ℕ} (hn : 2 ≤ n)
    (hbad : ((Finset.univ.filter (fun q : A × A =>
      ¬ (r * (1 - ε) ≤ ‖p q.1 - p q.2‖ ∧ ‖p q.1 - p q.2‖ ≤ r * (1 + ε)))).card : ℝ) *
      (n : ℝ) * ((n : ℝ) - 1) < 2 * ((Fintype.card A : ℝ) ^ 2)) :
    ∃ x : Fin n → X, ∀ i j : Fin n, i ≠ j →
      1 - ε ≤ ‖x i - x j‖ ∧ ‖x i - x j‖ ≤ 1 + ε := by
  classical
  let Bad := Finset.univ.filter (fun q : A × A =>
    ¬ (r * (1 - ε) ≤ ‖p q.1 - p q.2‖ ∧ ‖p q.1 - p q.2‖ ≤ r * (1 + ε)))
  let Pairs := Finset.univ.filter (fun ij : Fin n × Fin n => ij.1 < ij.2)
  let S : Fin n × Fin n → Finset (Fin n → A) :=
    fun ij => Finset.univ.filter (fun f : Fin n → A => (f ij.1, f ij.2) ∈ Bad)
  have hApos : 0 < Fintype.card A := by
    by_contra h0
    have h0' : Fintype.card A = 0 := Nat.eq_zero_of_not_pos h0
    have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hnonneg : (0 : ℝ) ≤ (Bad.card : ℝ) * (n : ℝ) * ((n : ℝ) - 1) := by positivity
    simp only [h0', Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero] at hbad
    linarith
  have hU_le : (Pairs.biUnion S).card ≤ Pairs.card * (Bad.card * (Fintype.card A) ^ (n - 2)) := by
    calc (Pairs.biUnion S).card
        ≤ ∑ ij ∈ Pairs, (S ij).card := Finset.card_biUnion_le
      _ = ∑ _ij ∈ Pairs, (Bad.card * (Fintype.card A) ^ (n - 2)) := by
          refine Finset.sum_congr rfl fun ij hij => ?_
          simp only [Pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hij
          exact card_tuple_pair_filter Bad (ne_of_lt hij)
      _ = Pairs.card * (Bad.card * (Fintype.card A) ^ (n - 2)) := by
          rw [Finset.sum_const, smul_eq_mul]
  have h2pairs : (2 * Pairs.card : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
    have hnat := card_lt_pairs n
    have hcast : ((2 * Pairs.card : ℕ) : ℝ) = ((n * (n - 1) : ℕ) : ℝ) := by exact_mod_cast hnat
    have hn1 : 1 ≤ n := by omega
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hn1, Nat.cast_one] at hcast
    simpa [Pairs] using hcast
  have hpow : ((Fintype.card A : ℝ) ^ 2) * ((Fintype.card A : ℝ) ^ (n - 2)) =
      (Fintype.card A : ℝ) ^ n := by
    rw [← pow_add, Nat.add_sub_cancel' hn]
  have hlt : ((Pairs.biUnion S).card : ℝ) < (Fintype.card A : ℝ) ^ n := by
    have hU_real : ((Pairs.biUnion S).card : ℝ) ≤
        (Pairs.card : ℝ) * ((Bad.card : ℝ) * (Fintype.card A : ℝ) ^ (n - 2)) := by
      exact_mod_cast hU_le
    have hApow_pos : (0 : ℝ) < (Fintype.card A : ℝ) ^ (n - 2) := by positivity
    have hmul : 2 * ((Pairs.biUnion S).card : ℝ) < 2 * (Fintype.card A : ℝ) ^ n := by
      calc 2 * ((Pairs.biUnion S).card : ℝ)
          ≤ 2 * ((Pairs.card : ℝ) * ((Bad.card : ℝ) * (Fintype.card A : ℝ) ^ (n - 2))) := by
            linarith
        _ = (Bad.card : ℝ) * (2 * (Pairs.card : ℝ)) * (Fintype.card A : ℝ) ^ (n - 2) := by ring
        _ = ((Bad.card : ℝ) * (n : ℝ) * ((n : ℝ) - 1)) * (Fintype.card A : ℝ) ^ (n - 2) := by
            rw [h2pairs]; ring
        _ < (2 * ((Fintype.card A : ℝ) ^ 2)) * (Fintype.card A : ℝ) ^ (n - 2) := by
            exact mul_lt_mul_of_pos_right hbad hApow_pos
        _ = 2 * ((Fintype.card A : ℝ) ^ 2 * (Fintype.card A : ℝ) ^ (n - 2)) := by ring
        _ = 2 * (Fintype.card A : ℝ) ^ n := by rw [hpow]
    linarith
  have hlt_nat : (Pairs.biUnion S).card < (Finset.univ : Finset (Fin n → A)).card := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    exact_mod_cast hlt
  obtain ⟨f, _, hf⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_nat
  refine ⟨fun i => r⁻¹ • p (f i), fun i j hij => ?_⟩
  have hgood : r * (1 - ε) ≤ ‖p (f i) - p (f j)‖ ∧ ‖p (f i) - p (f j)‖ ≤ r * (1 + ε) := by
    rcases lt_or_gt_of_ne hij with hlt_ij | hgt_ij
    · have hnot : f ∉ S (i, j) := by
        intro hmem
        exact hf (Finset.mem_biUnion.mpr ⟨(i, j), by simp [Pairs, hlt_ij], hmem⟩)
      simp only [S, Bad, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
      exact hnot
    · have hnot : f ∉ S (j, i) := by
        intro hmem
        exact hf (Finset.mem_biUnion.mpr ⟨(j, i), by simp [Pairs, hgt_ij], hmem⟩)
      simp only [S, Bad, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
      simpa [norm_sub_rev] using hnot
  have hnorm : ‖r⁻¹ • p (f i) - r⁻¹ • p (f j)‖ = r⁻¹ * ‖p (f i) - p (f j)‖ := by
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
  rw [hnorm]
  constructor
  · calc 1 - ε = r⁻¹ * (r * (1 - ε)) := by field_simp [hr.ne']
      _ ≤ r⁻¹ * ‖p (f i) - p (f j)‖ := mul_le_mul_of_nonneg_left hgood.1 (inv_nonneg.mpr hr.le)
  · calc r⁻¹ * ‖p (f i) - p (f j)‖ ≤ r⁻¹ * (r * (1 + ε)) :=
        mul_le_mul_of_nonneg_left hgood.2 (inv_nonneg.mpr hr.le)
      _ = 1 + ε := by field_simp [hr.ne']

private lemma cosh_le_exp_half_sq (u : ℝ) :
    (Real.exp u + Real.exp (-u)) / 2 ≤ Real.exp (u ^ 2 / 2) := by
  have hnonneg : ∀ x : ℝ, 0 ≤ x → (Real.exp x + Real.exp (-x)) / 2 ≤ Real.exp (x ^ 2 / 2) := by
    intro x hx
    have hstep1 : ∀ y : ℝ, 0 ≤ y → Real.sinh y ≤ y * Real.cosh y := by
      intro y hy
      let g : ℝ → ℝ := fun t => t * Real.cosh t - Real.sinh t
      have hgderiv : ∀ t : ℝ, HasDerivAt g (t * Real.sinh t) t := by
        intro t
        have h1 : HasDerivAt (fun s => s * Real.cosh s) (1 * Real.cosh t + t * Real.sinh t) t :=
          (hasDerivAt_id t).mul (Real.hasDerivAt_cosh t)
        have h2 := h1.sub (Real.hasDerivAt_sinh t)
        have heq : 1 * Real.cosh t + t * Real.sinh t - Real.cosh t = t * Real.sinh t := by ring
        rw [heq] at h2
        exact h2
      have hgmono : MonotoneOn g (Set.Ici 0) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
        · exact (continuous_iff_continuousAt.mpr fun t => (hgderiv t).continuousAt).continuousOn
        · exact fun t _ => (hgderiv t).differentiableAt.differentiableWithinAt
        · intro t ht
          rw [interior_Ici] at ht
          have ht0 : 0 < t := ht
          rw [(hgderiv t).deriv]
          have hsinh : 0 ≤ Real.sinh t := by
            rw [Real.sinh_eq]
            have : Real.exp (-t) ≤ Real.exp t := Real.exp_le_exp.mpr (by linarith)
            linarith
          exact mul_nonneg ht0.le hsinh
      have h0 : g 0 ≤ g y := hgmono (Set.mem_Ici.mpr le_rfl) hy hy
      simp only [g, zero_mul, Real.sinh_zero, sub_self] at h0
      linarith
    let h : ℝ → ℝ := fun t => Real.exp (-(t ^ 2 / 2)) * Real.cosh t
    have hhderiv : ∀ t : ℝ, HasDerivAt h (Real.exp (-(t ^ 2 / 2)) * (Real.sinh t - t * Real.cosh t)) t := by
      intro t
      have he : HasDerivAt (fun s => Real.exp (-(s ^ 2 / 2)))
          (Real.exp (-(t ^ 2 / 2)) * (-t)) t := by
        have hp0 := ((hasDerivAt_pow 2 t).div_const 2).neg
        have hp_eq : -((2 : ℕ) * t ^ (2 - 1) / 2) = -t := by norm_num
        rw [hp_eq] at hp0
        exact hp0.exp
      have hm := he.mul (Real.hasDerivAt_cosh t)
      have hm_eq : Real.exp (-(t ^ 2 / 2)) * (-t) * Real.cosh t +
          Real.exp (-(t ^ 2 / 2)) * Real.sinh t =
          Real.exp (-(t ^ 2 / 2)) * (Real.sinh t - t * Real.cosh t) := by ring
      rw [hm_eq] at hm
      exact hm
    have hhanti : AntitoneOn h (Set.Ici 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici 0) ?_ ?_ ?_
      · exact (continuous_iff_continuousAt.mpr fun t => (hhderiv t).continuousAt).continuousOn
      · exact fun t _ => (hhderiv t).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Ici] at ht
        rw [(hhderiv t).deriv]
        have hsub : Real.sinh t - t * Real.cosh t ≤ 0 := by
          linarith [hstep1 t (le_of_lt ht)]
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) hsub
    have hxle : h x ≤ h 0 := hhanti (Set.mem_Ici.mpr le_rfl) hx hx
    simp only [h, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, neg_zero,
      Real.exp_zero, Real.cosh_zero, mul_one] at hxle
    have hcosh : Real.cosh x ≤ Real.exp (x ^ 2 / 2) := by
      have hmul := mul_le_mul_of_nonneg_left hxle (Real.exp_nonneg (x ^ 2 / 2))
      rw [mul_one, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hmul
      exact hmul
    rwa [Real.cosh_eq] at hcosh
  rcases le_total 0 u with hu | hu
  · exact hnonneg u hu
  · have h := hnonneg (-u) (by linarith)
    simpa [add_comm, neg_sq] using h

private lemma hamming_mgf (k : ℕ) (t : ℝ) :
    (∑ q : (Fin k → Bool) × (Fin k → Bool),
      Real.exp (t * (((Finset.univ.filter (fun j : Fin k => q.1 j ≠ q.2 j)).card : ℝ) -
        (k : ℝ) / 2))) ≤
      Real.exp (t ^ 2 * (k : ℝ) / 8) * (4 : ℝ) ^ k := by
  classical
  have hrewrite :
      ∀ q : (Fin k → Bool) × (Fin k → Bool),
        (((Finset.univ.filter (fun j : Fin k => q.1 j ≠ q.2 j)).card : ℝ) - (k : ℝ) / 2) =
          ∑ j : Fin k, if q.1 j ≠ q.2 j then (1 / 2 : ℝ) else -(1 / 2 : ℝ) := by
    intro q
    have hsplit :
        ∑ j : Fin k, (if q.1 j ≠ q.2 j then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) =
          ∑ j : Fin k, ((if q.1 j ≠ q.2 j then (1 : ℝ) else 0) - 1 / 2) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> ring
    rw [hsplit, Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  have hsum_eq :
      (∑ q : (Fin k → Bool) × (Fin k → Bool),
        Real.exp (t * (((Finset.univ.filter (fun j : Fin k => q.1 j ≠ q.2 j)).card : ℝ) -
          (k : ℝ) / 2))) =
        (2 * Real.exp (t / 2) + 2 * Real.exp (-(t / 2))) ^ k := by
    calc (∑ q : (Fin k → Bool) × (Fin k → Bool),
            Real.exp (t * (((Finset.univ.filter (fun j : Fin k => q.1 j ≠ q.2 j)).card : ℝ) -
              (k : ℝ) / 2)))
        = ∑ q : (Fin k → Bool) × (Fin k → Bool),
            ∏ j : Fin k, Real.exp (t * if q.1 j ≠ q.2 j then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) := by
            refine Finset.sum_congr rfl fun q _ => ?_
            rw [hrewrite q, Finset.mul_sum, Real.exp_sum]
      _ = ∑ w : Fin k → Bool × Bool,
            ∏ j : Fin k, Real.exp (t * if (w j).1 ≠ (w j).2 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) := by
            let eprod : ((Fin k → Bool) × (Fin k → Bool)) ≃ (Fin k → Bool × Bool) :=
              { toFun := fun q j => (q.1 j, q.2 j)
                invFun := fun w => (fun j => (w j).1, fun j => (w j).2)
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl }
            exact Fintype.sum_equiv eprod _ _ (fun _ => rfl)
      _ = ∏ _j : Fin k,
            ∑ b : Bool × Bool, Real.exp (t * if b.1 ≠ b.2 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) := by
            exact (Fintype.prod_sum
              (fun (_j : Fin k) (b : Bool × Bool) =>
                Real.exp (t * if b.1 ≠ b.2 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)))).symm
      _ = ∏ _j : Fin k, (2 * Real.exp (t / 2) + 2 * Real.exp (-(t / 2))) := by
            refine Finset.prod_congr rfl fun _ _ => ?_
            rw [Fintype.sum_prod_type]
            simp only [Fintype.sum_bool, ne_eq, not_true_eq_false, ↓reduceIte,
              Bool.true_eq_false, not_false_eq_true, Bool.false_eq_true]
            ring_nf
      _ = (2 * Real.exp (t / 2) + 2 * Real.exp (-(t / 2))) ^ k := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hsum_eq]
  have hbase : 2 * Real.exp (t / 2) + 2 * Real.exp (-(t / 2)) ≤ 4 * Real.exp (t ^ 2 / 8) := by
    have hc := cosh_le_exp_half_sq (t / 2)
    have hsq : (t / 2) ^ 2 / 2 = t ^ 2 / 8 := by ring
    rw [hsq] at hc
    linarith
  have hnonneg : 0 ≤ 2 * Real.exp (t / 2) + 2 * Real.exp (-(t / 2)) := by positivity
  calc (2 * Real.exp (t / 2) + 2 * Real.exp (-(t / 2))) ^ k
      ≤ (4 * Real.exp (t ^ 2 / 8)) ^ k := pow_le_pow_left₀ hnonneg hbase k
    _ = (4 : ℝ) ^ k * (Real.exp (t ^ 2 / 8)) ^ k := mul_pow _ _ _
    _ = (4 : ℝ) ^ k * Real.exp ((k : ℝ) * (t ^ 2 / 8)) := by rw [← Real.exp_nat_mul]
    _ = Real.exp (t ^ 2 * (k : ℝ) / 8) * (4 : ℝ) ^ k := by
        rw [mul_comm]
        congr 2
        ring

private lemma hoeffding_hamming (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ((Finset.univ.filter (fun q : (Fin k → Bool) × (Fin k → Bool) =>
      δ * ((k : ℝ) / 2) < |((Finset.univ.filter (fun j : Fin k => q.1 j ≠ q.2 j)).card : ℝ) -
        (k : ℝ) / 2|)).card : ℝ) ≤
      2 * Real.exp (-(δ ^ 2 * (k : ℝ) / 2)) * (4 : ℝ) ^ k := by
  classical
  let D : (Fin k → Bool) × (Fin k → Bool) → ℝ :=
    fun q => ((Finset.univ.filter (fun j : Fin k => q.1 j ≠ q.2 j)).card : ℝ) - (k : ℝ) / 2
  let U := Finset.univ.filter (fun q : (Fin k → Bool) × (Fin k → Bool) => δ * ((k : ℝ) / 2) < D q)
  let L := Finset.univ.filter (fun q : (Fin k → Bool) × (Fin k → Bool) => δ * ((k : ℝ) / 2) < -D q)
  have hsub :
      Finset.univ.filter (fun q : (Fin k → Bool) × (Fin k → Bool) => δ * ((k : ℝ) / 2) < |D q|) ⊆
        U ∪ L := by
    intro q hq
    simp only [U, L, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    exact lt_abs.mp hq
  have hU : (U.card : ℝ) ≤ Real.exp (-(δ ^ 2 * (k : ℝ) / 2)) * (4 : ℝ) ^ k := by
    have hmarkov : (U.card : ℝ) * Real.exp (δ ^ 2 * (k : ℝ)) ≤
        ∑ q : (Fin k → Bool) × (Fin k → Bool), Real.exp (2 * δ * D q) := by
      calc (U.card : ℝ) * Real.exp (δ ^ 2 * (k : ℝ))
          = ∑ _q ∈ U, Real.exp (δ ^ 2 * (k : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ q ∈ U, Real.exp (2 * δ * D q) := by
            refine Finset.sum_le_sum fun q hq => Real.exp_le_exp.mpr ?_
            simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hq
            have hmul := mul_lt_mul_of_pos_left hq (show (0 : ℝ) < 2 * δ by linarith)
            linarith
        _ ≤ ∑ q : (Fin k → Bool) × (Fin k → Bool), Real.exp (2 * δ * D q) := by
            refine Finset.sum_le_univ_sum_of_nonneg fun _ => Real.exp_nonneg _
    have hmgf := hamming_mgf k (2 * δ)
    have hle : (U.card : ℝ) * Real.exp (δ ^ 2 * (k : ℝ)) ≤
        Real.exp (δ ^ 2 * (k : ℝ) / 2) * (4 : ℝ) ^ k := by
      have hring : (2 * δ) ^ 2 * (k : ℝ) / 8 = δ ^ 2 * (k : ℝ) / 2 := by ring
      rw [hring] at hmgf
      exact hmarkov.trans hmgf
    have hmul := mul_le_mul_of_nonneg_right hle (Real.exp_nonneg (-(δ ^ 2 * (k : ℝ))))
    calc (U.card : ℝ)
        = (U.card : ℝ) * Real.exp (δ ^ 2 * (k : ℝ)) * Real.exp (-(δ ^ 2 * (k : ℝ))) := by
          rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      _ ≤ Real.exp (δ ^ 2 * (k : ℝ) / 2) * (4 : ℝ) ^ k * Real.exp (-(δ ^ 2 * (k : ℝ))) := hmul
      _ = Real.exp (δ ^ 2 * (k : ℝ) / 2 + -(δ ^ 2 * (k : ℝ))) * (4 : ℝ) ^ k := by
          rw [Real.exp_add]; ring
      _ = Real.exp (-(δ ^ 2 * (k : ℝ) / 2)) * (4 : ℝ) ^ k := by
          congr 2; ring
  have hL : (L.card : ℝ) ≤ Real.exp (-(δ ^ 2 * (k : ℝ) / 2)) * (4 : ℝ) ^ k := by
    have hmarkov : (L.card : ℝ) * Real.exp (δ ^ 2 * (k : ℝ)) ≤
        ∑ q : (Fin k → Bool) × (Fin k → Bool), Real.exp (-(2 * δ) * D q) := by
      calc (L.card : ℝ) * Real.exp (δ ^ 2 * (k : ℝ))
          = ∑ _q ∈ L, Real.exp (δ ^ 2 * (k : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ q ∈ L, Real.exp (-(2 * δ) * D q) := by
            refine Finset.sum_le_sum fun q hq => Real.exp_le_exp.mpr ?_
            simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at hq
            have hmul := mul_lt_mul_of_pos_left hq (show (0 : ℝ) < 2 * δ by linarith)
            linarith
        _ ≤ ∑ q : (Fin k → Bool) × (Fin k → Bool), Real.exp (-(2 * δ) * D q) := by
            refine Finset.sum_le_univ_sum_of_nonneg fun _ => Real.exp_nonneg _
    have hmgf := hamming_mgf k (-(2 * δ))
    have hle : (L.card : ℝ) * Real.exp (δ ^ 2 * (k : ℝ)) ≤
        Real.exp (δ ^ 2 * (k : ℝ) / 2) * (4 : ℝ) ^ k := by
      have hring : (-(2 * δ)) ^ 2 * (k : ℝ) / 8 = δ ^ 2 * (k : ℝ) / 2 := by ring
      rw [hring] at hmgf
      exact hmarkov.trans hmgf
    have hmul := mul_le_mul_of_nonneg_right hle (Real.exp_nonneg (-(δ ^ 2 * (k : ℝ))))
    calc (L.card : ℝ)
        = (L.card : ℝ) * Real.exp (δ ^ 2 * (k : ℝ)) * Real.exp (-(δ ^ 2 * (k : ℝ))) := by
          rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      _ ≤ Real.exp (δ ^ 2 * (k : ℝ) / 2) * (4 : ℝ) ^ k * Real.exp (-(δ ^ 2 * (k : ℝ))) := hmul
      _ = Real.exp (δ ^ 2 * (k : ℝ) / 2 + -(δ ^ 2 * (k : ℝ))) * (4 : ℝ) ^ k := by
          rw [Real.exp_add]; ring
      _ = Real.exp (-(δ ^ 2 * (k : ℝ) / 2)) * (4 : ℝ) ^ k := by
          congr 2; ring
  have hcard :
      ((Finset.univ.filter (fun q : (Fin k → Bool) × (Fin k → Bool) =>
        δ * ((k : ℝ) / 2) < |D q|)).card : ℝ) ≤ (U.card : ℝ) + (L.card : ℝ) := by
    have hnat : (Finset.univ.filter (fun q : (Fin k → Bool) × (Fin k → Bool) =>
        δ * ((k : ℝ) / 2) < |D q|)).card ≤ U.card + L.card :=
      (Finset.card_le_card hsub).trans (Finset.card_union_le U L)
    exact_mod_cast hnat
  linarith

private lemma blmn_linfty {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 3) {n k : ℕ} (hn : 2 ≤ n)
    (hk : 36 / ε ^ 2 * Real.log (n : ℝ) ≤ (k : ℝ))
    (S : (Fin k → ℝ) →ₗ[ℝ] X)
    (hS : ∀ v, (1 - ε / 3) * ‖v‖ ≤ ‖S v‖ ∧ ‖S v‖ ≤ (1 + ε / 3) * ‖v‖) :
    ∃ x : Fin n → X, ∀ i j : Fin n, i ≠ j →
      1 - ε ≤ ‖x i - x j‖ ∧ ‖x i - x j‖ ≤ 1 + ε := by
  have hlog2 : Real.log 2 < 1 := Real.log_two_lt_d9.trans (by norm_num)
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have h36 : (1 : ℝ) ≤ 36 / ε ^ 2 := by
    have hεsq : ε ^ 2 ≤ 1 / 9 := by nlinarith
    have hpos : 0 < ε ^ 2 := by positivity
    rw [le_div_iff₀ hpos]
    linarith
  have hlog_le : Real.log (n : ℝ) ≤ (k : ℝ) * Real.log 2 := by
    have hk_ge : 2 * Real.log (n : ℝ) ≤ (k : ℝ) := by
      have h2 : (2 : ℝ) ≤ 36 / ε ^ 2 := by
        have hεsq : ε ^ 2 ≤ 1 / 9 := by nlinarith
        have hpos : 0 < ε ^ 2 := by positivity
        rw [le_div_iff₀ hpos]
        linarith
      nlinarith
    have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 :=
      lt_trans (by norm_num) Real.log_two_gt_d9
    nlinarith
  have hn_le_2k : n ≤ 2 ^ k := by
    have hreal : (n : ℝ) ≤ (2 : ℝ) ^ k := by
      have hexp := Real.exp_le_exp.mpr hlog_le
      rw [Real.exp_log (by positivity), Real.exp_nat_mul, Real.exp_log (by norm_num)] at hexp
      exact hexp
    exact_mod_cast hreal
  have hcard : Fintype.card (Fin n) ≤ Fintype.card (Fin k → Bool) := by
    simp [hn_le_2k]
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hcard
  refine ⟨fun i => S (fun j => if f i j then (1 : ℝ) else 0), fun i j hij => ?_⟩
  have hne : f i ≠ f j := fun h => hij (f.injective h)
  have hdiff_norm : ‖(fun t : Fin k => if f i t then (1 : ℝ) else 0) -
      (fun t : Fin k => if f j t then (1 : ℝ) else 0)‖ = 1 := by
    have hle : ‖(fun t : Fin k => if f i t then (1 : ℝ) else 0) -
        (fun t : Fin k => if f j t then (1 : ℝ) else 0)‖ ≤ 1 := by
      rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro t
      simp only [Pi.sub_apply, Real.norm_eq_abs]
      cases f i t <;> cases f j t <;> norm_num
    have hge : 1 ≤ ‖(fun t : Fin k => if f i t then (1 : ℝ) else 0) -
        (fun t : Fin k => if f j t then (1 : ℝ) else 0)‖ := by
      have hex : ∃ t : Fin k, f i t ≠ f j t := by
        by_contra hall
        push Not at hall
        exact hne (funext hall)
      obtain ⟨t, ht⟩ := hex
      calc (1 : ℝ) = ‖((fun s : Fin k => if f i s then (1 : ℝ) else 0) -
            (fun s : Fin k => if f j s then (1 : ℝ) else 0)) t‖ := by
              simp only [Pi.sub_apply, Real.norm_eq_abs]
              cases hi : f i t <;> cases hj : f j t <;> simp [hi, hj] at ht ⊢
        _ ≤ ‖(fun s : Fin k => if f i s then (1 : ℝ) else 0) -
            (fun s : Fin k => if f j s then (1 : ℝ) else 0)‖ := norm_le_pi_norm _ t
    exact le_antisymm hle hge
  have hSsub := hS ((fun t => if f i t then (1 : ℝ) else 0) - (fun t => if f j t then (1 : ℝ) else 0))
  rw [map_sub, hdiff_norm, mul_one, mul_one] at hSsub
  constructor <;> linarith

private lemma blmn_lp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {ε p : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 3) (hp : 1 ≤ p) {n k : ℕ} (hn : 2 ≤ n)
    (hk : 36 / ε ^ 2 * Real.log (n : ℝ) ≤ (k : ℝ))
    (S : (Fin k → ℝ) →ₗ[ℝ] X)
    (hS : ∀ v, (1 - ε / 3) * (∑ j : Fin k, |v j| ^ p) ^ p⁻¹ ≤ ‖S v‖ ∧
      ‖S v‖ ≤ (1 + ε / 3) * (∑ j : Fin k, |v j| ^ p) ^ p⁻¹) :
    ∃ x : Fin n → X, ∀ i j : Fin n, i ≠ j →
      1 - ε ≤ ‖x i - x j‖ ∧ ‖x i - x j‖ ≤ 1 + ε := by
  classical
  have hp0 : 0 < p := by linarith
  have hpinv0 : 0 < p⁻¹ := inv_pos.mpr hp0
  have hpinv1 : p⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hp
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hk_pos : (0 : ℝ) < (k : ℝ) := by
    have : 0 < 36 / ε ^ 2 * Real.log (n : ℝ) := by positivity
    linarith
  let r : ℝ := ((k : ℝ) / 2) ^ p⁻¹
  have hr : 0 < r := Real.rpow_pos_of_pos (by linarith) p⁻¹
  let pmap : (Fin k → Bool) → X := fun a => S (fun j => if a j then (1 : ℝ) else 0)
  have hsub :
      Finset.univ.filter (fun q : (Fin k → Bool) × (Fin k → Bool) =>
        ¬ (r * (1 - ε) ≤ ‖pmap q.1 - pmap q.2‖ ∧ ‖pmap q.1 - pmap q.2‖ ≤ r * (1 + ε))) ⊆
      Finset.univ.filter (fun q : (Fin k → Bool) × (Fin k → Bool) =>
        (ε / 3) * ((k : ℝ) / 2) <
          |((Finset.univ.filter (fun j : Fin k => q.1 j ≠ q.2 j)).card : ℝ) - (k : ℝ) / 2|) := by
    intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    by_contra hnot
    push Not at hnot
    have hbounds := abs_le.mp hnot
    let dH : ℝ := ((Finset.univ.filter (fun j : Fin k => q.1 j ≠ q.2 j)).card : ℝ)
    have hsum_eq :
        ∑ j : Fin k, |(if q.1 j then (1 : ℝ) else 0) - (if q.2 j then (1 : ℝ) else 0)| ^ p = dH := by
      have hterm : ∀ j : Fin k,
          |(if q.1 j then (1 : ℝ) else 0) - (if q.2 j then (1 : ℝ) else 0)| ^ p =
            if q.1 j ≠ q.2 j then (1 : ℝ) else 0 := by
        intro j
        cases q.1 j <;> cases q.2 j <;> simp [Real.zero_rpow hp0.ne']
      simp only [hterm, Finset.sum_boole, dH]
    have hSsub := hS ((fun j => if q.1 j then (1 : ℝ) else 0) - (fun j => if q.2 j then (1 : ℝ) else 0))
    simp only [map_sub, Pi.sub_apply, hsum_eq] at hSsub
    have hdH_lo : (1 - ε / 3) * ((k : ℝ) / 2) ≤ dH := by
      have : -((ε / 3) * ((k : ℝ) / 2)) ≤ dH - (k : ℝ) / 2 := hbounds.1
      linarith
    have hdH_hi : dH ≤ (1 + ε / 3) * ((k : ℝ) / 2) := by
      have : dH - (k : ℝ) / 2 ≤ (ε / 3) * ((k : ℝ) / 2) := hbounds.2
      linarith
    have h1m_nonneg : 0 ≤ 1 - ε / 3 := by linarith
    have h1m_le1 : 1 - ε / 3 ≤ 1 := by linarith
    have h1p_ge1 : 1 ≤ 1 + ε / 3 := by linarith
    have hrpow_lo : (1 - ε / 3) * r ≤ dH ^ p⁻¹ := by
      calc (1 - ε / 3) * r
          = (1 - ε / 3) ^ (1 : ℝ) * r := by rw [Real.rpow_one]
        _ ≤ (1 - ε / 3) ^ p⁻¹ * r := by
            refine mul_le_mul_of_nonneg_right ?_ hr.le
            exact Real.rpow_le_rpow_of_exponent_ge (by linarith) h1m_le1 hpinv1
        _ = ((1 - ε / 3) * ((k : ℝ) / 2)) ^ p⁻¹ := by
            rw [Real.mul_rpow h1m_nonneg (by linarith)]
        _ ≤ dH ^ p⁻¹ := Real.rpow_le_rpow (by positivity) hdH_lo hpinv0.le
    have hrpow_hi : dH ^ p⁻¹ ≤ (1 + ε / 3) * r := by
      calc dH ^ p⁻¹
          ≤ ((1 + ε / 3) * ((k : ℝ) / 2)) ^ p⁻¹ :=
            Real.rpow_le_rpow (by positivity) hdH_hi hpinv0.le
        _ = (1 + ε / 3) ^ p⁻¹ * r := by
            rw [Real.mul_rpow (by linarith) (by linarith)]
        _ ≤ (1 + ε / 3) ^ (1 : ℝ) * r := by
            refine mul_le_mul_of_nonneg_right ?_ hr.le
            exact Real.rpow_le_rpow_of_exponent_le h1p_ge1 hpinv1
        _ = (1 + ε / 3) * r := by rw [Real.rpow_one]
    have hgood_lo : r * (1 - ε) ≤ ‖pmap q.1 - pmap q.2‖ := by
      have h1 : (1 - ε / 3) * ((1 - ε / 3) * r) ≤ ‖pmap q.1 - pmap q.2‖ :=
        (mul_le_mul_of_nonneg_left hrpow_lo h1m_nonneg).trans hSsub.1
      have h2 : r * (1 - ε) ≤ (1 - ε / 3) * ((1 - ε / 3) * r) := by nlinarith
      exact h2.trans h1
    have hgood_hi : ‖pmap q.1 - pmap q.2‖ ≤ r * (1 + ε) := by
      have h1 : ‖pmap q.1 - pmap q.2‖ ≤ (1 + ε / 3) * ((1 + ε / 3) * r) :=
        hSsub.2.trans (mul_le_mul_of_nonneg_left hrpow_hi (by linarith))
      have h2 : (1 + ε / 3) * ((1 + ε / 3) * r) ≤ r * (1 + ε) := by nlinarith
      exact h1.trans h2
    exact hq ⟨hgood_lo, hgood_hi⟩
  have hbad_le :
      ((Finset.univ.filter (fun q : (Fin k → Bool) × (Fin k → Bool) =>
        ¬ (r * (1 - ε) ≤ ‖pmap q.1 - pmap q.2‖ ∧ ‖pmap q.1 - pmap q.2‖ ≤ r * (1 + ε)))).card : ℝ) ≤
      2 * Real.exp (-((ε / 3) ^ 2 * (k : ℝ) / 2)) * (4 : ℝ) ^ k := by
    have hcard : ((Finset.univ.filter (fun q : (Fin k → Bool) × (Fin k → Bool) =>
        ¬ (r * (1 - ε) ≤ ‖pmap q.1 - pmap q.2‖ ∧ ‖pmap q.1 - pmap q.2‖ ≤ r * (1 + ε)))).card : ℝ) ≤
        ((Finset.univ.filter (fun q : (Fin k → Bool) × (Fin k → Bool) =>
          (ε / 3) * ((k : ℝ) / 2) <
            |((Finset.univ.filter (fun j : Fin k => q.1 j ≠ q.2 j)).card : ℝ) -
              (k : ℝ) / 2|)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    exact hcard.trans (hoeffding_hamming k (by linarith))
  have hexp_le : Real.exp (-((ε / 3) ^ 2 * (k : ℝ) / 2)) * ((n : ℝ) ^ 2) ≤ 1 := by
    have harg : 2 * Real.log (n : ℝ) ≤ (ε / 3) ^ 2 * (k : ℝ) / 2 := by
      have hεsq : 0 < ε ^ 2 := by positivity
      have hmul := mul_le_mul_of_nonneg_left hk (show (0 : ℝ) ≤ ε ^ 2 / 18 by positivity)
      have hlhs : ε ^ 2 / 18 * (36 / ε ^ 2 * Real.log (n : ℝ)) = 2 * Real.log (n : ℝ) := by
        field_simp [hε0.ne']
        ring
      have hrhs : ε ^ 2 / 18 * (k : ℝ) = (ε / 3) ^ 2 * (k : ℝ) / 2 := by ring
      linarith
    have hnsq : (n : ℝ) ^ 2 = Real.exp (2 * Real.log (n : ℝ)) := by
      rw [mul_comm, Real.exp_mul, Real.exp_log (by positivity)]
      norm_num
    rw [hnsq, ← Real.exp_add]
    exact Real.exp_le_one_iff.mpr (by linarith)
  have hstrict : (n : ℝ) * ((n : ℝ) - 1) < (n : ℝ) ^ 2 := by
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  have hcardA : ((Fintype.card (Fin k → Bool) : ℝ) ^ 2) = (4 : ℝ) ^ k := by
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have hbad_strict :
      ((Finset.univ.filter (fun q : (Fin k → Bool) × (Fin k → Bool) =>
        ¬ (r * (1 - ε) ≤ ‖pmap q.1 - pmap q.2‖ ∧ ‖pmap q.1 - pmap q.2‖ ≤ r * (1 + ε)))).card : ℝ) *
        (n : ℝ) * ((n : ℝ) - 1) < 2 * ((Fintype.card (Fin k → Bool) : ℝ) ^ 2) := by
    rw [hcardA]
    have hnn_nonneg : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) := by
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith
    calc ((Finset.univ.filter (fun q : (Fin k → Bool) × (Fin k → Bool) =>
            ¬ (r * (1 - ε) ≤ ‖pmap q.1 - pmap q.2‖ ∧ ‖pmap q.1 - pmap q.2‖ ≤ r * (1 + ε)))).card : ℝ) *
            (n : ℝ) * ((n : ℝ) - 1)
        = ((Finset.univ.filter (fun q : (Fin k → Bool) × (Fin k → Bool) =>
            ¬ (r * (1 - ε) ≤ ‖pmap q.1 - pmap q.2‖ ∧ ‖pmap q.1 - pmap q.2‖ ≤ r * (1 + ε)))).card : ℝ) *
            ((n : ℝ) * ((n : ℝ) - 1)) := by ring
      _ ≤ (2 * Real.exp (-((ε / 3) ^ 2 * (k : ℝ) / 2)) * (4 : ℝ) ^ k) *
            ((n : ℝ) * ((n : ℝ) - 1)) :=
          mul_le_mul_of_nonneg_right hbad_le hnn_nonneg
      _ < (2 * Real.exp (-((ε / 3) ^ 2 * (k : ℝ) / 2)) * (4 : ℝ) ^ k) * ((n : ℝ) ^ 2) :=
          mul_lt_mul_of_pos_left hstrict (by positivity)
      _ = 2 * (4 : ℝ) ^ k * (Real.exp (-((ε / 3) ^ 2 * (k : ℝ) / 2)) * (n : ℝ) ^ 2) := by ring
      _ ≤ 2 * (4 : ℝ) ^ k * 1 := mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ = 2 * (4 : ℝ) ^ k := mul_one _
  exact clique_extraction pmap hr hn hbad_strict

private lemma volumetric_packing_large_eps {ε : ℝ} (hε : 1 / 3 < ε) (hε1 : ε < 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ), 2 ≤ n → ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
        [CompleteSpace X] [FiniteDimensional ℝ X],
        C * Real.log (n : ℝ) ≤ (Module.finrank ℝ X : ℝ) →
        ∃ x : Fin n → X, ∀ i j : Fin n, i ≠ j →
          1 - ε ≤ ‖x i - x j‖ ∧ ‖x i - x j‖ ≤ 1 + ε := by
  classical
  let r : ℝ := 2 * (1 - ε) / (1 + ε)
  have hr_pos : 0 < r := by
    have : 0 < 1 - ε := by linarith
    have : 0 < 1 + ε := by linarith
    positivity
  have hr_lt1 : r < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  have hinv_gt1 : 1 < 1 / r := by
    rw [lt_div_iff₀ hr_pos, one_mul]
    exact hr_lt1
  have hlog_pos : 0 < Real.log (1 / r) := Real.log_pos hinv_gt1
  refine ⟨1 / Real.log (1 / r), by positivity, ?_⟩
  intro n hn X _ _ _ _ hdim
  let : MeasurableSpace X := borel X
  have : BorelSpace X := ⟨rfl⟩
  let μ : MeasureTheory.Measure X := MeasureTheory.Measure.addHaar
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hd_pos : 0 < Module.finrank ℝ X := by
    have : (0 : ℝ) < (Module.finrank ℝ X : ℝ) := by
      have : 0 < 1 / Real.log (1 / r) * Real.log (n : ℝ) := by positivity
      linarith
    exact_mod_cast this
  have : Nontrivial X := Module.nontrivial_of_finrank_pos hd_pos
  have hball_pos : 0 < μ (Metric.ball (0 : X) 1) :=
    Metric.measure_ball_pos μ 0 zero_lt_one
  have hball_lt_top : μ (Metric.ball (0 : X) 1) < ⊤ :=
    (MeasureTheory.measure_mono Metric.ball_subset_closedBall).trans_lt
      (MeasureTheory.measure_closedBall_lt_top)
  have hhalf_pos : 0 < μ (Metric.ball (0 : X) (r / 2)) :=
    Metric.measure_ball_pos μ 0 (by linarith)
  have hbig_lt_top : μ (Metric.closedBall (0 : X) (1 + r / 2)) < ⊤ :=
    MeasureTheory.measure_closedBall_lt_top
  let Good : Finset X → Prop := fun s =>
    (∀ x ∈ s, x ∈ Metric.closedBall (0 : X) 1) ∧
    (∀ x ∈ s, ∀ y ∈ s, x ≠ y → r ≤ dist x y)
  have hbound : ∃ M : ℕ, ∀ s : Finset X, Good s → s.card ≤ M := by
    have hM_real : 0 ≤ (μ (Metric.closedBall (0 : X) (1 + r / 2))).toReal /
        (μ (Metric.ball (0 : X) (r / 2))).toReal := by positivity
    refine ⟨Nat.ceil ((μ (Metric.closedBall (0 : X) (1 + r / 2))).toReal /
        (μ (Metric.ball (0 : X) (r / 2))).toReal), fun s hs => ?_⟩
    have hdisj : Set.Pairwise (s : Set X) (fun x y => Disjoint (Metric.ball x (r / 2)) (Metric.ball y (r / 2))) := by
      intro x hx y hy hxy
      rw [Set.disjoint_left]
      intro z hzx hzy
      have h1 : dist z x < r / 2 := Metric.mem_ball.mp hzx
      have h2 : dist z y < r / 2 := Metric.mem_ball.mp hzy
      have h3 : dist x y ≤ dist x z + dist z y := dist_triangle x z y
      rw [dist_comm x z] at h3
      have h4 := hs.2 x hx y hy hxy
      linarith
    have hsub : (⋃ x ∈ s, Metric.ball x (r / 2)) ⊆ Metric.closedBall (0 : X) (1 + r / 2) := by
      intro z hz
      simp only [Set.mem_iUnion, Metric.mem_ball] at hz
      obtain ⟨x, hx, hzx⟩ := hz
      rw [Metric.mem_closedBall]
      have hx1 : dist x 0 ≤ 1 := Metric.mem_closedBall.mp (hs.1 x hx)
      have := dist_triangle z x 0
      linarith
    have hmeas : (s.card : ENNReal) * μ (Metric.ball (0 : X) (r / 2)) ≤
        μ (Metric.closedBall (0 : X) (1 + r / 2)) := by
      calc (s.card : ENNReal) * μ (Metric.ball (0 : X) (r / 2))
          = ∑ _x ∈ s, μ (Metric.ball (0 : X) (r / 2)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = ∑ x ∈ s, μ (Metric.ball x (r / 2)) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            exact (MeasureTheory.Measure.addHaar_ball_center μ x (r / 2)).symm
        _ = μ (⋃ x ∈ s, Metric.ball x (r / 2)) :=
            (MeasureTheory.measure_biUnion_finset hdisj (fun _ _ => measurableSet_ball)).symm
        _ ≤ μ (Metric.closedBall (0 : X) (1 + r / 2)) := MeasureTheory.measure_mono hsub
    have hhalf_lt_top : μ (Metric.ball (0 : X) (r / 2)) < ⊤ :=
      (MeasureTheory.measure_mono Metric.ball_subset_closedBall).trans_lt
        MeasureTheory.measure_closedBall_lt_top
    have hhalf_toReal_pos : 0 < (μ (Metric.ball (0 : X) (r / 2))).toReal :=
      ENNReal.toReal_pos hhalf_pos.ne' hhalf_lt_top.ne
    have hreal : (s.card : ℝ) * (μ (Metric.ball (0 : X) (r / 2))).toReal ≤
        (μ (Metric.closedBall (0 : X) (1 + r / 2))).toReal := by
      have htr := ENNReal.toReal_mono hbig_lt_top.ne hmeas
      simpa [ENNReal.toReal_mul] using htr
    have hdiv : (s.card : ℝ) ≤ (μ (Metric.closedBall (0 : X) (1 + r / 2))).toReal /
        (μ (Metric.ball (0 : X) (r / 2))).toReal := by
      rwa [le_div_iff₀ hhalf_toReal_pos]
    exact Nat.le_ceil _ |> fun h => by exact_mod_cast hdiv.trans h
  obtain ⟨M, hM⟩ := hbound
  let kmax := Nat.findGreatest (fun k => ∃ s : Finset X, Good s ∧ s.card = k) M
  have hkmax_spec : ∃ s : Finset X, Good s ∧ s.card = kmax :=
    Nat.findGreatest_spec (P := fun k => ∃ s : Finset X, Good s ∧ s.card = k)
      (Nat.zero_le M) ⟨∅, ⟨fun _ h => absurd h (Finset.notMem_empty _),
        fun _ h => absurd h (Finset.notMem_empty _)⟩, rfl⟩
  obtain ⟨s, hsGood, hscard⟩ := hkmax_spec
  have hcover : Metric.closedBall (0 : X) 1 ⊆ ⋃ x ∈ s, Metric.ball x r := by
    intro y hy
    by_contra hnot
    simp only [Set.mem_iUnion, Metric.mem_ball, not_exists, not_lt] at hnot
    have hy_not_mem : y ∉ s := by
      intro hym
      have := hnot y hym
      rw [dist_self] at this
      linarith
    have hinsGood : Good (insert y s) := by
      refine ⟨?_, ?_⟩
      · intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hzs
        · exact hy
        · exact hsGood.1 z hzs
      · intro a ha b hb hab
        rcases Finset.mem_insert.mp ha with rfl | has <;>
          rcases Finset.mem_insert.mp hb with rfl | hbs
        · exact absurd rfl hab
        · exact hnot b hbs
        · rw [dist_comm]; exact hnot a has
        · exact hsGood.2 a has b hbs hab
    have hinsCard : (insert y s).card = kmax + 1 := by
      rw [Finset.card_insert_of_notMem hy_not_mem, hscard]
    have hleM : kmax + 1 ≤ M := hinsCard ▸ hM (insert y s) hinsGood
    have hgt : kmax + 1 ≤ kmax :=
      Nat.le_findGreatest hleM ⟨insert y s, hinsGood, hinsCard⟩
    omega
  have hvol_le : μ (Metric.closedBall (0 : X) 1) ≤
      (s.card : ENNReal) * ENNReal.ofReal (r ^ Module.finrank ℝ X) * μ (Metric.ball (0 : X) 1) := by
    calc μ (Metric.closedBall (0 : X) 1)
        ≤ μ (⋃ x ∈ s, Metric.ball x r) := MeasureTheory.measure_mono hcover
      _ ≤ ∑ x ∈ s, μ (Metric.ball x r) := MeasureTheory.measure_biUnion_finset_le s _
      _ = ∑ _x ∈ s, (ENNReal.ofReal (r ^ Module.finrank ℝ X) * μ (Metric.ball (0 : X) 1)) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          exact MeasureTheory.Measure.addHaar_ball_of_pos μ x hr_pos
      _ = (s.card : ENNReal) * (ENNReal.ofReal (r ^ Module.finrank ℝ X) * μ (Metric.ball (0 : X) 1)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = (s.card : ENNReal) * ENNReal.ofReal (r ^ Module.finrank ℝ X) * μ (Metric.ball (0 : X) 1) := by
          rw [mul_assoc]
  rw [MeasureTheory.Measure.addHaar_unitClosedBall_eq_addHaar_unitBall] at hvol_le
  have h1_le : (1 : ℝ) ≤ (s.card : ℝ) * r ^ Module.finrank ℝ X := by
    have hball_toReal_pos : 0 < (μ (Metric.ball (0 : X) 1)).toReal :=
      ENNReal.toReal_pos hball_pos.ne' hball_lt_top.ne
    have htr : (μ (Metric.ball (0 : X) 1)).toReal ≤
        ((s.card : ENNReal) * ENNReal.ofReal (r ^ Module.finrank ℝ X) *
          μ (Metric.ball (0 : X) 1)).toReal :=
      ENNReal.toReal_mono (by finiteness) hvol_le
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal (by positivity)] at htr
    nlinarith
  have hpow_le : (1 / r) ^ Module.finrank ℝ X ≤ (s.card : ℝ) := by
    rw [one_div, inv_pow]
    calc (r ^ Module.finrank ℝ X)⁻¹ = (r ^ Module.finrank ℝ X)⁻¹ * 1 := (mul_one _).symm
      _ ≤ (r ^ Module.finrank ℝ X)⁻¹ * ((s.card : ℝ) * r ^ Module.finrank ℝ X) :=
          mul_le_mul_of_nonneg_left h1_le (by positivity)
      _ = (s.card : ℝ) := by
          have hrpow : r ^ Module.finrank ℝ X ≠ 0 := by positivity
          field_simp [hrpow]
  have hn_le_s : n ≤ s.card := by
    have hlog_ineq : Real.log (n : ℝ) ≤ (Module.finrank ℝ X : ℝ) * Real.log (1 / r) := by
      have hmul := mul_le_mul_of_nonneg_right hdim hlog_pos.le
      have : 1 / Real.log (1 / r) * Real.log (n : ℝ) * Real.log (1 / r) = Real.log (n : ℝ) := by
        field_simp [hlog_pos.ne']
      linarith
    have hreal : (n : ℝ) ≤ (1 / r) ^ Module.finrank ℝ X := by
      have hexp := Real.exp_le_exp.mpr hlog_ineq
      rw [Real.exp_log (by positivity), Real.exp_nat_mul, Real.exp_log (by positivity)] at hexp
      exact hexp
    exact_mod_cast hreal.trans hpow_le
  have hcard_emb : Fintype.card (Fin n) ≤ Fintype.card s := by
    simp [hn_le_s]
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hcard_emb
  refine ⟨fun i => ((1 + ε) / 2) • (f i : X), fun i j hij => ?_⟩
  have hne : (f i : X) ≠ (f j : X) := fun h => hij (f.injective (Subtype.ext h))
  have hdist_lo : r ≤ ‖(f i : X) - (f j : X)‖ := by
    rw [← dist_eq_norm]
    exact hsGood.2 (f i) (f i).2 (f j) (f j).2 hne
  have hdist_hi : ‖(f i : X) - (f j : X)‖ ≤ 2 := by
    have h1 : ‖(f i : X)‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hsGood.1 (f i) (f i).2
    have h2 : ‖(f j : X)‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hsGood.1 (f j) (f j).2
    calc ‖(f i : X) - (f j : X)‖ ≤ ‖(f i : X)‖ + ‖(f j : X)‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := add_le_add h1 h2
      _ = 2 := by norm_num
  have hscale_pos : 0 < (1 + ε) / 2 := by linarith
  have hnorm : ‖((1 + ε) / 2) • (f i : X) - ((1 + ε) / 2) • (f j : X)‖ =
      ((1 + ε) / 2) * ‖(f i : X) - (f j : X)‖ := by
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hscale_pos]
  rw [hnorm]
  constructor
  · calc 1 - ε = ((1 + ε) / 2) * r := by simp only [r]; field_simp [show (1 + ε) ≠ 0 by linarith]
      _ ≤ ((1 + ε) / 2) * ‖(f i : X) - (f j : X)‖ :=
          mul_le_mul_of_nonneg_left hdist_lo hscale_pos.le
  · calc ((1 + ε) / 2) * ‖(f i : X) - (f j : X)‖ ≤ ((1 + ε) / 2) * 2 :=
        mul_le_mul_of_nonneg_left hdist_hi hscale_pos.le
      _ = 1 + ε := by ring

private lemma high_dvoretzky_of_H1 {C₀ c : ℝ} (hC0 : 0 < C₀) (hc : 0 < c)
    (hTal : ∀ (m : ℕ) (F : (Fin m → ℝ) → ℝ),
      ConvexOn ℝ Set.univ F →
      (∀ u v, (F u - F v) ^ 2 ≤ ∑ k : Fin m, (u k - v k) ^ 2) →
      ∀ t : ℝ, 0 ≤ t →
        ((Finset.univ.filter (fun a : Fin m → Bool =>
          t < |F (fun k => if a k then (1 : ℝ) else -1) -
            ((Finset.univ : Finset (Fin m → Bool)).sum
              (fun b => F (fun k => if b k then (1 : ℝ) else -1))) / (2 : ℝ) ^ m|)).card : ℝ) ≤
          C₀ * Real.exp (-c * t ^ 2) * (2 : ℝ) ^ m)
    {ε α : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hα : 0 < α)
    {d n : ℕ} (hd : 1 ≤ d) (hn : 2 ≤ n)
    (hdim : (2 * (max 0 (Real.log C₀) / Real.log 2 + 2) / (c * ε ^ 2 * α ^ 2)) *
      Real.log (n : ℝ) ≤ (d : ℝ))
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (T : (Fin d → ℝ) →ₗ[ℝ] X)
    (hTlip : ∀ v, ‖T v‖ ^ 2 ≤ ∑ k : Fin d, (v k) ^ 2)
    (hTavg : α * Real.sqrt (d : ℝ) ≤
      ((Finset.univ : Finset ((Fin d → Bool) × (Fin d → Bool))).sum
        (fun p => ‖T (fun k => (if p.1 k then (1 : ℝ) else -1) -
          (if p.2 k then (1 : ℝ) else -1))‖)) / (4 : ℝ) ^ d) :
    ∃ x : Fin n → X, ∀ i j : Fin n, i ≠ j →
      1 - ε ≤ ‖x i - x j‖ ∧ ‖x i - x j‖ ≤ 1 + ε := by
  classical
  let L : (Fin (2 * d) → ℝ) →ₗ[ℝ] X :=
    { toFun := fun w => (Real.sqrt 2)⁻¹ •
        T (fun k : Fin d => w ⟨k.1, by omega⟩ - w ⟨d + k.1, by omega⟩)
      map_add' := fun u v => by
        have hsub : (fun k : Fin d => (u + v) ⟨k.1, by omega⟩ - (u + v) ⟨d + k.1, by omega⟩) =
            (fun k : Fin d => u ⟨k.1, by omega⟩ - u ⟨d + k.1, by omega⟩) +
            (fun k : Fin d => v ⟨k.1, by omega⟩ - v ⟨d + k.1, by omega⟩) := by
          funext k; simp only [Pi.add_apply]; ring
        rw [hsub, map_add, smul_add]
      map_smul' := fun a u => by
        have hsm : (fun k : Fin d => (a • u) ⟨k.1, by omega⟩ - (a • u) ⟨d + k.1, by omega⟩) =
            a • (fun k : Fin d => u ⟨k.1, by omega⟩ - u ⟨d + k.1, by omega⟩) := by
          funext k; simp only [Pi.smul_apply, smul_eq_mul]; ring
        rw [hsm, map_smul, smul_comm, RingHom.id_apply] }
  let F : (Fin (2 * d) → ℝ) → ℝ := fun w => ‖L w‖
  have hFconv : ConvexOn ℝ Set.univ F := by
    refine ⟨convex_univ, fun u _ v _ a b ha hb _ => ?_⟩
    simp only [F, map_add, map_smul]
    calc ‖a • L u + b • L v‖ ≤ ‖a • L u‖ + ‖b • L v‖ := norm_add_le _ _
      _ = |a| * ‖L u‖ + |b| * ‖L v‖ := by rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ = a * ‖L u‖ + b * ‖L v‖ := by rw [abs_of_nonneg ha, abs_of_nonneg hb]
  have hFlip : ∀ u v : Fin (2 * d) → ℝ, (F u - F v) ^ 2 ≤ ∑ k : Fin (2 * d), (u k - v k) ^ 2 := by
    intro u v
    have hrev : |F u - F v| ≤ ‖L (u - v)‖ := by
      simp only [F, map_sub]
      exact abs_norm_sub_norm_le (L u) (L v)
    have hsq : (F u - F v) ^ 2 ≤ ‖L (u - v)‖ ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hrev 2
    have hLnorm : ‖L (u - v)‖ ^ 2 = (1 / 2 : ℝ) *
        ‖T (fun k : Fin d => (u ⟨k.1, by omega⟩ - v ⟨k.1, by omega⟩) -
          (u ⟨d + k.1, by omega⟩ - v ⟨d + k.1, by omega⟩))‖ ^ 2 := by
      have harg : (fun k : Fin d => (u - v) ⟨k.1, by omega⟩ - (u - v) ⟨d + k.1, by omega⟩) =
          (fun k : Fin d => (u ⟨k.1, by omega⟩ - v ⟨k.1, by omega⟩) -
            (u ⟨d + k.1, by omega⟩ - v ⟨d + k.1, by omega⟩)) := by
        funext k; simp only [Pi.sub_apply]
      simp only [L, LinearMap.coe_mk, AddHom.coe_mk, harg, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr zero_lt_two)), mul_pow, inv_pow,
        Real.sq_sqrt zero_le_two, one_div]
    have hTle := hTlip (fun k : Fin d => (u ⟨k.1, by omega⟩ - v ⟨k.1, by omega⟩) -
      (u ⟨d + k.1, by omega⟩ - v ⟨d + k.1, by omega⟩))
    have hsum_split :
        ∑ k : Fin d, ((u ⟨k.1, by omega⟩ - v ⟨k.1, by omega⟩) ^ 2 +
          (u ⟨d + k.1, by omega⟩ - v ⟨d + k.1, by omega⟩) ^ 2) =
        ∑ j : Fin (2 * d), (u j - v j) ^ 2 := by
      rw [Finset.sum_add_distrib]
      have h2d : 2 * d = d + d := two_mul d
      let efin : Fin d ⊕ Fin d ≃ Fin (2 * d) :=
        (finSumFinEquiv).trans (finCongr h2d.symm)
      rw [← Equiv.sum_comp efin, Fintype.sum_sum_type]
      rfl
    have hquad :
        (1 / 2 : ℝ) * ∑ k : Fin d, ((u ⟨k.1, by omega⟩ - v ⟨k.1, by omega⟩) -
          (u ⟨d + k.1, by omega⟩ - v ⟨d + k.1, by omega⟩)) ^ 2 ≤
        ∑ k : Fin d, ((u ⟨k.1, by omega⟩ - v ⟨k.1, by omega⟩) ^ 2 +
          (u ⟨d + k.1, by omega⟩ - v ⟨d + k.1, by omega⟩) ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      nlinarith [sq_nonneg ((u ⟨k.1, by omega⟩ - v ⟨k.1, by omega⟩) +
        (u ⟨d + k.1, by omega⟩ - v ⟨d + k.1, by omega⟩))]
    calc (F u - F v) ^ 2 ≤ ‖L (u - v)‖ ^ 2 := hsq
      _ = (1 / 2 : ℝ) * ‖T (fun k : Fin d => (u ⟨k.1, by omega⟩ - v ⟨k.1, by omega⟩) -
            (u ⟨d + k.1, by omega⟩ - v ⟨d + k.1, by omega⟩))‖ ^ 2 := hLnorm
      _ ≤ (1 / 2 : ℝ) * ∑ k : Fin d, ((u ⟨k.1, by omega⟩ - v ⟨k.1, by omega⟩) -
            (u ⟨d + k.1, by omega⟩ - v ⟨d + k.1, by omega⟩)) ^ 2 :=
          mul_le_mul_of_nonneg_left hTle (by norm_num)
      _ ≤ ∑ k : Fin d, ((u ⟨k.1, by omega⟩ - v ⟨k.1, by omega⟩) ^ 2 +
            (u ⟨d + k.1, by omega⟩ - v ⟨d + k.1, by omega⟩) ^ 2) := hquad
      _ = ∑ j : Fin (2 * d), (u j - v j) ^ 2 := hsum_split
  let eqv : (Fin d → Bool) × (Fin d → Bool) ≃ (Fin (2 * d) → Bool) :=
    { toFun := fun p j => if h : j.1 < d then p.1 ⟨j.1, h⟩ else p.2 ⟨j.1 - d, by omega⟩
      invFun := fun a => (fun k => a ⟨k.1, by omega⟩, fun k => a ⟨d + k.1, by omega⟩)
      left_inv := fun ⟨a, b⟩ => by
        apply Prod.ext
        · funext k; simp [k.2]
        · funext k
          have hnot : ¬ (d + k.1 < d) := by omega
          simp [hnot]
      right_inv := fun a => by
        funext j
        by_cases h : j.1 < d
        · simp [h]
        · have hsub : d + (j.1 - d) = j.1 := by omega
          simp [h, hsub] }
  have hFeqv : ∀ p : (Fin d → Bool) × (Fin d → Bool),
      F (fun j => if eqv p j then (1 : ℝ) else -1) =
        (Real.sqrt 2)⁻¹ * ‖T (fun k => (if p.1 k then (1 : ℝ) else -1) -
          (if p.2 k then (1 : ℝ) else -1))‖ := by
    intro p
    have harg : (fun k : Fin d =>
        (if eqv p ⟨k.1, by omega⟩ then (1 : ℝ) else -1) -
          (if eqv p ⟨d + k.1, by omega⟩ then (1 : ℝ) else -1)) =
        (fun k : Fin d => (if p.1 k then (1 : ℝ) else -1) -
          (if p.2 k then (1 : ℝ) else -1)) := by
      funext k
      have hnot : ¬ (d + k.1 < d) := by omega
      simp [eqv, k.2, hnot]
    simp only [F, L, LinearMap.coe_mk, AddHom.coe_mk, harg, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr zero_lt_two))]
  let μ : ℝ := ((Finset.univ : Finset ((Fin d → Bool) × (Fin d → Bool))).sum
    (fun p => ‖T (fun k => (if p.1 k then (1 : ℝ) else -1) -
      (if p.2 k then (1 : ℝ) else -1))‖)) / (4 : ℝ) ^ d
  have hμ_pos : 0 < μ := by
    have hsqrt : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hd)
    exact lt_of_lt_of_le (mul_pos hα hsqrt) hTavg
  have h2pow : (2 : ℝ) ^ (2 * d) = (4 : ℝ) ^ d := by
    rw [pow_mul]; norm_num
  have havg_eq :
      ((Finset.univ : Finset (Fin (2 * d) → Bool)).sum
        (fun b => F (fun k => if b k then (1 : ℝ) else -1))) / (2 : ℝ) ^ (2 * d) =
      (Real.sqrt 2)⁻¹ * μ := by
    rw [← Equiv.sum_comp eqv]
    simp only [hFeqv, ← Finset.mul_sum, h2pow, μ, mul_div_assoc]
  let t : ℝ := ε * ((Real.sqrt 2)⁻¹ * μ)
  have ht_nonneg : 0 ≤ t := by positivity
  have hTal_inst := hTal (2 * d) F hFconv hFlip t ht_nonneg
  rw [havg_eq, h2pow] at hTal_inst
  let pmap : (Fin d → Bool) → X := fun a => T (fun k => if a k then (1 : ℝ) else -1)
  have hbad_card :
      (Finset.univ.filter (fun p : (Fin d → Bool) × (Fin d → Bool) =>
        ¬ (μ * (1 - ε) ≤ ‖pmap p.1 - pmap p.2‖ ∧ ‖pmap p.1 - pmap p.2‖ ≤ μ * (1 + ε)))).card =
      (Finset.univ.filter (fun a : Fin (2 * d) → Bool =>
        t < |F (fun k => if a k then (1 : ℝ) else -1) - (Real.sqrt 2)⁻¹ * μ|)).card := by
    refine Finset.card_bij (fun p _ => eqv p) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      rw [hFeqv p, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr zero_lt_two))]
      have hsub_map : pmap p.1 - pmap p.2 =
          T (fun k => (if p.1 k then (1 : ℝ) else -1) - (if p.2 k then (1 : ℝ) else -1)) := by
        simp only [pmap, ← map_sub]
        rfl
      rw [hsub_map] at hp
      have hgt : ε * μ < |‖T (fun k => (if p.1 k then (1 : ℝ) else -1) -
          (if p.2 k then (1 : ℝ) else -1))‖ - μ| := by
        by_contra hle
        push Not at hle
        have habs := abs_le.mp hle
        exact hp ⟨by linarith, by linarith⟩
      calc t = (Real.sqrt 2)⁻¹ * (ε * μ) := by simp only [t]; ring
        _ < (Real.sqrt 2)⁻¹ * |‖T (fun k => (if p.1 k then (1 : ℝ) else -1) -
            (if p.2 k then (1 : ℝ) else -1))‖ - μ| :=
          mul_lt_mul_of_pos_left hgt (inv_pos.mpr (Real.sqrt_pos.mpr zero_lt_two))
    · intro p1 _ p2 _ h
      exact eqv.injective h
    · intro a ha
      refine ⟨eqv.symm a, ?_, eqv.apply_symm_apply a⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      have hfa := hFeqv (eqv.symm a)
      rw [eqv.apply_symm_apply] at hfa
      rw [hfa, ← mul_sub, abs_mul,
        abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr zero_lt_two))] at ha
      have hsub_map : pmap (eqv.symm a).1 - pmap (eqv.symm a).2 =
          T (fun k => (if (eqv.symm a).1 k then (1 : ℝ) else -1) -
            (if (eqv.symm a).2 k then (1 : ℝ) else -1)) := by
        simp only [pmap, ← map_sub]
        rfl
      rw [hsub_map]
      have hgt : ε * μ < |‖T (fun k => (if (eqv.symm a).1 k then (1 : ℝ) else -1) -
          (if (eqv.symm a).2 k then (1 : ℝ) else -1))‖ - μ| := by
        have ht' : t = (Real.sqrt 2)⁻¹ * (ε * μ) := by simp only [t]; ring
        rw [ht'] at ha
        exact lt_of_mul_lt_mul_left ha (inv_nonneg.mpr (Real.sqrt_nonneg 2))
      intro hok
      have hle : |‖T (fun k => (if (eqv.symm a).1 k then (1 : ℝ) else -1) -
          (if (eqv.symm a).2 k then (1 : ℝ) else -1))‖ - μ| ≤ ε * μ := by
        rw [abs_le]
        constructor <;> linarith [hok.1, hok.2]
      linarith
  have ht2_ge : c * ε ^ 2 * α ^ 2 / 2 * (d : ℝ) ≤ c * t ^ 2 := by
    have hμsq : α ^ 2 * (d : ℝ) ≤ μ ^ 2 := by
      have h := pow_le_pow_left₀ (by positivity) hTavg 2
      simpa [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)] using h
    have ht2 : t ^ 2 = (1 / 2 : ℝ) * ε ^ 2 * μ ^ 2 := by
      simp only [t, mul_pow, inv_pow, Real.sq_sqrt zero_le_two, one_div]
      ring
    rw [ht2]
    have : (1 / 2 : ℝ) * ε ^ 2 * (α ^ 2 * (d : ℝ)) ≤ (1 / 2 : ℝ) * ε ^ 2 * μ ^ 2 :=
      mul_le_mul_of_nonneg_left hμsq (by positivity)
    nlinarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogn_ge : Real.log 2 ≤ Real.log (n : ℝ) :=
    Real.log_le_log zero_lt_two (by exact_mod_cast hn)
  have hexp_le : C₀ * Real.exp (-c * t ^ 2) * (n : ℝ) ^ 2 ≤ 1 := by
    have hct_ge : Real.log C₀ + 2 * Real.log (n : ℝ) ≤ c * t ^ 2 := by
      have h1 : (max 0 (Real.log C₀) / Real.log 2 + 2) * Real.log (n : ℝ) ≤
          c * ε ^ 2 * α ^ 2 / 2 * (d : ℝ) := by
        have hpos : 0 < c * ε ^ 2 * α ^ 2 := by positivity
        have hmul := mul_le_mul_of_nonneg_left hdim (show (0 : ℝ) ≤ c * ε ^ 2 * α ^ 2 / 2 by positivity)
        have hsimp : c * ε ^ 2 * α ^ 2 / 2 *
            (2 * (max 0 (Real.log C₀) / Real.log 2 + 2) / (c * ε ^ 2 * α ^ 2) * Real.log (n : ℝ)) =
            (max 0 (Real.log C₀) / Real.log 2 + 2) * Real.log (n : ℝ) := by
          field_simp [hpos.ne']
        linarith
      have h2 : max 0 (Real.log C₀) ≤ max 0 (Real.log C₀) / Real.log 2 * Real.log (n : ℝ) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hlog2_pos]
        exact mul_le_mul_of_nonneg_left hlogn_ge (le_max_left 0 _)
      have h3 : Real.log C₀ ≤ max 0 (Real.log C₀) := le_max_right 0 _
      linarith
    have hC0_eq : C₀ = Real.exp (Real.log C₀) := (Real.exp_log hC0).symm
    have hnsq_eq : (n : ℝ) ^ 2 = Real.exp (2 * Real.log (n : ℝ)) := by
      rw [mul_comm, Real.exp_mul, Real.exp_log (by positivity)]
      norm_num
    rw [hC0_eq, hnsq_eq, ← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_one_iff.mpr (by linarith)
  have hstrict : (n : ℝ) * ((n : ℝ) - 1) < (n : ℝ) ^ 2 := by
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  have hcardA : ((Fintype.card (Fin d → Bool) : ℝ) ^ 2) = (4 : ℝ) ^ d := by
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have hbad_strict :
      ((Finset.univ.filter (fun p : (Fin d → Bool) × (Fin d → Bool) =>
        ¬ (μ * (1 - ε) ≤ ‖pmap p.1 - pmap p.2‖ ∧ ‖pmap p.1 - pmap p.2‖ ≤ μ * (1 + ε)))).card : ℝ) *
        (n : ℝ) * ((n : ℝ) - 1) < 2 * ((Fintype.card (Fin d → Bool) : ℝ) ^ 2) := by
    rw [hbad_card, hcardA]
    have hnn_nonneg : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) := by
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith
    calc ((Finset.univ.filter (fun a : Fin (2 * d) → Bool =>
            t < |F (fun k => if a k then (1 : ℝ) else -1) - (Real.sqrt 2)⁻¹ * μ|)).card : ℝ) *
            (n : ℝ) * ((n : ℝ) - 1)
        = ((Finset.univ.filter (fun a : Fin (2 * d) → Bool =>
            t < |F (fun k => if a k then (1 : ℝ) else -1) - (Real.sqrt 2)⁻¹ * μ|)).card : ℝ) *
            ((n : ℝ) * ((n : ℝ) - 1)) := by ring
      _ ≤ (C₀ * Real.exp (-c * t ^ 2) * (4 : ℝ) ^ d) * ((n : ℝ) * ((n : ℝ) - 1)) :=
          mul_le_mul_of_nonneg_right hTal_inst hnn_nonneg
      _ < (C₀ * Real.exp (-c * t ^ 2) * (4 : ℝ) ^ d) * ((n : ℝ) ^ 2) :=
          mul_lt_mul_of_pos_left hstrict (by positivity)
      _ = (4 : ℝ) ^ d * (C₀ * Real.exp (-c * t ^ 2) * (n : ℝ) ^ 2) := by ring
      _ ≤ (4 : ℝ) ^ d * 1 := mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ < 2 * (4 : ℝ) ^ d := by linarith [show (0 : ℝ) < (4 : ℝ) ^ d by positivity]
  exact clique_extraction pmap hμ_pos hn hbad_strict

def H1 : Prop :=
  ∃ C₀ c : ℝ, 0 < C₀ ∧ 0 < c ∧
    ∀ (m : ℕ) (F : (Fin m → ℝ) → ℝ),
      ConvexOn ℝ Set.univ F →
      (∀ u v, (F u - F v) ^ 2 ≤ ∑ k : Fin m, (u k - v k) ^ 2) →
      ∀ t : ℝ, 0 ≤ t →
        ((Finset.univ.filter (fun a : Fin m → Bool =>
          t < |F (fun k => if a k then (1 : ℝ) else -1) -
            ((Finset.univ : Finset (Fin m → Bool)).sum
              (fun b => F (fun k => if b k then (1 : ℝ) else -1))) / (2 : ℝ) ^ m|)).card : ℝ) ≤
          C₀ * Real.exp (-c * t ^ 2) * (2 : ℝ) ^ m

def H2 : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X],
    1 ≤ Module.finrank ℝ X →
    ∃ (e : (Fin (Module.finrank ℝ X) → ℝ) ≃ₗ[ℝ] X)
      (m : ℕ) (u : Fin m → Fin (Module.finrank ℝ X) → ℝ) (c : Fin m → ℝ),
      (∀ x, ‖e x‖ ^ 2 ≤ ∑ k, (x k) ^ 2) ∧
      (∀ i, 0 < c i ∧ ∑ k, (u i k) ^ 2 = 1 ∧ ‖e (u i)‖ = 1 ∧
        ∀ x, |∑ k, u i k * x k| ≤ ‖e x‖) ∧
      (∀ x : Fin (Module.finrank ℝ X) → ℝ,
        ∑ i, c i * (∑ k, u i k * x k) ^ 2 = ∑ k, (x k) ^ 2)

def H3 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 3 →
    ∃ α β C : ℝ, 0 < α ∧ 0 < β ∧ 0 < C ∧
      ∀ (d n : ℕ) (N : (Fin d → ℝ) → ℝ),
        1 ≤ d → 2 ≤ n → C * Real.log (n : ℝ) ≤ (d : ℝ) →
        (∀ a x, N (a • x) = |a| * N x) →
        (∀ x y, N (x + y) ≤ N x + N y) →
        (∀ x, N x ^ 2 ≤ ∑ k : Fin d, (x k) ^ 2) →
        (∃ (m : ℕ) (u : Fin m → Fin d → ℝ) (c : Fin m → ℝ),
          (∀ i, 0 < c i ∧ ∑ k : Fin d, (u i k) ^ 2 = 1 ∧ N (u i) = 1 ∧
            ∀ x, |∑ k : Fin d, u i k * x k| ≤ N x) ∧
          (∀ x : Fin d → ℝ, ∑ i : Fin m, c i * (∑ k : Fin d, u i k * x k) ^ 2 =
            ∑ k : Fin d, (x k) ^ 2)) →
        (∀ T : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ),
          (∀ v, N (T v) ^ 2 ≤ ∑ k : Fin d, (v k) ^ 2) →
          ((Finset.univ : Finset ((Fin d → Bool) × (Fin d → Bool))).sum
            (fun p => N (T (fun k => (if p.1 k then (1 : ℝ) else -1) -
              (if p.2 k then (1 : ℝ) else -1))))) / (4 : ℝ) ^ d < α * Real.sqrt (d : ℝ)) →
        (∀ (k : ℕ) (S : (Fin k → ℝ) →ₗ[ℝ] (Fin d → ℝ)),
          β * (d : ℝ) ≤ (k : ℝ) →
          ¬ (∀ v, (1 - ε / 3) * ‖v‖ ≤ N (S v) ∧ N (S v) ≤ (1 + ε / 3) * ‖v‖)) →
        (∀ (k : ℕ) (p : ℝ) (S : (Fin k → ℝ) →ₗ[ℝ] (Fin d → ℝ)),
          1 ≤ p → β * (d : ℝ) ≤ (k : ℝ) →
          ¬ (∀ v, (1 - ε / 3) * (∑ j : Fin k, |v j| ^ p) ^ p⁻¹ ≤ N (S v) ∧
            N (S v) ≤ (1 + ε / 3) * (∑ j : Fin k, |v j| ^ p) ^ p⁻¹)) →
        ∃ x : Fin n → Fin d → ℝ, ∀ i j : Fin n, i ≠ j →
          1 - ε ≤ N (x i - x j) ∧ N (x i - x j) ≤ 1 + ε

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_188161.main := by
  intro h1 h2 h3 ε hε0 hε1
  by_cases hlarge : 1 / 3 < ε
  · exact volumetric_packing_large_eps hlarge hε1
  · push Not at hlarge
    obtain ⟨C₀, c, hC0, hc, hTal⟩ := h1
    obtain ⟨α, β, C₃, hα, hβ, hC3, hCore⟩ := h3 ε hε0 hlarge
    let C₁ : ℝ := 2 * (max 0 (Real.log C₀) / Real.log 2 + 2) / (c * ε ^ 2 * α ^ 2)
    let C₂ : ℝ := 36 / (ε ^ 2 * β)
    let C : ℝ := max (max C₁ C₂) C₃
    have hC1_pos : 0 < C₁ := by
      have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
      have hnum : 0 < max 0 (Real.log C₀) / Real.log 2 + 2 := by
        have : 0 ≤ max 0 (Real.log C₀) / Real.log 2 := div_nonneg (le_max_left 0 _) hlog2.le
        linarith
      positivity
    have hC_pos : 0 < C := lt_of_lt_of_le hC3 (le_max_right _ _)
    refine ⟨C, hC_pos, ?_⟩
    intro n hn X _ _ _ _ hdim
    have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    have hd_pos : 1 ≤ Module.finrank ℝ X := by
      have : (0 : ℝ) < (Module.finrank ℝ X : ℝ) := by
        have : 0 < C * Real.log (n : ℝ) := mul_pos hC_pos hlogn_pos
        linarith
      exact_mod_cast this
    obtain ⟨e, m, u, cw, hJohn_lip, hJohn_contact, hJohn_id⟩ := h2 X hd_pos
    let d := Module.finrank ℝ X
    let N : (Fin d → ℝ) → ℝ := fun v => ‖e v‖
    have hdim1 : C₁ * Real.log (n : ℝ) ≤ (d : ℝ) := by
      have hle : C₁ ≤ C := (le_max_left C₁ C₂).trans (le_max_left _ C₃)
      exact (mul_le_mul_of_nonneg_right hle hlogn_pos.le).trans hdim
    have hdim2 : C₂ * Real.log (n : ℝ) ≤ (d : ℝ) := by
      have hle : C₂ ≤ C := (le_max_right C₁ C₂).trans (le_max_left _ C₃)
      exact (mul_le_mul_of_nonneg_right hle hlogn_pos.le).trans hdim
    have hdim3 : C₃ * Real.log (n : ℝ) ≤ (d : ℝ) := by
      have hle : C₃ ≤ C := le_max_right _ C₃
      exact (mul_le_mul_of_nonneg_right hle hlogn_pos.le).trans hdim
    by_cases hHigh : ∃ T : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ),
        (∀ v, N (T v) ^ 2 ≤ ∑ k : Fin d, (v k) ^ 2) ∧
        α * Real.sqrt (d : ℝ) ≤
          ((Finset.univ : Finset ((Fin d → Bool) × (Fin d → Bool))).sum
            (fun p => N (T (fun k => (if p.1 k then (1 : ℝ) else -1) -
              (if p.2 k then (1 : ℝ) else -1))))) / (4 : ℝ) ^ d
    · obtain ⟨T, hTlip, hTavg⟩ := hHigh
      exact high_dvoretzky_of_H1 hC0 hc hTal hε0 hε1 hα hd_pos hn hdim1
        (e.toLinearMap.comp T) hTlip hTavg
    · by_cases hLinf : ∃ (k : ℕ) (S : (Fin k → ℝ) →ₗ[ℝ] (Fin d → ℝ)),
          β * (d : ℝ) ≤ (k : ℝ) ∧
          (∀ v, (1 - ε / 3) * ‖v‖ ≤ N (S v) ∧ N (S v) ≤ (1 + ε / 3) * ‖v‖)
      · obtain ⟨k, S, hkβ, hS⟩ := hLinf
        have hk : 36 / ε ^ 2 * Real.log (n : ℝ) ≤ (k : ℝ) := by
          have hmul := mul_le_mul_of_nonneg_left hdim2 hβ.le
          have hsimp : β * (C₂ * Real.log (n : ℝ)) = 36 / ε ^ 2 * Real.log (n : ℝ) := by
            simp only [C₂]
            field_simp [hβ.ne']
          linarith
        exact blmn_linfty hε0 hlarge hn hk (e.toLinearMap.comp S) hS
      · by_cases hLp : ∃ (k : ℕ) (p : ℝ) (S : (Fin k → ℝ) →ₗ[ℝ] (Fin d → ℝ)),
            1 ≤ p ∧ β * (d : ℝ) ≤ (k : ℝ) ∧
            (∀ v, (1 - ε / 3) * (∑ j : Fin k, |v j| ^ p) ^ p⁻¹ ≤ N (S v) ∧
              N (S v) ≤ (1 + ε / 3) * (∑ j : Fin k, |v j| ^ p) ^ p⁻¹)
        · obtain ⟨k, p, S, hp, hkβ, hS⟩ := hLp
          have hk : 36 / ε ^ 2 * Real.log (n : ℝ) ≤ (k : ℝ) := by
            have hmul := mul_le_mul_of_nonneg_left hdim2 hβ.le
            have hsimp : β * (C₂ * Real.log (n : ℝ)) = 36 / ε ^ 2 * Real.log (n : ℝ) := by
              simp only [C₂]
              field_simp [hβ.ne']
            linarith
          exact blmn_lp hε0 hlarge hp hn hk (e.toLinearMap.comp S) hS
        · push Not at hHigh
          obtain ⟨y, hy⟩ := hCore d n N hd_pos hn hdim3
            (fun a v => by simp [N, map_smul, norm_smul, Real.norm_eq_abs])
            (fun v w => by simp only [N, map_add]; exact norm_add_le _ _)
            hJohn_lip
            ⟨m, u, cw, hJohn_contact, hJohn_id⟩
            hHigh
            (fun k S hkβ hS => hLinf ⟨k, S, hkβ, hS⟩)
            (fun k p S hp hkβ hS => hLp ⟨k, p, S, hp, hkβ, hS⟩)
          refine ⟨fun i => e (y i), fun i j hij => ?_⟩
          have hsub : e (y i) - e (y j) = e (y i - y j) := (map_sub e (y i) (y j)).symm
          rw [hsub]
          exact hy i j hij

end OMA.R_mo_188161_R2
