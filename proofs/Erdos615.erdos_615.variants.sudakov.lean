import FormalConjectures.ErdosProblems.«615»

namespace OMA.E615
open Filter SimpleGraph Finset Real

private lemma exists_indep {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    ∃ I ⊆ S, G.IsIndepSet (I : Set V) ∧ S.card ≤ I.card + ((S ×ˢ S).filter fun p => G.Adj p.1 p.2).card := by
  refine Finset.strongInductionOn S fun S ih => ?_
  by_cases hS : G.IsIndepSet (S : Set V)
  · exact ⟨S, Subset.rfl, hS, by simp⟩
  obtain ⟨x, hx, y, hy, _, hxy⟩ : ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ G.Adj x y := by by_contra! h; exact hS h
  obtain ⟨I, hIS, hIi, hIc⟩ := ih (S.erase x) (erase_ssubset hx)
  refine ⟨I, hIS.trans (erase_subset x S), hIi, ?_⟩
  have hsub : insert (x, y) (((S.erase x) ×ˢ (S.erase x)).filter fun p => G.Adj p.1 p.2) ⊆ (S ×ˢ S).filter fun p => G.Adj p.1 p.2 := fun p hp => by
    rcases mem_insert.1 hp with rfl | hp
    · simp [hx, hy, hxy]
    · simp only [mem_filter, mem_product] at hp ⊢; exact ⟨⟨mem_of_mem_erase hp.1.1, mem_of_mem_erase hp.1.2⟩, hp.2⟩
  have hc := (card_insert_of_notMem (by simp : (x, y) ∉ ((S.erase x) ×ˢ (S.erase x)).filter fun p => G.Adj p.1 p.2)).symm.trans_le (card_le_card hsub)
  have he := card_erase_add_one hx; omega

private lemma card_tuple {n : ℕ} (P : Fin n → Prop) [DecidablePred P] (t : ℕ) :
    (univ.filter fun T : Fin t → Fin n => ∀ i, P (T i)).card = (univ.filter P).card ^ t := by
  rw [← Fintype.card_coe, ← Fintype.card_coe,
    Fintype.card_congr ((Equiv.subtypeEquivRight fun T => mem_filter.trans (and_iff_right (mem_univ _))).trans
      ((Equiv.subtypePiEquivPi (p := fun (_ : Fin t) (v : Fin n) => P v)).trans
        (Equiv.arrowCongr (Equiv.refl _) (Equiv.subtypeEquivRight fun v => (mem_filter.trans (and_iff_right (mem_univ _))).symm)))),
    Fintype.card_fun, Fintype.card_fin]

theorem main : type_of% @Erdos615.erdos_615.variants.sudakov := fun f hf ε hε => by
  classical
  let δ : ℝ := min ε (1 / 4)
  have hδpos : 0 < δ := lt_min hε (by norm_num)
  have hδle : δ ≤ ε := min_le_left _ _
  have hδq : δ ≤ 1 / 4 := min_le_right _ _
  let L : ℝ := log (1 / (2 * δ))
  have hLpos : 0 < L := log_pos ((lt_div_iff₀ (by linarith)).2 (by linarith))
  let M : ℝ := sqrt (200 * L) + 12 * L + 8
  have hM0 : 0 ≤ M := by dsimp [M]; linarith [sqrt_nonneg (200 * L)]
  filter_upwards [(tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (1 : ℝ),
    hf.eventually (eventually_ge_atTop M), eventually_ge_atTop 2] with n hlog hfdiv hn2 G hK4 hα
  change 1 ≤ log n at hlog
  have hn1 : 1 ≤ n := by omega
  have hnR : (0 : ℝ) < n := by positivity
  have hsqrt1 : (1 : ℝ) ≤ sqrt (log n) := one_le_sqrt.2 hlog
  have hsqrtp : 0 < sqrt (log n) := by linarith
  have hspl : f n = (f n / sqrt (log n)) * sqrt (log n) := by field_simp
  have hfM : M ≤ f n := by rw [hspl]; exact (mul_one M).symm.trans_le (mul_le_mul hfdiv hsqrt1 (by norm_num) (hM0.trans hfdiv))
  have hf8 : 8 ≤ f n := by dsimp [M] at hfM; linarith [sqrt_nonneg (200 * L)]
  have hf12 : 12 * L ≤ f n := by dsimp [M] at hfM; linarith [sqrt_nonneg (200 * L)]
  have hfsq : 200 * L * log n ≤ (f n) ^ 2 := by
    have hst : sqrt (200 * L) * sqrt (log n) ≤ f n := by
      rw [hspl]; exact (mul_le_mul_of_nonneg_right (by dsimp [M]; linarith) hsqrtp.le).trans (mul_le_mul_of_nonneg_right hfdiv hsqrtp.le)
    have h2 := pow_le_pow_left₀ (by positivity) hst 2
    rwa [mul_pow, sq_sqrt (by linarith), sq_sqrt (by linarith)] at h2
  let t : ℕ := ⌈2 * log n / f n⌉₊ + 2
  have ht1 : 1 ≤ t := by dsimp [t]; omega
  have hxt : 2 * log n / f n + 2 ≤ (t : ℝ) := by dsimp [t]; push_cast; linarith [Nat.le_ceil (2 * log n / f n)]
  have hxt2 : (t : ℝ) < 2 * log n / f n + 3 := by dsimp [t]; push_cast; linarith [Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 2 * log n / f n by positivity)]
  have htf : 2 * log n + 2 * f n ≤ (t : ℝ) * f n := by
    have := mul_le_mul_of_nonneg_right hxt (show 0 ≤ f n by linarith)
    rw [show (2 * log n / f n + 2) * f n = 2 * log n + 2 * f n by field_simp] at this; exact this
  have htL : (t : ℝ) * L < f n / 2 := by
    have h1 := mul_lt_mul_of_pos_right hxt2 hLpos
    have h2 : (2 * log n / f n + 3) * L = 2 * L * log n / f n + 3 * L := by field_simp
    have h3 : 2 * L * log n / f n ≤ f n / 100 := (div_le_iff₀ (by linarith)).2 (by nlinarith [hfsq])
    linarith
  let α : ℝ := n * exp (-(f n))
  have hB : (n : ℝ) ^ 2 * (α / n) ^ t ≤ α := by
    rw [show α / n = exp (-(f n)) by dsimp [α]; field_simp, ← exp_nat_mul]
    have h1 : exp ((t : ℝ) * -(f n)) ≤ exp (-(2 * log n + 2 * f n)) := exp_le_exp.2 (by linarith)
    have h2 : (n : ℝ) ^ 2 * exp (-(2 * log n + 2 * f n)) = exp (-(2 * f n)) := by
      rw [show -(2 * log n + 2 * f n) = -(2 * log n) + -(2 * f n) by ring, exp_add,
        show exp (-(2 * log n)) = ((n : ℝ) ^ 2)⁻¹ by rw [show 2 * log n = log ((n : ℝ) ^ 2) by rw [log_pow]; push_cast; ring, exp_neg, exp_log (by positivity)]]
      field_simp
    have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    calc (n : ℝ) ^ 2 * exp ((t : ℝ) * -(f n)) ≤ exp (-(2 * f n)) := (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq h2
      _ ≤ exp (-(f n)) := exp_le_exp.2 (by linarith)
      _ ≤ n * exp (-(f n)) := (one_mul _).symm.trans_le (mul_le_mul_of_nonneg_right hn1' (exp_pos _).le)
  have hA : 2 * α < (n : ℝ) * (2 * δ) ^ t := by
    have he2δ : (2 * δ) ^ t = exp (-((t : ℝ) * L)) := by
      rw [← exp_log (show 0 < 2 * δ by linarith), ← exp_nat_mul, show log (2 * δ) = -L by dsimp [L]; rw [one_div, log_inv, neg_neg]]; congr 1; ring
    have h2le : 2 ≤ exp (f n / 2) := (log_le_iff_le_exp (by norm_num)).1 (by linarith [log_two_lt_d9])
    have he2 : 2 * exp (-(f n)) ≤ exp (-(f n / 2)) := by
      rw [show -(f n / 2) = -(f n) + f n / 2 by ring, exp_add, mul_comm (2 : ℝ)]; exact mul_le_mul_of_nonneg_left h2le (exp_pos _).le
    rw [he2δ]; dsimp [α]
    exact (mul_le_mul_of_nonneg_left he2 hnR.le).trans_lt (mul_lt_mul_of_pos_left (exp_lt_exp.2 (by linarith)) hnR) |>.trans_eq' (by ring)
  by_contra hcon
  have hm : δ * (n : ℝ) ^ 2 < G.edgeFinset.card := (mul_le_mul_of_nonneg_right hδle (by positivity)).trans_lt (not_le.1 hcon)
  let cmn (T : Fin t → Fin n) := univ.filter fun u => ∀ i, G.Adj u (T i)
  let apr (T : Fin t → Fin n) := ((cmn T ×ˢ cmn T).filter fun p => G.Adj p.1 p.2).card
  have hsumA : (n : ℝ) ^ (t + 1) * (2 * δ) ^ t ≤ ∑ T : Fin t → Fin n, ((cmn T).card : ℝ) := by
    have hcmn : ∑ T : Fin t → Fin n, ((cmn T).card : ℝ) = ∑ u : Fin n, (G.degree u : ℝ) ^ t := by
      simp_rw [cmn, natCast_card_filter]; rw [sum_comm]
      refine sum_congr rfl fun u _ => ?_
      rw [sum_boole, card_tuple (G.Adj u) t, Nat.cast_pow]; congr 2
      rw [← G.card_neighborFinset_eq_degree]; congr 1; ext v; simp [mem_neighborFinset]
    rw [hcmn]
    have hD : 2 * δ * (n : ℝ) ^ 2 ≤ ∑ u : Fin n, (G.degree u : ℝ) := by
      have : (∑ u : Fin n, (G.degree u : ℝ)) = 2 * G.edgeFinset.card := by exact_mod_cast G.sum_degrees_eq_twice_card_edges
      linarith
    have hJ := pow_sum_le_card_mul_sum_pow (s := (univ : Finset (Fin n))) (f := fun u => (G.degree u : ℝ)) (fun _ _ => Nat.cast_nonneg _) (t - 1)
    rw [card_univ, Fintype.card_fin, Nat.sub_add_cancel ht1] at hJ
    have hkey : (2 * δ) ^ t * (n : ℝ) ^ (2 * t) ≤ (∑ u : Fin n, (G.degree u : ℝ) ^ t) * (n : ℝ) ^ (t - 1) := by
      rw [show (2 * δ) ^ t * (n : ℝ) ^ (2 * t) = (2 * δ * (n : ℝ) ^ 2) ^ t by rw [mul_pow (2 * δ), ← pow_mul]]
      exact (pow_le_pow_left₀ (by positivity) hD t).trans (hJ.trans_eq (mul_comm _ _))
    have h1 := (div_le_iff₀ (show (0 : ℝ) < (n : ℝ) ^ (t - 1) by positivity)).2 hkey
    rw [div_eq_mul_inv, mul_assoc, ← pow_sub₀ (n : ℝ) hnR.ne' (by omega : t - 1 ≤ 2 * t), show 2 * t - (t - 1) = t + 1 by omega, mul_comm] at h1
    exact h1
  have hsumP : ∑ T : Fin t → Fin n, ((apr T : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 * α ^ t := by
    have hapr (T : Fin t → Fin n) : ((apr T : ℕ) : ℝ) = ∑ x : Fin n, ∑ y : Fin n, if x ∈ cmn T ∧ y ∈ cmn T ∧ G.Adj x y then (1 : ℝ) else 0 := by
      dsimp only [apr]; rw [natCast_card_filter, sum_product, sum_filter]
      refine sum_congr rfl fun x _ => ?_; rw [sum_filter]; by_cases hx : ∀ i, G.Adj x (T i)
      · rw [if_pos hx]; refine sum_congr rfl fun y _ => ?_; by_cases hy : ∀ i, G.Adj y (T i) <;> by_cases hxy : G.Adj x y <;> simp [cmn, hx, hy, hxy]
      · rw [if_neg hx]; simp [cmn, hx]
    simp_rw [hapr]; rw [sum_comm]; simp_rw [sum_comm (s := (univ : Finset (Fin t → Fin n)))]
    refine (sum_le_sum (g := fun _ => ∑ _ : Fin n, α ^ t) fun x _ => sum_le_sum fun y _ => ?_).trans_eq
      (by simp [sum_const]; ring)
    by_cases hxy : G.Adj x y
    · have hf : (univ.filter fun T : Fin t → Fin n => x ∈ cmn T ∧ y ∈ cmn T ∧ G.Adj x y) = univ.filter fun T => ∀ i, G.Adj x (T i) ∧ G.Adj y (T i) :=
        filter_congr fun T _ => by simp [cmn, hxy, forall_and]
      rw [sum_boole, hf, card_tuple (fun v => G.Adj x v ∧ G.Adj y v) t, Nat.cast_pow]
      have hne : univ.filter (fun v => G.Adj x v ∧ G.Adj y v) = G.neighborFinset x ∩ G.neighborFinset y := by ext v; simp [mem_neighborFinset]
      rw [hne]
      have hind : G.IsIndepSet ((G.neighborFinset x ∩ G.neighborFinset y : Finset (Fin n)) : Set (Fin n)) := fun z hz w hw _ hzw => by
        simp only [coe_inter, Set.mem_inter_iff, mem_coe, mem_neighborFinset] at hz hw
        exact hK4 {x, y, z, w} ((((isNClique_one.2 ⟨w, rfl⟩).insert (by simp [hzw])).insert (by simp [hz.2, hw.2])).insert (by simp [hz.1, hw.1, hxy]))
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) ((show ((G.neighborFinset x ∩ G.neighborFinset y).card : ℝ) ≤ G.indepNum by exact_mod_cast hind.card_le_indepNum).trans hα) t
    · simp [hxy]; exact pow_nonneg ((Nat.cast_nonneg _).trans hα) t
  obtain ⟨T, hT⟩ : ∃ T : Fin t → Fin n, α < (cmn T).card - (apr T : ℝ) := by
    by_contra! hc
    have hle : ∑ T : Fin t → Fin n, ((cmn T).card - (apr T : ℝ)) ≤ (n : ℝ) ^ t * α :=
      (sum_le_sum fun T _ => hc T).trans_eq (by simp [sum_const])
    rw [sum_sub_distrib] at hle
    have hmul := mul_lt_mul_of_pos_left (show α + (n : ℝ) ^ 2 * (α / n) ^ t < n * (2 * δ) ^ t by linarith) (show (0 : ℝ) < (n : ℝ) ^ t by positivity)
    rw [mul_add, show (n : ℝ) ^ t * ((n : ℝ) ^ 2 * (α / n) ^ t) = (n : ℝ) ^ 2 * α ^ t by rw [div_pow]; field_simp,
      show (n : ℝ) ^ t * (n * (2 * δ) ^ t) = (n : ℝ) ^ (t + 1) * (2 * δ) ^ t by rw [pow_succ]; ring] at hmul
    linarith
  obtain ⟨I, _, hIi, hIc⟩ := exists_indep G (cmn T)
  have h1 : (I.card : ℝ) ≤ G.indepNum := by exact_mod_cast hIi.card_le_indepNum
  have h2 : ((cmn T).card : ℝ) ≤ I.card + apr T := by exact_mod_cast hIc
  linarith

end OMA.E615

theorem OMA.solution : type_of% @Erdos615.erdos_615.variants.sudakov := OMA.E615.main
