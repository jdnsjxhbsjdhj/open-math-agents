import OMAStatements.S_mo_348663

open OMA.S_mo_348663 Finset PowerSeries Filter Topology

namespace OMA.P348663

/-! ### Young diagrams and partitions -/

theorem card_eq (μ : YoungDiagram) : μ.card = μ.rowLens.sum := by
  have h : ∀ c ∈ μ.cells, c.1 ∈ Finset.range (μ.colLen 0) := by
    rintro ⟨i, j⟩ hc
    rw [Finset.mem_range, ← YoungDiagram.mem_iff_lt_colLen]
    exact μ.up_left_mem le_rfl (Nat.zero_le j) (YoungDiagram.mem_cells _ |>.1 hc)
  have h1 : μ.cells.card = ∑ i ∈ Finset.range (μ.colLen 0), μ.rowLen i := by
    rw [Finset.card_eq_sum_card_fiberwise h]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [YoungDiagram.rowLen_eq_card]; rfl
  rw [show μ.card = μ.cells.card from rfl, h1, YoungDiagram.rowLens, Finset.sum_range, ← List.sum_ofFn]
  congr 1
  apply List.ext_getElem <;> simp

def toPart (n : ℕ) (μ : {μ : YoungDiagram // μ.card = n}) : Nat.Partition n where
  parts := μ.1.rowLens
  parts_pos := fun {i} hi => μ.1.pos_of_mem_rowLens i (Multiset.mem_coe.1 hi)
  parts_sum := by rw [Multiset.sum_coe, ← card_eq, μ.2]

theorem toPart_bij (n : ℕ) : Function.Bijective (toPart n) := by
  constructor
  · intro μ ν h
    have h1 : (μ.1.rowLens : Multiset ℕ) = ν.1.rowLens := congrArg Nat.Partition.parts h
    have h2 := List.Perm.eq_of_sortedGE μ.1.rowLens_sorted ν.1.rowLens_sorted (Multiset.coe_eq_coe.1 h1)
    refine Subtype.ext (YoungDiagram.equivListRowLens.injective (Subtype.ext h2))
  · intro p
    have hs : (p.parts.sort (· ≥ ·)).SortedGE := (Multiset.pairwise_sort p.parts (· ≥ ·)).sortedGE
    have hp : ∀ x ∈ p.parts.sort (· ≥ ·), 0 < x := fun x hx => p.parts_pos ((Multiset.mem_sort _).1 hx)
    have e : (YoungDiagram.ofRowLens _ hs).rowLens = p.parts.sort (· ≥ ·) :=
      YoungDiagram.rowLens_ofRowLens_eq_self hp
    refine ⟨⟨YoungDiagram.ofRowLens _ hs, ?_⟩, ?_⟩
    · rw [card_eq, e, ← Multiset.sum_coe, Multiset.sort_eq, p.parts_sum]
    · apply Nat.Partition.ext
      show ((YoungDiagram.ofRowLens _ hs).rowLens : Multiset ℕ) = p.parts
      rw [e, Multiset.sort_eq]

noncomputable def ydEquiv (n : ℕ) : {μ : YoungDiagram // μ.card = n} ≃ Nat.Partition n :=
  Equiv.ofBijective _ (toPart_bij n)

instance fin_one (n : ℕ) : Finite {μ : YoungDiagram // μ.card = n} := Finite.of_equiv _ (ydEquiv n).symm

/-! ### Families of diagrams -/

abbrev Fam (e n : ℕ) : Type := {μ : Fin e → YoungDiagram // ∑ i, (μ i).card = n}

/-- Splitting off the first diagram. -/
def split (e n : ℕ) : Fam (e + 1) n ≃
    Σ p : {p : ℕ × ℕ // p ∈ HasAntidiagonal.antidiagonal n}, {μ : YoungDiagram // μ.card = p.1.1} × Fam e p.1.2 where
  toFun μ := ⟨⟨((μ.1 0).card, ∑ i, (Fin.tail μ.1 i).card), 
    HasAntidiagonal.mem_antidiagonal.2 ((Fin.sum_univ_succ _).symm.trans μ.2)⟩, ⟨μ.1 0, rfl⟩, ⟨Fin.tail μ.1, rfl⟩⟩
  invFun x := ⟨Fin.cons x.2.1.1 x.2.2.1, by
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [x.2.1.2, x.2.2.2]
    exact HasAntidiagonal.mem_antidiagonal.1 x.1.2⟩
  left_inv μ := by
    apply Subtype.ext
    exact Fin.cons_self_tail μ.1
  right_inv := by
    rintro ⟨⟨⟨a, b⟩, h⟩, ⟨μ, h1⟩, ⟨ν, h2⟩⟩
    dsimp only at h1 h2
    subst h1
    subst h2
    rfl

instance fam_finite (e : ℕ) : ∀ n, Finite (Fam e n) := by
  induction e with
  | zero => intro n; infer_instance
  | succ e ih => intro n; exact Finite.of_equiv _ (split e n).symm

/-- The generating series of partitions. -/
noncomputable def P : ℕ⟦X⟧ := PowerSeries.mk fun n => Fintype.card (Nat.Partition n)

theorem vw_eq (e : ℕ) : ∀ n, VW e n = coeff n (P ^ e) := by
  induction e with
  | zero =>
    intro n
    rw [pow_zero, coeff_one, VW]
    split_ifs with h
    · subst h
      rw [Nat.card_eq_one_iff_unique]
      exact ⟨inferInstance, ⟨⟨Fin.elim0, by simp⟩⟩⟩
    · rw [Nat.card_eq_zero]
      left
      exact ⟨fun μ => h (by have := μ.2; simpa using this.symm)⟩
  | succ e ih =>
    intro n
    have := fam_finite e
    rw [VW, Nat.card_congr (split e n), Nat.card_sigma, pow_succ', coeff_mul,
      ← Finset.sum_coe_sort (HasAntidiagonal.antidiagonal n)]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Nat.card_prod, Nat.card_congr (ydEquiv _), ← ih]
    simp [P, VW]

/-! ### The product formula -/

/-- The geometric series of ratio `X^(k+1)`. -/
noncomputable def geo (k : ℕ) : ℕ⟦X⟧ := PowerSeries.mk fun n => if k + 1 ∣ n then 1 else 0

theorem coeff_mul_geo (F : ℕ⟦X⟧) {k n : ℕ} (h : n ≤ k) : coeff n (F * geo k) = coeff n F := by
  rw [coeff_mul, Finset.sum_eq_single (n, 0)]
  · simp [geo]
  · rintro ⟨a, b⟩ hp hne
    have hab := HasAntidiagonal.mem_antidiagonal.1 hp
    simp only at hab
    have hb : b ≠ 0 := fun hb => hne (by rw [hb] at hab ⊢; rw [← hab]; rfl)
    have : ¬ k + 1 ∣ b := fun hd => by have := Nat.le_of_dvd (Nat.pos_of_ne_zero hb) hd; omega
    simp [geo, this]
  · intro hn
    exact absurd (HasAntidiagonal.mem_antidiagonal.2 (by simp)) hn

theorem coeff_mul_geo_pow (F : ℕ⟦X⟧) {k n : ℕ} (h : n ≤ k) (e : ℕ) : coeff n (F * geo k ^ e) = coeff n F := by
  induction e with
  | zero => simp
  | succ e ih => rw [pow_succ, ← mul_assoc, coeff_mul_geo _ h, ih]

theorem stab (e M K n : ℕ) (hM : M ≤ K) (h : n ≤ K) (K' : ℕ) (hK : K ≤ K') :
    coeff n (∏ k ∈ Finset.Ico M K', geo k ^ e) = coeff n (∏ k ∈ Finset.Ico M K, geo k ^ e) := by
  induction K', hK using Nat.le_induction with
  | base => rfl
  | succ K' hK ih => rw [Finset.prod_Ico_succ_top (hM.trans hK), coeff_mul_geo_pow _ (h.trans hK), ih]

theorem P_coeff (n : ℕ) : coeff n P = coeff n (∏ k ∈ Finset.range n, geo k) := by
  open scoped PowerSeries.WithPiTopology in
  have h := Nat.Partition.hasProd_powerSeriesMk_card_restricted ℕ (fun _ => True)
  have h1 : (PowerSeries.mk fun n => (#(Nat.Partition.restricted n fun _ => True) : ℕ)) = P := by
    ext n
    simp [P, Nat.Partition.restricted]
  have h2 : ∀ i : ℕ, (∑' j : ℕ, (X : ℕ⟦X⟧) ^ ((i + 1) * j)) = geo i := by
    intro i
    apply HasSum.tsum_eq
    rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]
    intro d
    simp only [coeff_X_pow, geo, coeff_mk]
    split_ifs with hd
    · obtain ⟨c, rfl⟩ := hd
      have := hasSum_single (f := fun j : ℕ => if (i + 1) * c = (i + 1) * j then (1 : ℕ) else 0) c (by
        intro j hj
        exact if_neg fun h => hj (Nat.eq_of_mul_eq_mul_left (Nat.succ_pos i) h).symm)
      simpa only [if_true] using this
    · have : (fun j : ℕ => if d = (i + 1) * j then (1 : ℕ) else 0) = fun _ => 0 := by
        funext j
        exact if_neg fun h => hd ⟨j, h⟩
      rw [this]
      exact hasSum_zero
  simp only [if_true, Nat.cast_id, h1, h2] at h
  have h3 := ((PowerSeries.WithPiTopology.continuous_coeff ℕ n).tendsto P).comp h.tendsto_prod_nat
  rw [nhds_discrete, tendsto_pure] at h3
  obtain ⟨N, hN⟩ := (h3.and (eventually_ge_atTop n)).exists
  rw [← hN.1]
  have := stab 1 0 n n (Nat.zero_le _) le_rfl N hN.2
  simp only [pow_one] at this
  show coeff n (∏ i ∈ Finset.range N, geo i) = _
  rw [Finset.range_eq_Ico, Finset.range_eq_Ico]
  exact this

/-- Coefficients of a power depend only on the lower coefficients. -/
theorem pow_congr {F G : ℕ⟦X⟧} {N : ℕ} (h : ∀ n ≤ N, coeff n F = coeff n G) (e : ℕ) :
    ∀ n ≤ N, coeff n (F ^ e) = coeff n (G ^ e) := by
  induction e with
  | zero => intro n _; simp
  | succ e ih =>
    intro n hn
    rw [pow_succ, pow_succ, coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    have := HasAntidiagonal.mem_antidiagonal.1 hp
    rw [ih p.1 (by omega), h p.2 (by omega)]

theorem vw_prod (e : ℕ) {n K : ℕ} (h : n ≤ K) : VW e n = coeff n (∏ k ∈ Finset.Ico 0 K, geo k ^ e) := by
  rw [vw_eq, Finset.prod_pow]
  refine pow_congr (N := K) (fun m hm => ?_) e n h
  rw [P_coeff]
  have := stab 1 0 m m (Nat.zero_le _) le_rfl K hm
  simp only [pow_one] at this
  rw [Finset.range_eq_Ico]
  exact this.symm

/-- The tail of the product. -/
noncomputable def T (e M : ℕ) : ℕ⟦X⟧ := PowerSeries.mk fun n => coeff n (∏ k ∈ Finset.Ico M (M + n), geo k ^ e)

theorem T_coeff (e M n K : ℕ) (h : M + n ≤ K) : coeff n (T e M) = coeff n (∏ k ∈ Finset.Ico M K, geo k ^ e) := by
  rw [T, coeff_mk]
  exact (stab e M (M + n) n (by omega) (by omega) K h).symm

theorem T_low (e M n : ℕ) (h : n ≤ M) : coeff n (T e M) = if n = 0 then 1 else 0 := by
  rw [T_coeff e M n _ le_rfl, stab e M M n le_rfl h _ (by omega)]
  simp [coeff_one]

noncomputable def A (e : ℕ) : ℕ⟦X⟧ := PowerSeries.mk (VW e)

theorem A_eq (e M : ℕ) : A e = (∏ k ∈ Finset.Ico 0 M, geo k ^ e) * T e M := by
  ext n
  rw [A, coeff_mk, vw_prod e (show n ≤ M + n by omega), ← Finset.prod_Ico_consecutive _ (Nat.zero_le M) (by omega : M ≤ M + n),
    coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  have := HasAntidiagonal.mem_antidiagonal.1 hp
  rw [T_coeff e M p.2 (M + n) (by omega)]

theorem geo_inv (k : ℕ) : PowerSeries.map (Nat.castRingHom ℤ) (geo k) * (1 - X ^ (k + 1)) = 1 := by
  ext n
  rw [mul_sub, mul_one, map_sub, coeff_mul_X_pow', coeff_one]
  simp only [coeff_map, geo, coeff_mk]
  by_cases h : k + 1 ≤ n
  · have h1 : n ≠ 0 := by omega
    have h2 : k + 1 ∣ n - (k + 1) ↔ k + 1 ∣ n := ⟨fun hd => by
      have := Nat.dvd_add hd (dvd_refl (k + 1))
      rwa [Nat.sub_add_cancel h] at this, fun hd => Nat.dvd_sub hd dvd_rfl⟩
    simp only [h, if_true, h1, if_false, h2, sub_self]
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have h2 : ¬ k + 1 ∣ n := fun hd => h (Nat.le_of_dvd hn hd)
      simp [h, h2, hn.ne']

theorem goettsche (e N n : ℕ) (h : n ≤ N) : coeff n ((PowerSeries.mk fun n => (VW e n : ℤ)) *
      ∏ k ∈ Finset.range N, (1 - X ^ (k + 1)) ^ e) = if n = 0 then 1 else 0 := by
  have h1 : (PowerSeries.mk fun n => (VW e n : ℤ)) = PowerSeries.map (Nat.castRingHom ℤ) (A e) := by
    ext m; simp [A]
  have h3 : PowerSeries.map (Nat.castRingHom ℤ) (A e) =
      (∏ k ∈ Finset.range N, PowerSeries.map (Nat.castRingHom ℤ) (geo k ^ e)) *
        PowerSeries.map (Nat.castRingHom ℤ) (T e N) := by
    rw [A_eq e N, RingHom.map_mul, map_prod, ← Finset.range_eq_Ico]
  rw [h1, h3, mul_right_comm, ← Finset.prod_mul_distrib]
  have h2 : ∀ k ∈ Finset.range N, PowerSeries.map (Nat.castRingHom ℤ) (geo k ^ e) * (1 - X ^ (k + 1)) ^ e = 1 := by
    intro k _
    rw [map_pow, ← mul_pow, geo_inv, one_pow]
  rw [Finset.prod_congr rfl h2, Finset.prod_const_one, one_mul, coeff_map, T_low e N n h]
  split_ifs <;> simp

/-! ### First values -/

/-- The first five coefficients. -/
def Lo (F : ℕ⟦X⟧) (a b c d e : ℕ) : Prop :=
  coeff 0 F = a ∧ coeff 1 F = b ∧ coeff 2 F = c ∧ coeff 3 F = d ∧ coeff 4 F = e

theorem Lo.mul {F G : ℕ⟦X⟧} {a b c d e a' b' c' d' e' : ℕ} (h : Lo F a b c d e) (h' : Lo G a' b' c' d' e') :
    Lo (F * G) (a * a') (a * b' + b * a') (a * c' + b * b' + c * a') (a * d' + b * c' + c * b' + d * a')
      (a * e' + b * d' + c * c' + d * b' + e * a') := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  obtain ⟨k0, k1, k2, k3, k4⟩ := h'
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ, Finset.sum_range_zero,
      h0, h1, h2, h3, h4, k0, k1, k2, k3, k4, Nat.sub_zero, Nat.reduceSub, zero_add]

theorem lo_geo (k : ℕ) (hk : k ≤ 3) : Lo (geo k) 1 (if k + 1 ∣ 1 then 1 else 0) (if k + 1 ∣ 2 then 1 else 0)
    (if k + 1 ∣ 3 then 1 else 0) (if k + 1 ∣ 4 then 1 else 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [geo]

theorem lo_P : Lo P 1 1 2 3 5 := by
  have h : ∀ n ≤ 4, coeff n P = coeff n (geo 0 * geo 1 * geo 2 * geo 3) := by
    intro n hn
    rw [P_coeff]
    have := stab 1 0 n n (Nat.zero_le _) le_rfl 4 hn
    simp only [pow_one, ← Finset.range_eq_Ico] at this
    rw [← this]
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
  have h1 := (((lo_geo 0 (by omega)).mul (lo_geo 1 (by omega))).mul (lo_geo 2 (by omega))).mul (lo_geo 3 (by omega))
  norm_num at h1
  obtain ⟨h2, h3, h4, h5, h6⟩ := h1
  exact ⟨by rw [h 0 (by omega), h2], by rw [h 1 (by omega), h3], by rw [h 2 (by omega), h4], by rw [h 3 (by omega), h5],
    by rw [h 4 (by omega), h6]⟩

theorem lo_P3 : Lo (P ^ 3) 1 3 9 22 51 := by
  have := (lo_P.mul lo_P).mul lo_P
  norm_num at this
  rw [show P ^ 3 = P * P * P by ring]; exact this

theorem lo_P24 : Lo (P ^ 24) 1 24 324 3200 25650 := by
  have h6 := lo_P3.mul lo_P3
  norm_num at h6
  have h12 := h6.mul h6
  norm_num at h12
  have h24 := h12.mul h12
  norm_num at h24
  rw [show P ^ 24 = P ^ 3 * P ^ 3 * (P ^ 3 * P ^ 3) * (P ^ 3 * P ^ 3 * (P ^ 3 * P ^ 3)) by ring]; exact h24

/-! ### Convergence -/

section analytic
variable {𝕜 : Type} [RCLike 𝕜]

/-- The series converges absolutely at `q`. -/
def Sm (F : ℕ⟦X⟧) (q : 𝕜) : Prop := Summable fun n => ‖((coeff n F : ℕ) : 𝕜) * q ^ n‖

noncomputable def ev (F : ℕ⟦X⟧) (q : 𝕜) : 𝕜 := ∑' n, ((coeff n F : ℕ) : 𝕜) * q ^ n

theorem anti (F G : ℕ⟦X⟧) (q : 𝕜) (n : ℕ) : ∑ p ∈ HasAntidiagonal.antidiagonal n,
    (((coeff p.1 F : ℕ) : 𝕜) * q ^ p.1) * (((coeff p.2 G : ℕ) : 𝕜) * q ^ p.2) = ((coeff n (F * G) : ℕ) : 𝕜) * q ^ n := by
  rw [coeff_mul, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [← HasAntidiagonal.mem_antidiagonal.1 hp, pow_add]
  push_cast; ring

theorem Sm.mul {F G : ℕ⟦X⟧} {q : 𝕜} (hF : Sm F q) (hG : Sm G q) : Sm (F * G) q := by
  have := summable_norm_sum_mul_antidiagonal_of_summable_norm hF hG
  simp only [anti] at this
  exact this

theorem ev_mul {F G : ℕ⟦X⟧} {q : 𝕜} (hF : Sm F q) (hG : Sm G q) : ev (F * G) q = ev F q * ev G q := by
  have := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hF hG
  simp only [anti] at this
  exact this.symm

theorem sm_one (q : 𝕜) : Sm 1 q := by
  refine summable_of_ne_finset_zero (s := {0}) fun n hn => ?_
  have : n ≠ 0 := by simpa using hn
  simp [coeff_one, this]

theorem ev_one (q : 𝕜) : ev 1 q = 1 := by
  rw [ev, tsum_eq_single 0]
  · simp
  · intro n hn; simp [coeff_one, hn]

theorem Sm.pow {F : ℕ⟦X⟧} {q : 𝕜} (hF : Sm F q) (e : ℕ) : Sm (F ^ e) q ∧ ev (F ^ e) q = ev F q ^ e := by
  induction e with
  | zero => simp only [pow_zero]; exact ⟨sm_one q, ev_one q⟩
  | succ e ih => rw [pow_succ, pow_succ, ev_mul ih.1 hF, ih.2]; exact ⟨ih.1.mul hF, rfl⟩

theorem geo_ev {q : 𝕜} (hq : ‖q‖ < 1) (k : ℕ) : Sm (geo k) q ∧ ev (geo k) q = (1 - q ^ (k + 1))⁻¹ := by
  have hk : ‖q ^ (k + 1)‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (Nat.succ_ne_zero k)
  have hinj : Function.Injective fun j : ℕ => (k + 1) * j := fun a b h => Nat.eq_of_mul_eq_mul_left (Nat.succ_pos k) h
  have hz : ∀ n, n ∉ Set.range (fun j : ℕ => (k + 1) * j) → ((coeff n (geo k) : ℕ) : 𝕜) * q ^ n = 0 := by
    intro n hn
    have : ¬ k + 1 ∣ n := fun ⟨c, hc⟩ => hn ⟨c, hc.symm⟩
    simp [geo, this]
  have he : ∀ j : ℕ, ((coeff ((k + 1) * j) (geo k) : ℕ) : 𝕜) * q ^ ((k + 1) * j) = (q ^ (k + 1)) ^ j := by
    intro j; simp [geo, pow_mul]
  constructor
  · refine (hinj.summable_iff fun n hn => by rw [hz n hn, norm_zero]).1 ?_
    have : ((fun n => ‖((coeff n (geo k) : ℕ) : 𝕜) * q ^ n‖) ∘ fun j : ℕ => (k + 1) * j) = fun j => ‖q ^ (k + 1)‖ ^ j := by
      funext j; simp only [Function.comp, he, norm_pow]
    rw [this]
    exact summable_geometric_of_lt_one (norm_nonneg _) hk
  · refine ((hinj.hasSum_iff hz).1 ?_).tsum_eq
    have : ((fun n => ((coeff n (geo k) : ℕ) : 𝕜) * q ^ n) ∘ fun j : ℕ => (k + 1) * j) = fun j => (q ^ (k + 1)) ^ j := by
      funext j; simp only [Function.comp, he]
    rw [this]
    exact hasSum_geometric_of_norm_lt_one hk

theorem prod_ev {q : 𝕜} (hq : ‖q‖ < 1) (e M : ℕ) : Sm (∏ k ∈ Finset.Ico 0 M, geo k ^ e) q ∧
    ev (∏ k ∈ Finset.Ico 0 M, geo k ^ e) q = ∏ k ∈ Finset.range M, ((1 - q ^ (k + 1))⁻¹) ^ e := by
  rw [← Finset.range_eq_Ico]
  induction M with
  | zero => simp only [Finset.prod_range_zero]; exact ⟨sm_one q, ev_one q⟩
  | succ M ih =>
    obtain ⟨h1, h2⟩ := geo_ev hq M
    obtain ⟨h3, h4⟩ := h1.pow e
    rw [Finset.prod_range_succ, Finset.prod_range_succ, ev_mul ih.1 h3, ih.2, h4, h2]
    exact ⟨ih.1.mul h3, rfl⟩

end analytic

theorem inv_bound {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) (k : ℕ) : (1 - x ^ (k + 1))⁻¹ ≤ Real.exp (x ^ k * (1 - x)⁻¹) := by
  have hy : x ^ (k + 1) ≤ x := by
    rw [pow_succ]; exact mul_le_of_le_one_left h0 (pow_le_one₀ h0 h1.le)
  have hy' : x ^ (k + 1) ≤ x ^ k := pow_le_pow_of_le_one h0 h1.le (Nat.le_succ k)
  have hp : 0 < 1 - x := by linarith
  have hp' : 0 < 1 - x ^ (k + 1) := by linarith
  have h2 : (1 - x ^ (k + 1))⁻¹ = x ^ (k + 1) * (1 - x ^ (k + 1))⁻¹ + 1 := by field_simp; ring
  rw [h2]
  refine le_trans ?_ (Real.add_one_le_exp _)
  gcongr

theorem A_real {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) (e : ℕ) : Summable fun n => (VW e n : ℝ) * x ^ n := by
  have hq : ‖x‖ < 1 := by rwa [Real.norm_of_nonneg h0]
  have hg : Summable fun k : ℕ => x ^ k * (1 - x)⁻¹ := (summable_geometric_of_lt_one h0 h1).mul_right _
  refine summable_of_sum_range_le (c := (Real.exp (∑' k : ℕ, x ^ k * (1 - x)⁻¹)) ^ e) (fun n => by positivity) fun M => ?_
  obtain ⟨h2, h3⟩ := prod_ev hq e M
  have h4 : ∑ n ∈ Finset.range M, (VW e n : ℝ) * x ^ n =
      ∑ n ∈ Finset.range M, ((coeff n (∏ k ∈ Finset.Ico 0 M, geo k ^ e) : ℕ) : ℝ) * x ^ n :=
    Finset.sum_congr rfl fun n hn => by rw [vw_prod e (Finset.mem_range.1 hn).le]
  have h5 := h2.of_norm.sum_le_tsum (Finset.range M) fun n _ => by positivity
  rw [h4]
  refine h5.trans ?_
  change ev _ x ≤ _
  rw [h3, Finset.prod_pow]
  have hnn : ∀ k ∈ Finset.range M, 0 ≤ (1 - x ^ (k + 1))⁻¹ := fun k _ => by
    have : x ^ (k + 1) ≤ 1 := pow_le_one₀ h0 h1.le
    exact inv_nonneg.2 (by linarith)
  refine pow_le_pow_left₀ (Finset.prod_nonneg hnn) ?_ e
  refine (Finset.prod_le_prod hnn fun k _ => inv_bound h0 h1 k).trans ?_
  rw [← Real.exp_sum]
  refine Real.exp_le_exp.2 (hg.sum_le_tsum _ fun k _ => ?_)
  have : 0 < 1 - x := by linarith
  positivity

theorem A_sm {q : ℂ} (hq : ‖q‖ < 1) (e : ℕ) : Sm (A e) q := by
  refine (A_real (norm_nonneg q) hq e).congr fun n => ?_
  simp [A]

theorem T_le (e M n : ℕ) : coeff n (T e M) ≤ VW e n := by
  have h := congrArg (coeff n) (A_eq e M)
  rw [A, coeff_mk, coeff_mul] at h
  rw [h]
  have h0 : coeff 0 (∏ k ∈ Finset.Ico 0 M, geo k ^ e) = 1 := by
    rw [stab e 0 0 0 le_rfl le_rfl M (Nat.zero_le _)]; simp
  have := Finset.single_le_sum
    (f := fun p : ℕ × ℕ => coeff p.1 (∏ k ∈ Finset.Ico 0 M, geo k ^ e) * coeff p.2 (T e M))
    (fun p _ => Nat.zero_le _) (HasAntidiagonal.mem_antidiagonal.2 (zero_add n) : (0, n) ∈ HasAntidiagonal.antidiagonal n)
  simpa only [h0, one_mul] using this

theorem T_bound (e M n : ℕ) (q : ℂ) : ‖((coeff n (T e M) : ℕ) : ℂ) * q ^ n‖ ≤ (VW e n : ℝ) * ‖q‖ ^ n := by
  rw [norm_mul, norm_pow, Complex.norm_natCast]
  gcongr
  exact T_le e M n

theorem T_lim {q : ℂ} (hq : ‖q‖ < 1) (e : ℕ) : Tendsto (fun M => ev (T e M) q) atTop (𝓝 1) := by
  have h : Tendsto (fun M => ∑' n, ((coeff n (T e M) : ℕ) : ℂ) * q ^ n) atTop
      (𝓝 (∑' n, ((coeff n (1 : ℕ⟦X⟧) : ℕ) : ℂ) * q ^ n)) := by
    refine tendsto_tsum_of_dominated_convergence (A_real (norm_nonneg q) hq e) (fun n => ?_)
      (Eventually.of_forall fun M n => T_bound e M n q)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop n] with M hM
    rw [T_low e M n hM, coeff_one]
  have h1 := ev_one q
  rw [ev] at h1
  rw [h1] at h
  exact h

theorem A_mul_prod {q : ℂ} (hq : ‖q‖ < 1) (e : ℕ) : ev (A e) q * ∏' k : ℕ, (1 - q ^ (k + 1)) ^ e = 1 := by
  have h1 : ∀ M, ev (A e) q * ∏ k ∈ Finset.range M, (1 - q ^ (k + 1)) ^ e = ev (T e M) q := by
    intro M
    obtain ⟨h2, h3⟩ := prod_ev hq e M
    have h4 : Sm (T e M) q := Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => T_bound e M n q)
      (A_real (norm_nonneg q) hq e)
    rw [A_eq e M, ev_mul h2 h4, h3, mul_right_comm, ← Finset.prod_mul_distrib, Finset.prod_eq_one, one_mul]
    intro k _
    have h5 : ‖q ^ (k + 1)‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (Nat.succ_ne_zero k)
    have h6 : 1 - q ^ (k + 1) ≠ 0 := by
      intro h
      rw [← sub_eq_zero.1 h, norm_one] at h5
      exact lt_irrefl _ h5
    rw [← mul_pow, inv_mul_cancel₀ h6, one_pow]
  have h2 := ((ModularForm.multipliable_one_sub_pow hq).pow e).tendsto_prod_tprod_nat.const_mul (ev (A e) q)
  simp only [h1] at h2
  exact tendsto_nhds_unique h2 (T_lim hq e)

/-! ### The modular discriminant -/

open UpperHalfPlane

theorem nome_eq (τ : ℂ) : nome τ = Function.Periodic.qParam 1 τ := by
  simp [nome, Function.Periodic.qParam]

theorem Z_eq (τ : ℍ) : Summable (fun n : ℕ => ‖(VW 24 n : ℂ) * nome τ ^ n‖) ∧ Z τ = (ModularForm.discriminant τ)⁻¹ := by
  have hq : ‖nome τ‖ < 1 := by
    rw [nome_eq]; exact Function.Periodic.norm_qParam_lt_one one_pos τ.2
  have h1 := A_sm hq 24
  have h2 := A_mul_prod hq 24
  have h3 : ev (A 24) (nome τ) = ∑' n : ℕ, (VW 24 n : ℂ) * nome τ ^ n := by simp [ev, A]
  have h4 : ModularForm.discriminant τ = nome τ * ∏' k : ℕ, (1 - nome τ ^ (k + 1)) ^ 24 := by
    rw [ModularForm.discriminant_eq_q_prod, nome_eq]
  refine ⟨by simpa [Sm, A] using h1, ?_⟩
  rw [Z, ← h3, h4, mul_inv, eq_inv_of_mul_eq_one_left h2]

theorem trans (τ : ℂ) (h : 0 < τ.im) : Z (τ + 1) = Z τ ∧ Z (-1 / τ) = (τ ^ 12)⁻¹ * Z τ := by
  constructor
  · have : nome (τ + 1) = nome τ := by
      rw [nome, nome, mul_add, mul_one, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    rw [Z, Z, this]
  · let t : ℍ := ⟨τ, h⟩
    have h1 := congrFun ModularForm.discriminant_S_invariant t
    rw [ModularForm.SL_slash_apply] at h1
    have h2 : ((ModularGroup.S • t : ℍ) : ℂ) = -1 / τ := by
      rw [modular_S_smul]
      show (-τ)⁻¹ = -1 / τ
      rw [neg_div, one_div, inv_neg]
    have h3 : denom ModularGroup.S t = τ := ModularGroup.denom_S t
    rw [h3] at h1
    have ht : τ ≠ 0 := fun e => by rw [e] at h; simp at h
    have h4 := (Z_eq (ModularGroup.S • t)).2
    have h5 := (Z_eq t).2
    rw [h2] at h4
    have h6 : Z τ = (ModularForm.discriminant t)⁻¹ := h5
    rw [h4, h6, ← h1]
    generalize ModularForm.discriminant (ModularGroup.S • t) = D
    have h7 : τ ^ 12 ≠ 0 := pow_ne_zero _ ht
    have h8 : τ ^ (-(12 : ℤ)) = (τ ^ 12)⁻¹ := by rw [zpow_neg]; norm_cast
    rw [h8, mul_inv, inv_inv, mul_comm D⁻¹, ← mul_assoc, inv_mul_cancel₀ h7, one_mul]

end OMA.P348663

open OMA.P348663 in
theorem OMA.solution : type_of% @OMA.S_mo_348663.main := by
  refine ⟨fun e n => fam_finite e n, goettsche, ⟨?_, ?_⟩, Z_eq, trans⟩
  · simp only [vw_eq]; exact lo_P3
  · simp only [vw_eq]; exact lo_P24
