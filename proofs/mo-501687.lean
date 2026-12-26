import OMAStatements.S_mo_501687

namespace OMA.P_mo_501687

open OMA.S_mo_501687

section Part1_DFJEquivalence

lemma dfj_total_sum {n : ℕ} {x : Fin n → Fin n → ℚ} (hdeg : SatisfiesDegree x) :
    ∑ i : Fin n, ∑ j : Fin n, x i j = 2 * (n : ℚ) := by
  rw [Finset.sum_congr rfl (fun i _ => hdeg i), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

lemma dfj_cut_add_internal {n : ℕ} {x : Fin n → Fin n → ℚ} (hdeg : SatisfiesDegree x)
    (S : Finset (Fin n)) :
    cutVal x S + internalSum x S = 2 * (S.card : ℚ) := by
  unfold cutVal internalSum
  rw [← Finset.sum_add_distrib]
  have hrow : ∀ i ∈ S, (∑ j ∈ Sᶜ, x i j) + (∑ j ∈ S, x i j) = 2 := by
    intro i _
    rw [add_comm, Finset.sum_add_sum_compl, hdeg i]
  rw [Finset.sum_congr rfl hrow]
  simp [mul_comm]

lemma dfj_sec_cut_iff_int {n : ℕ} {x : Fin n → Fin n → ℚ} (hdeg : SatisfiesDegree x) :
    SatisfiesSEC_cut x ↔ SatisfiesSEC_int x := by
  constructor
  · intro hcut S hne hnu
    have hcons := dfj_cut_add_internal hdeg S
    have hc := hcut S hne hnu
    linarith
  · intro hint S hne hnu
    have hcons := dfj_cut_add_internal hdeg S
    have hi := hint S hne hnu
    linarith

lemma dfj_cut_compl {n : ℕ} {x : Fin n → Fin n → ℚ} (hsym : IsSymmZero x)
    (S : Finset (Fin n)) :
    cutVal x Sᶜ = cutVal x S := by
  unfold cutVal
  rw [compl_compl, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => hsym.1 j i))

lemma dfj_cut_singleton_or_cosingleton {n : ℕ} {x : Fin n → Fin n → ℚ}
    (hsym : IsSymmZero x) (hdeg : SatisfiesDegree x) (S : Finset (Fin n))
    (hcard : S.card = 1 ∨ S.card + 1 = n) :
    cutVal x S = 2 := by
  have h1 : ∀ T : Finset (Fin n), T.card = 1 → cutVal x T = 2 := by
    intro T hT
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hT
    have hcons := dfj_cut_add_internal hdeg ({a} : Finset (Fin n))
    have hint : internalSum x ({a} : Finset (Fin n)) = 0 := by
      simp [internalSum, hsym.2]
    rw [hint, Finset.card_singleton, Nat.cast_one] at hcons
    linarith
  rcases hcard with hS1 | hSn
  · exact h1 S hS1
  · rw [← dfj_cut_compl hsym S]
    apply h1
    rw [Finset.card_compl, Fintype.card_fin]
    omega

lemma dfj_nontrivial_sec_count (n : ℕ) (hn : 3 ≤ n) :
    (Finset.univ.filter (fun S : Finset (Fin n) => 2 ≤ S.card ∧ S.card + 2 ≤ n)).card =
      2 ^ n - 2 - 2 * n := by
  let A : Finset (Finset (Fin n)) := Finset.univ.filter (fun S => 2 ≤ S.card ∧ S.card + 2 ≤ n)
  let B0 : Finset (Finset (Fin n)) := Finset.univ.filter (fun S => S.card = 0)
  let B1 : Finset (Finset (Fin n)) := Finset.univ.filter (fun S => S.card = 1)
  let Bn1 : Finset (Finset (Fin n)) := Finset.univ.filter (fun S => S.card + 1 = n)
  let Bn : Finset (Finset (Fin n)) := Finset.univ.filter (fun S => S.card = n)
  have hB0 : B0.card = 1 := by
    have heq : B0 = {∅} := by ext S; simp [B0]
    rw [heq, Finset.card_singleton]
  have hBn : Bn.card = 1 := by
    have heq : Bn = {Finset.univ} := by
      ext S
      simp only [Bn, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h => Finset.eq_univ_of_card S (by simpa using h), fun h => by rw [h]; simp⟩
    rw [heq, Finset.card_singleton]
  have hB1 : B1.card = n := by
    have heq : B1 = Finset.univ.image (fun i : Fin n => ({i} : Finset (Fin n))) := by
      ext S
      simp only [B1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro h; obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h; exact ⟨a, rfl⟩
      · rintro ⟨a, rfl⟩; simp
    rw [heq, Finset.card_image_of_injective _ (fun a b h => Finset.singleton_injective h),
      Finset.card_univ, Fintype.card_fin]
  have hBn1 : Bn1.card = n := by
    have heq : Bn1 = Finset.univ.image (fun i : Fin n => ({i} : Finset (Fin n))ᶜ) := by
      ext S
      simp only [Bn1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro h
        have hc : Sᶜ.card = 1 := by rw [Finset.card_compl, Fintype.card_fin]; omega
        obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hc
        exact ⟨a, by rw [← ha, compl_compl]⟩
      · rintro ⟨a, rfl⟩
        rw [Finset.card_compl, Fintype.card_fin, Finset.card_singleton]
        omega
    rw [heq, Finset.card_image_of_injective _
      (fun a b h => Finset.singleton_injective (compl_injective h)),
      Finset.card_univ, Fintype.card_fin]
  have hdisj1 : Disjoint B0 B1 := by
    rw [Finset.disjoint_left]; intro S h1 h2; simp only [B0, B1, Finset.mem_filter] at h1 h2; omega
  have hdisj2 : Disjoint (B0 ∪ B1) Bn1 := by
    rw [Finset.disjoint_left]; intro S h1 h2
    simp only [B0, B1, Bn1, Finset.mem_union, Finset.mem_filter] at h1 h2; omega
  have hdisj3 : Disjoint (B0 ∪ B1 ∪ Bn1) Bn := by
    rw [Finset.disjoint_left]; intro S h1 h2
    simp only [B0, B1, Bn1, Bn, Finset.mem_union, Finset.mem_filter] at h1 h2; omega
  have hdisj4 : Disjoint A (B0 ∪ B1 ∪ Bn1 ∪ Bn) := by
    rw [Finset.disjoint_left]; intro S h1 h2
    simp only [A, B0, B1, Bn1, Bn, Finset.mem_union, Finset.mem_filter] at h1 h2; omega
  have hunion : A ∪ (B0 ∪ B1 ∪ Bn1 ∪ Bn) = Finset.univ := by
    ext S
    simp only [A, B0, B1, Bn1, Bn, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    have hle : S.card ≤ n := by simpa using S.card_le_univ
    omega
  have htot : (A ∪ (B0 ∪ B1 ∪ Bn1 ∪ Bn)).card = 2 ^ n := by
    rw [hunion, Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
  rw [Finset.card_union_of_disjoint hdisj4, Finset.card_union_of_disjoint hdisj3,
    Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
    hB0, hB1, hBn1, hBn] at htot
  dsimp only [A] at htot
  omega

end Part1_DFJEquivalence

section Part2_ToursAnd2Factors

private lemma perm_no_fixed_or_two_cycle {n : ℕ} (σ : Equiv.Perm (Fin n)) (hn : 3 ≤ n)
    (hcyc : IsSingleCycle σ) :
    (∀ i : Fin n, σ i ≠ i) ∧ (∀ i : Fin n, σ (σ i) ≠ i) := by
  have h2 : ∀ i : Fin n, σ (σ i) ≠ i := by
    intro i hfix
    have horb : ∀ k : ℕ, (σ ^ k) i = i ∨ (σ ^ k) i = σ i := by
      intro k
      induction k with
      | zero => left; simp
      | succ m ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        rcases ih with h | h
        · right; rw [h]
        · left; rw [h, hfix]
    have hex : ∃ j : Fin n, j ≠ i ∧ j ≠ σ i := by
      by_contra h
      push Not at h
      have hsub : (Finset.univ : Finset (Fin n)) ⊆ {i, σ i} := by
        intro j _
        by_cases hji : j = i
        · simp [hji]
        · simp [h j hji]
      have hle : n ≤ 2 := by
        calc n = (Finset.univ : Finset (Fin n)).card := by simp
          _ ≤ ({i, σ i} : Finset (Fin n)).card := Finset.card_le_card hsub
          _ ≤ 2 := Finset.card_le_two
      omega
    rcases hex with ⟨j, hji, hjσ⟩
    obtain ⟨k, hk⟩ := hcyc i j
    rcases horb k with h | h
    · exact hji (hk.symm.trans h)
    · exact hjσ (hk.symm.trans h)
  refine ⟨fun i hi => h2 i (by rw [hi, hi]), h2⟩

private lemma tourVec_basic {n : ℕ} (σ : Equiv.Perm (Fin n))
    (h1 : ∀ i : Fin n, σ i ≠ i) (h2 : ∀ i : Fin n, σ (σ i) ≠ i) :
    IsSymmZero (tourVec σ) ∧ InBox (tourVec σ) ∧ IsIntegral (tourVec σ) ∧
    SatisfiesDegree (tourVec σ) := by
  refine ⟨⟨fun i j => by simp [tourVec, or_comm], fun i => by simp [tourVec, h1 i]⟩,
    fun i j => by unfold tourVec; split_ifs <;> norm_num,
    fun i j => by unfold tourVec; split_ifs <;> simp, ?_⟩
  intro i
  have hne : σ i ≠ σ⁻¹ i := by
    intro heq
    have := congrArg σ heq
    simp at this
    exact h2 i this
  have hfilter : Finset.univ.filter (fun j : Fin n => σ i = j ∨ σ j = i) = {σ i, σ⁻¹ i} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | h)
      · left; rfl
      · right; exact (σ.eq_symm_apply.mpr h)
    · rintro (rfl | rfl)
      · left; rfl
      · right; simp
  unfold tourVec
  rw [← Finset.sum_filter, hfilter, Finset.sum_pair hne]
  norm_num

lemma singleCycle_feasible {n : ℕ} (σ : Equiv.Perm (Fin n)) (hn : 3 ≤ n)
    (hcyc : IsSingleCycle σ) :
    IsSymmZero (tourVec σ) ∧ InBox (tourVec σ) ∧ IsIntegral (tourVec σ) ∧
    SatisfiesDegree (tourVec σ) ∧ SatisfiesSEC_cut (tourVec σ) := by
  have ⟨h1, h2⟩ := perm_no_fixed_or_two_cycle σ hn hcyc
  have ⟨hsym, hbox, hint, hdeg⟩ := tourVec_basic σ h1 h2
  refine ⟨hsym, hbox, hint, hdeg, ?_⟩
  intro S hSne hSnu
  have hScne : Sᶜ.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    apply hSnu
    ext x
    have hx : x ∉ Sᶜ := by rw [h]; simp
    simpa using hx
  rcases hSne with ⟨a₀, ha₀⟩
  rcases hScne with ⟨b₀, hb₀⟩
  have hex_out : ∃ a ∈ S, σ a ∈ Sᶜ := by
    by_contra h
    push Not at h
    have hcl : ∀ x ∈ S, σ x ∈ S := fun x hx => by
      have := h x hx
      simpa using this
    have hall : ∀ k : ℕ, (σ ^ k) a₀ ∈ S := by
      intro k
      induction k with
      | zero => simpa using ha₀
      | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact hcl _ ih
    obtain ⟨k, hk⟩ := hcyc a₀ b₀
    have hbS : b₀ ∈ S := hk ▸ hall k
    exact (Finset.mem_compl.mp hb₀) hbS
  have hex_in : ∃ b ∈ Sᶜ, σ b ∈ S := by
    by_contra h
    push Not at h
    have hcl : ∀ x ∈ Sᶜ, σ x ∈ Sᶜ := fun x hx => Finset.mem_compl.mpr (h x hx)
    have hall : ∀ k : ℕ, (σ ^ k) b₀ ∈ Sᶜ := by
      intro k
      induction k with
      | zero => simpa using hb₀
      | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact hcl _ ih
    obtain ⟨k, hk⟩ := hcyc b₀ a₀
    have haSc : a₀ ∈ Sᶜ := hk ▸ hall k
    exact (Finset.mem_compl.mp haSc) ha₀
  rcases hex_out with ⟨a, haS, hσaSc⟩
  rcases hex_in with ⟨b, hbSc, hσbS⟩
  have hpair_ne : (a, σ a) ≠ (σ b, b) := by
    intro heq
    have h1' : a = σ b := congrArg Prod.fst heq
    have h2' : σ a = b := congrArg Prod.snd heq
    exact h2 b (by rw [← h1', h2'])
  have hsub : ({(a, σ a), (σ b, b)} : Finset (Fin n × Fin n)) ⊆ S ×ˢ Sᶜ := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact Finset.mem_product.mpr ⟨haS, hσaSc⟩
    · exact Finset.mem_product.mpr ⟨hσbS, hbSc⟩
  have hcut_eq : cutVal (tourVec σ) S = ∑ p ∈ S ×ˢ Sᶜ, tourVec σ p.1 p.2 := by
    unfold cutVal
    rw [Finset.sum_product]
  rw [hcut_eq]
  calc (2 : ℚ) = tourVec σ a (σ a) + tourVec σ (σ b) b := by
        simp [tourVec]; norm_num
    _ = ∑ p ∈ ({(a, σ a), (σ b, b)} : Finset (Fin n × Fin n)), tourVec σ p.1 p.2 := by
        rw [Finset.sum_pair hpair_ne]
    _ ≤ ∑ p ∈ S ×ˢ Sᶜ, tourVec σ p.1 p.2 := by
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => (hbox p.1 p.2).1)

lemma deg_not_sec_of_ge_six (n : ℕ) (hn : 6 ≤ n) :
    ∃ x : Fin n → Fin n → ℚ,
      IsSymmZero x ∧ InBox x ∧ IsIntegral x ∧ SatisfiesDegree x ∧ ¬ SatisfiesSEC_cut x := by
  let f : Fin n → Fin n := fun i =>
    if h0 : i.1 < 3 then ⟨(i.1 + 1) % 3, by omega⟩
    else if hlast : i.1 + 1 < n then ⟨i.1 + 1, hlast⟩
    else ⟨3, by omega⟩
  let g : Fin n → Fin n := fun i =>
    if h0 : i.1 < 3 then ⟨(i.1 + 2) % 3, by omega⟩
    else if h3 : i.1 = 3 then ⟨n - 1, by omega⟩
    else ⟨i.1 - 1, by omega⟩
  have hfg : Function.LeftInverse g f := by
    intro i; ext; dsimp only [f, g]
    by_cases h0 : i.1 < 3
    · simp only [dif_pos h0]
      have hlt : (i.1 + 1) % 3 < 3 := Nat.mod_lt _ (by norm_num)
      simp only [dif_pos hlt]; omega
    · simp only [dif_neg h0]
      by_cases hlast : i.1 + 1 < n
      · simp only [dif_pos hlast]
        have h1 : ¬ (i.1 + 1 < 3) := by omega
        have h2 : ¬ (i.1 + 1 = 3) := by omega
        simp only [dif_neg h1, dif_neg h2]; omega
      · simp only [dif_neg hlast]
        have h1 : ¬ (3 < 3) := by omega
        rw [dif_neg h1, dif_pos trivial]
        dsimp; omega
  have hgf : Function.RightInverse g f := by
    intro i; ext; dsimp only [f, g]
    by_cases h0 : i.1 < 3
    · simp only [dif_pos h0]
      have hlt : (i.1 + 2) % 3 < 3 := Nat.mod_lt _ (by norm_num)
      simp only [dif_pos hlt]; omega
    · simp only [dif_neg h0]
      by_cases h3 : i.1 = 3
      · simp only [dif_pos h3]
        have h1 : ¬ (n - 1 < 3) := by omega
        have h2 : ¬ (n - 1 + 1 < n) := by omega
        simp only [dif_neg h1, dif_neg h2]; omega
      · simp only [dif_neg h3]
        have h1 : ¬ (i.1 - 1 < 3) := by omega
        have h2 : i.1 - 1 + 1 < n := by omega
        simp only [dif_neg h1, dif_pos h2]; omega
  let τ : Equiv.Perm (Fin n) := ⟨f, g, hfg, hgf⟩
  have h1 : ∀ i : Fin n, τ i ≠ i := by
    intro i heq
    have hv := congrArg Fin.val heq
    dsimp only [τ, Equiv.coe_fn_mk, f] at hv
    split_ifs at hv <;> dsimp at hv <;> omega
  have h2 : ∀ i : Fin n, τ (τ i) ≠ i := by
    intro i heq
    have hv := congrArg Fin.val heq
    dsimp only [τ, Equiv.coe_fn_mk, f] at hv
    by_cases h0 : i.1 < 3
    · simp only [dif_pos h0] at hv
      have hlt : (i.1 + 1) % 3 < 3 := Nat.mod_lt _ (by norm_num)
      simp only [dif_pos hlt] at hv
      omega
    · simp only [dif_neg h0] at hv
      by_cases hlast : i.1 + 1 < n
      · simp only [dif_pos hlast] at hv
        have h1' : ¬ (i.1 + 1 < 3) := by omega
        simp only [dif_neg h1'] at hv
        split_ifs at hv <;> dsimp at hv <;> omega
      · simp only [dif_neg hlast] at hv
        have h1' : ¬ (3 < 3) := by omega
        have h2' : 3 + 1 < n := by omega
        simp only [dif_neg h1', dif_pos h2'] at hv; dsimp at hv; omega
  have ⟨hsym, hbox, hint, hdeg⟩ := tourVec_basic τ h1 h2
  refine ⟨tourVec τ, hsym, hbox, hint, hdeg, ?_⟩
  intro hsec
  let S : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => i.1 < 3)
  have hSne : S.Nonempty := ⟨⟨0, by omega⟩, by simp [S]⟩
  have hSnu : S ≠ Finset.univ := by
    intro heq
    have hmem : (⟨3, by omega⟩ : Fin n) ∈ S := by rw [heq]; exact Finset.mem_univ _
    simp [S] at hmem
  have hzero : cutVal (tourVec τ) S = 0 := by
    unfold cutVal
    refine Finset.sum_eq_zero (fun i hi => Finset.sum_eq_zero (fun j hj => ?_))
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl] at hi hj
    unfold tourVec
    rw [if_neg]
    rintro (h | h)
    · have hv := congrArg Fin.val h
      dsimp only [τ, Equiv.coe_fn_mk, f] at hv
      rw [dif_pos hi] at hv
      dsimp at hv; omega
    · have hv := congrArg Fin.val h
      dsimp only [τ, Equiv.coe_fn_mk, f] at hv
      rw [dif_neg hj] at hv
      split_ifs at hv <;> dsimp at hv <;> omega
  have hge := hsec S hSne hSnu
  linarith

end Part2_ToursAnd2Factors

section Part3_EdmondsBlossom

lemma edmonds_blossom_ineq
    {n m : ℕ} (x : Fin n → Fin n → ℚ) (H : Finset (Fin n))
    (u v : Fin (2 * m + 1) → Fin n)
    (hsym : IsSymmZero x) (hbox : InBox x) (hint : IsIntegral x) (hdeg : SatisfiesDegree x)
    (hu_inj : Function.Injective u) (huH : ∀ t, u t ∈ H) (hvH : ∀ t, v t ∉ H) :
    internalSum x H / 2 + ∑ t : Fin (2 * m + 1), x (u t) (v t) ≤ (H.card : ℚ) + (m : ℚ) := by
  have hteeth_le_cut : ∑ t : Fin (2 * m + 1), x (u t) (v t) ≤ cutVal x H := by
    have hstep1 : ∑ t : Fin (2 * m + 1), x (u t) (v t) ≤
        ∑ t : Fin (2 * m + 1), ∑ j ∈ Hᶜ, x (u t) j := by
      refine Finset.sum_le_sum (fun t _ => ?_)
      refine Finset.single_le_sum (fun j _ => (hbox (u t) j).1) (Finset.mem_compl.mpr (hvH t))
    have hstep2 : (∑ t : Fin (2 * m + 1), ∑ j ∈ Hᶜ, x (u t) j) =
        ∑ i ∈ Finset.univ.image u, ∑ j ∈ Hᶜ, x i j :=
      (Finset.sum_image (f := fun i : Fin n => ∑ j ∈ Hᶜ, x i j)
        (fun a _ b _ hab => hu_inj hab)).symm
    have hsub : Finset.univ.image u ⊆ H := by
      intro i hi
      rcases Finset.mem_image.mp hi with ⟨t, _, rfl⟩
      exact huH t
    have hstep3 : (∑ i ∈ Finset.univ.image u, ∑ j ∈ Hᶜ, x i j) ≤
        ∑ i ∈ H, ∑ j ∈ Hᶜ, x i j := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ =>
        Finset.sum_nonneg (fun j _ => (hbox i j).1))
    exact le_trans hstep1 (hstep2 ▸ hstep3)
  have hteeth_le_card : ∑ t : Fin (2 * m + 1), x (u t) (v t) ≤ (2 * m + 1 : ℚ) := by
    calc ∑ t : Fin (2 * m + 1), x (u t) (v t)
        ≤ ∑ _t : Fin (2 * m + 1), (1 : ℚ) := Finset.sum_le_sum (fun t _ => (hbox (u t) (v t)).2)
      _ = (2 * m + 1 : ℚ) := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]; push_cast; ring
  have hcons := dfj_cut_add_internal hdeg H
  have h2bound : internalSum x H + 2 * ∑ t : Fin (2 * m + 1), x (u t) (v t) ≤
      2 * (H.card : ℚ) + (2 * m + 1 : ℚ) := by
    linarith
  -- Express internalSum x H / 2 and ∑ t, x (u t) (v t) as exact integers via integrality & symmetry
  let S_lt : Finset (Fin n × Fin n) := (H ×ˢ H).filter (fun p => p.1 < p.2)
  let S_gt : Finset (Fin n × Fin n) := (H ×ˢ H).filter (fun p => p.2 < p.1)
  have hsym_sum : (∑ p ∈ S_lt, x p.1 p.2) = ∑ p ∈ S_gt, x p.1 p.2 := by
    refine Finset.sum_bij (fun p _ => (p.2, p.1))
      (fun p hp => by
        simp only [S_lt, S_gt, Finset.mem_filter, Finset.mem_product] at hp ⊢
        exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩)
      (fun p₁ _ p₂ _ h => by
        cases p₁; cases p₂; simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1)
      (fun q hq => ⟨(q.2, q.1), by
        simp only [S_lt, S_gt, Finset.mem_filter, Finset.mem_product] at hq ⊢
        exact ⟨⟨hq.1.2, hq.1.1⟩, hq.2⟩, rfl⟩)
      (fun p _ => hsym.1 p.1 p.2)
  have hint_eq_twice : internalSum x H = 2 * ∑ p ∈ S_lt, x p.1 p.2 := by
    have hdisj : Disjoint S_lt S_gt := by
      rw [Finset.disjoint_left]; intro p h1 h2
      simp only [S_lt, S_gt, Finset.mem_filter] at h1 h2
      exact lt_asymm h1.2 h2.2
    have hprod : internalSum x H = ∑ p ∈ H ×ˢ H, x p.1 p.2 := by
      unfold internalSum; rw [Finset.sum_product]
    rw [hprod]
    have hsplit : (∑ p ∈ H ×ˢ H, x p.1 p.2) = ∑ p ∈ S_lt ∪ S_gt, x p.1 p.2 := by
      symm
      refine Finset.sum_subset (fun p hp => ?_) (fun p hp hnot => ?_)
      · simp only [S_lt, S_gt, Finset.mem_union, Finset.mem_filter] at hp
        rcases hp with h | h <;> exact h.1
      · simp only [S_lt, S_gt, Finset.mem_union, Finset.mem_filter, not_or, not_and] at hnot
        have h1 : ¬ p.1 < p.2 := hnot.1 hp
        have h2 : ¬ p.2 < p.1 := hnot.2 hp
        have heq : p.1 = p.2 := le_antisymm (le_of_not_gt h2) (le_of_not_gt h1)
        rw [heq, hsym.2]
    rw [hsplit, Finset.sum_union hdisj, ← hsym_sum]
    ring
  let a : ℤ := ∑ p ∈ S_lt, if x p.1 p.2 = 1 then 1 else 0
  let b : ℤ := ∑ t : Fin (2 * m + 1), if x (u t) (v t) = 1 then 1 else 0
  have ha_cast : (a : ℚ) = ∑ p ∈ S_lt, x p.1 p.2 := by
    simp only [a, Int.cast_sum]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rcases hint p.1 p.2 with h0 | h1
    · simp [h0]
    · simp [h1]
  have hb_cast : (b : ℚ) = ∑ t : Fin (2 * m + 1), x (u t) (v t) := by
    simp only [b, Int.cast_sum]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    rcases hint (u t) (v t) with h0 | h1
    · simp [h0]
    · simp [h1]
  have h2int_q : ((2 * (a + b) : ℤ) : ℚ) ≤ ((2 * (H.card : ℤ) + 2 * (m : ℤ) + 1 : ℤ) : ℚ) := by
    push_cast
    rw [ha_cast, hb_cast]
    linarith [hint_eq_twice, h2bound]
  have h2int : 2 * (a + b) ≤ 2 * (H.card : ℤ) + 2 * (m : ℤ) + 1 := Int.cast_le.mp h2int_q
  have hint_le : a + b ≤ (H.card : ℤ) + (m : ℤ) := by omega
  have hq_le : ((a + b : ℤ) : ℚ) ≤ (((H.card : ℤ) + (m : ℤ) : ℤ) : ℚ) := Int.cast_le.mpr hint_le
  push_cast at hq_le
  rw [ha_cast, hb_cast] at hq_le
  linarith [hint_eq_twice]

end Part3_EdmondsBlossom

section Part4_SubdividedPrismGap

private def isPathEdge (n a b : ℕ) : Prop :=
  (a = 0 ∧ b = if n = 6 then 3 else 6) ∨
  (6 ≤ a ∧ a + 1 < n ∧ b = a + 1) ∨
  (6 < n ∧ a = n - 1 ∧ b = 3)

private instance (n a b : ℕ) : Decidable (isPathEdge n a b) := by
  unfold isPathEdge; infer_instance

private def t1W {n : ℕ} (i j : Fin n) : ℚ :=
  if i.1 < 3 ∧ j.1 < 3 ∧ i ≠ j then 1 / 2 else 0

private def t2W {n : ℕ} (i j : Fin n) : ℚ :=
  if 3 ≤ i.1 ∧ i.1 < 6 ∧ 3 ≤ j.1 ∧ j.1 < 6 ∧ i ≠ j then 1 / 2 else 0

private def m14W {n : ℕ} (i j : Fin n) : ℚ :=
  if (i.1 = 1 ∧ j.1 = 4) ∨ (i.1 = 4 ∧ j.1 = 1) then 1 else 0

private def m25W {n : ℕ} (i j : Fin n) : ℚ :=
  if (i.1 = 2 ∧ j.1 = 5) ∨ (i.1 = 5 ∧ j.1 = 2) then 1 else 0

private def pathW (n : ℕ) (i j : Fin n) : ℚ :=
  if isPathEdge n i.1 j.1 ∨ isPathEdge n j.1 i.1 then 1 else 0

private def prismX (n : ℕ) (i j : Fin n) : ℚ :=
  t1W i j + t2W i j + m14W i j + m25W i j + pathW n i j

private lemma prismX_symm_box (n : ℕ) : IsSymmZero (prismX n) ∧ InBox (prismX n) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro i j
    unfold prismX t1W t2W m14W m25W pathW
    have h1 : (i.1 < 3 ∧ j.1 < 3 ∧ i ≠ j) ↔ (j.1 < 3 ∧ i.1 < 3 ∧ j ≠ i) :=
      ⟨fun ⟨a, b, c⟩ => ⟨b, a, c.symm⟩, fun ⟨a, b, c⟩ => ⟨b, a, c.symm⟩⟩
    have h2 : (3 ≤ i.1 ∧ i.1 < 6 ∧ 3 ≤ j.1 ∧ j.1 < 6 ∧ i ≠ j) ↔
        (3 ≤ j.1 ∧ j.1 < 6 ∧ 3 ≤ i.1 ∧ i.1 < 6 ∧ j ≠ i) :=
      ⟨fun ⟨a, b, c, d, e⟩ => ⟨c, d, a, b, e.symm⟩, fun ⟨a, b, c, d, e⟩ => ⟨c, d, a, b, e.symm⟩⟩
    have h3 : ((i.1 = 1 ∧ j.1 = 4) ∨ (i.1 = 4 ∧ j.1 = 1)) ↔
        ((j.1 = 1 ∧ i.1 = 4) ∨ (j.1 = 4 ∧ i.1 = 1)) :=
      ⟨fun h => by rcases h with ⟨a, b⟩ | ⟨a, b⟩; exact Or.inr ⟨b, a⟩; exact Or.inl ⟨b, a⟩,
       fun h => by rcases h with ⟨a, b⟩ | ⟨a, b⟩; exact Or.inr ⟨b, a⟩; exact Or.inl ⟨b, a⟩⟩
    have h4 : ((i.1 = 2 ∧ j.1 = 5) ∨ (i.1 = 5 ∧ j.1 = 2)) ↔
        ((j.1 = 2 ∧ i.1 = 5) ∨ (j.1 = 5 ∧ i.1 = 2)) :=
      ⟨fun h => by rcases h with ⟨a, b⟩ | ⟨a, b⟩; exact Or.inr ⟨b, a⟩; exact Or.inl ⟨b, a⟩,
       fun h => by rcases h with ⟨a, b⟩ | ⟨a, b⟩; exact Or.inr ⟨b, a⟩; exact Or.inl ⟨b, a⟩⟩
    have h5 : (isPathEdge n i.1 j.1 ∨ isPathEdge n j.1 i.1) ↔
        (isPathEdge n j.1 i.1 ∨ isPathEdge n i.1 j.1) := or_comm
    exact congrArg₂ (· + ·)
      (congrArg₂ (· + ·)
        (congrArg₂ (· + ·)
          (congrArg₂ (· + ·) (if_congr h1 rfl rfl) (if_congr h2 rfl rfl))
          (if_congr h3 rfl rfl))
        (if_congr h4 rfl rfl))
      (if_congr h5 rfl rfl)
  · intro i
    have hpe : ¬ isPathEdge n i.1 i.1 := by
      unfold isPathEdge
      rintro (⟨h1, h2⟩ | ⟨_, _, h2⟩ | ⟨_, h1, h2⟩)
      · split_ifs at h2 <;> omega
      · omega
      · omega
    unfold prismX t1W t2W m14W m25W pathW
    rw [if_neg (by simp), if_neg (by simp), if_neg (by omega), if_neg (by omega),
      if_neg (by intro h; rcases h with h | h <;> exact hpe h)]
    norm_num
  · intro i j
    have hpe_disj : isPathEdge n i.1 j.1 ∨ isPathEdge n j.1 i.1 →
        ¬ (i.1 < 3 ∧ j.1 < 3) ∧ ¬ (3 ≤ i.1 ∧ i.1 < 6 ∧ 3 ≤ j.1 ∧ j.1 < 6) ∧
        ¬ ((i.1 = 1 ∧ j.1 = 4) ∨ (i.1 = 4 ∧ j.1 = 1)) ∧
        ¬ ((i.1 = 2 ∧ j.1 = 5) ∨ (i.1 = 5 ∧ j.1 = 2)) := by
      unfold isPathEdge
      rintro ((⟨h1, h2⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩) | (⟨h1, h2⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩))
      · split_ifs at h2 <;> refine ⟨by omega, by omega, by omega, by omega⟩
      · refine ⟨by omega, by omega, by omega, by omega⟩
      · refine ⟨by omega, by omega, by omega, by omega⟩
      · split_ifs at h2 <;> refine ⟨by omega, by omega, by omega, by omega⟩
      · refine ⟨by omega, by omega, by omega, by omega⟩
      · refine ⟨by omega, by omega, by omega, by omega⟩
    unfold prismX t1W t2W m14W m25W pathW
    by_cases hp : isPathEdge n i.1 j.1 ∨ isPathEdge n j.1 i.1
    · have hd := hpe_disj hp
      rw [if_neg (fun h => hd.1 ⟨h.1, h.2.1⟩), if_neg (fun h => hd.2.1 ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩),
        if_neg hd.2.2.1, if_neg hd.2.2.2, if_pos hp]
      norm_num
    · rw [if_neg hp]
      by_cases h1 : i.1 < 3 ∧ j.1 < 3 ∧ i ≠ j
      · rw [if_pos h1, if_neg (by omega), if_neg (by omega), if_neg (by omega)]; norm_num
      · rw [if_neg h1]
        by_cases h2 : 3 ≤ i.1 ∧ i.1 < 6 ∧ 3 ≤ j.1 ∧ j.1 < 6 ∧ i ≠ j
        · rw [if_pos h2, if_neg (by omega), if_neg (by omega)]; norm_num
        · rw [if_neg h2]
          by_cases h3 : (i.1 = 1 ∧ j.1 = 4) ∨ (i.1 = 4 ∧ j.1 = 1)
          · rw [if_pos h3, if_neg (by omega)]; norm_num
          · rw [if_neg h3]
            by_cases h4 : (i.1 = 2 ∧ j.1 = 5) ∨ (i.1 = 5 ∧ j.1 = 2)
            · rw [if_pos h4]; norm_num
            · rw [if_neg h4]; norm_num

private lemma sum_eq_card_filter_one {n : ℕ} (P : Fin n → Prop) [DecidablePred P] (c : ℚ) :
    (∑ j : Fin n, if P j then c else 0) = ((Finset.univ.filter P).card : ℚ) * c := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

private lemma prismX_degree {n : ℕ} (hn : 6 ≤ n) : SatisfiesDegree (prismX n) := by
  intro i
  unfold prismX
  simp only [Finset.sum_add_distrib]
  have ht1 : ∑ j : Fin n, t1W i j = if i.1 < 3 then 1 else 0 := by
    unfold t1W; rw [sum_eq_card_filter_one]
    by_cases hi : i.1 < 3
    · rw [if_pos hi]
      have hcard : (Finset.univ.filter (fun j : Fin n => i.1 < 3 ∧ j.1 < 3 ∧ i ≠ j)).card = 2 := by
        have hsub : Finset.univ.filter (fun j : Fin n => i.1 < 3 ∧ j.1 < 3 ∧ i ≠ j) =
            (Finset.univ.filter (fun j : Fin n => j.1 < 3)).erase i := by
          ext j; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, hi]
          exact ⟨fun ⟨hj, hne⟩ => ⟨hne.symm, hj⟩, fun ⟨hne, hj⟩ => ⟨hj, hne.symm⟩⟩
        have h3 : (Finset.univ.filter (fun j : Fin n => j.1 < 3)).card = 3 := by
          have heq : Finset.univ.filter (fun j : Fin n => j.1 < 3) =
              {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton, Fin.ext_iff]; omega
          rw [heq]; simp [Finset.card_insert_of_notMem, Fin.ext_iff]
        rw [hsub, Finset.card_erase_of_mem (by simp [hi]), h3]
      rw [hcard]; norm_num
    · rw [if_neg hi]
      have h0 : Finset.univ.filter (fun j : Fin n => i.1 < 3 ∧ j.1 < 3 ∧ i ≠ j) = ∅ := by
        ext j; simp [hi]
      rw [h0]; norm_num
  have ht2 : ∑ j : Fin n, t2W i j = if 3 ≤ i.1 ∧ i.1 < 6 then 1 else 0 := by
    unfold t2W; rw [sum_eq_card_filter_one]
    by_cases hi : 3 ≤ i.1 ∧ i.1 < 6
    · rw [if_pos hi]
      have hcard : (Finset.univ.filter (fun j : Fin n => 3 ≤ i.1 ∧ i.1 < 6 ∧ 3 ≤ j.1 ∧ j.1 < 6 ∧ i ≠ j)).card = 2 := by
        have hsub : Finset.univ.filter (fun j : Fin n => 3 ≤ i.1 ∧ i.1 < 6 ∧ 3 ≤ j.1 ∧ j.1 < 6 ∧ i ≠ j) =
            (Finset.univ.filter (fun j : Fin n => 3 ≤ j.1 ∧ j.1 < 6)).erase i := by
          ext j; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, hi.1, hi.2]
          exact ⟨fun ⟨h1, h2, hne⟩ => ⟨hne.symm, h1, h2⟩, fun ⟨hne, h1, h2⟩ => ⟨h1, h2, hne.symm⟩⟩
        have h3 : (Finset.univ.filter (fun j : Fin n => 3 ≤ j.1 ∧ j.1 < 6)).card = 3 := by
          have heq : Finset.univ.filter (fun j : Fin n => 3 ≤ j.1 ∧ j.1 < 6) =
              {⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩} := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton, Fin.ext_iff]; omega
          rw [heq]; simp [Finset.card_insert_of_notMem, Fin.ext_iff]
        rw [hsub, Finset.card_erase_of_mem (by simp [hi.1, hi.2]), h3]
      rw [hcard]; norm_num
    · rw [if_neg hi]
      have h0 : Finset.univ.filter (fun j : Fin n => 3 ≤ i.1 ∧ i.1 < 6 ∧ 3 ≤ j.1 ∧ j.1 < 6 ∧ i ≠ j) = ∅ := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro h; exact hi ⟨h.1, h.2.1⟩
      rw [h0]; norm_num
  have hm14 : ∑ j : Fin n, m14W i j = if i.1 = 1 ∨ i.1 = 4 then 1 else 0 := by
    unfold m14W; rw [sum_eq_card_filter_one, mul_one]
    by_cases h1 : i.1 = 1
    · rw [if_pos (Or.inl h1)]
      have heq : Finset.univ.filter (fun j : Fin n => (i.1 = 1 ∧ j.1 = 4) ∨ (i.1 = 4 ∧ j.1 = 1)) =
          {⟨4, by omega⟩} := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
        omega
      rw [heq]; simp
    · by_cases h4 : i.1 = 4
      · rw [if_pos (Or.inr h4)]
        have heq : Finset.univ.filter (fun j : Fin n => (i.1 = 1 ∧ j.1 = 4) ∨ (i.1 = 4 ∧ j.1 = 1)) =
            {⟨1, by omega⟩} := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
          omega
        rw [heq]; simp
      · rw [if_neg (by omega)]
        have heq : Finset.univ.filter (fun j : Fin n => (i.1 = 1 ∧ j.1 = 4) ∨ (i.1 = 4 ∧ j.1 = 1)) = ∅ := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          omega
        rw [heq]; simp
  have hm25 : ∑ j : Fin n, m25W i j = if i.1 = 2 ∨ i.1 = 5 then 1 else 0 := by
    unfold m25W; rw [sum_eq_card_filter_one, mul_one]
    by_cases h2 : i.1 = 2
    · rw [if_pos (Or.inl h2)]
      have heq : Finset.univ.filter (fun j : Fin n => (i.1 = 2 ∧ j.1 = 5) ∨ (i.1 = 5 ∧ j.1 = 2)) =
          {⟨5, by omega⟩} := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
        omega
      rw [heq]; simp
    · by_cases h5 : i.1 = 5
      · rw [if_pos (Or.inr h5)]
        have heq : Finset.univ.filter (fun j : Fin n => (i.1 = 2 ∧ j.1 = 5) ∨ (i.1 = 5 ∧ j.1 = 2)) =
            {⟨2, by omega⟩} := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
          omega
        rw [heq]; simp
      · rw [if_neg (by omega)]
        have heq : Finset.univ.filter (fun j : Fin n => (i.1 = 2 ∧ j.1 = 5) ∨ (i.1 = 5 ∧ j.1 = 2)) = ∅ := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          omega
        rw [heq]; simp
  have hpath : ∑ j : Fin n, pathW n i j =
      if i.1 = 0 ∨ i.1 = 3 then 1 else if 6 ≤ i.1 then 2 else 0 := by
    unfold pathW; rw [sum_eq_card_filter_one, mul_one]
    by_cases hi0 : i.1 = 0
    · rw [if_pos (Or.inl hi0)]
      let c : Fin n := ⟨if n = 6 then 3 else 6, by split_ifs <;> omega⟩
      have heq : Finset.univ.filter (fun j : Fin n => isPathEdge n i.1 j.1 ∨ isPathEdge n j.1 i.1) = {c} := by
        ext j
        rw [Finset.mem_filter, Finset.mem_singleton, Fin.ext_iff]
        simp only [Finset.mem_univ, true_and]
        dsimp only [c]
        unfold isPathEdge
        constructor
        · rintro ((⟨_, hb⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩) | (⟨_, hb⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩))
          · exact hb
          · omega
          · omega
          · split_ifs at hb <;> omega
          · omega
          · omega
        · intro hj; left; left; exact ⟨hi0, hj⟩
      rw [heq]; simp
    · by_cases hi3 : i.1 = 3
      · rw [if_pos (Or.inr hi3)]
        let c : Fin n := ⟨if n = 6 then 0 else n - 1, by split_ifs <;> omega⟩
        have heq : Finset.univ.filter (fun j : Fin n => isPathEdge n i.1 j.1 ∨ isPathEdge n j.1 i.1) = {c} := by
          ext j
          rw [Finset.mem_filter, Finset.mem_singleton, Fin.ext_iff]
          simp only [Finset.mem_univ, true_and]
          dsimp only [c]
          unfold isPathEdge
          constructor
          · rintro ((⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩) | (⟨ha, hb⟩ | ⟨_, _, _⟩ | ⟨_, ha, _⟩))
            · omega
            · omega
            · omega
            · split_ifs at hb ⊢ <;> omega
            · omega
            · split_ifs <;> omega
          · intro hj
            right
            by_cases hn6 : n = 6
            · left; simp only [hn6, ↓reduceIte] at hj ⊢; exact ⟨hj, hi3⟩
            · right; right; simp only [hn6, ↓reduceIte] at hj; exact ⟨by omega, hj, hi3⟩
        rw [heq]; simp
      · rw [if_neg (by omega)]
        by_cases hi6 : 6 ≤ i.1
        · rw [if_pos hi6]
          let a : Fin n := ⟨if i.1 = 6 then 0 else i.1 - 1, by split_ifs <;> omega⟩
          let b : Fin n := ⟨if i.1 + 1 = n then 3 else i.1 + 1, by split_ifs <;> omega⟩
          have hab : a ≠ b := by
            intro h; have := congrArg Fin.val h; dsimp [a, b] at this; split_ifs at this <;> omega
          have heq : Finset.univ.filter (fun j : Fin n => isPathEdge n i.1 j.1 ∨ isPathEdge n j.1 i.1) = {a, b} := by
            ext j
            rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.ext_iff]
            simp only [Finset.mem_univ, true_and]
            dsimp only [a, b]
            unfold isPathEdge
            constructor
            · rintro ((⟨_, _⟩ | ⟨_, _, hb⟩ | ⟨_, _, hb⟩) | (⟨ha, hb⟩ | ⟨_, _, hb⟩ | ⟨_, _, _⟩))
              · omega
              · right; split_ifs <;> omega
              · right; split_ifs <;> omega
              · left; split_ifs at hb ⊢ <;> omega
              · left; split_ifs <;> omega
              · omega
            · rintro (hj | hj)
              · right
                by_cases h6 : i.1 = 6
                · left; simp only [h6, ↓reduceIte] at hj; split_ifs <;> omega
                · right; left; simp only [h6, ↓reduceIte] at hj; exact ⟨by omega, by omega, by omega⟩
              · left
                by_cases hlast : i.1 + 1 = n
                · right; right; simp only [hlast, ↓reduceIte] at hj; exact ⟨by omega, by omega, hj⟩
                · right; left; simp only [hlast, ↓reduceIte] at hj; exact ⟨hi6, by omega, hj⟩
          rw [heq, Finset.card_pair hab]; norm_num
        · rw [if_neg hi6]
          have heq : Finset.univ.filter (fun j : Fin n => isPathEdge n i.1 j.1 ∨ isPathEdge n j.1 i.1) = ∅ := by
            ext j
            rw [Finset.mem_filter]
            simp only [Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
            unfold isPathEdge
            rintro ((⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩) | (⟨_, hb⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩))
            · omega
            · omega
            · omega
            · split_ifs at hb <;> omega
            · omega
            · omega
          rw [heq]; simp
  rw [ht1, ht2, hm14, hm25, hpath]
  have hcases : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2 ∨ i.1 = 3 ∨ i.1 = 4 ∨ i.1 = 5 ∨ 6 ≤ i.1 := by omega
  rcases hcases with h | h | h | h | h | h | h
  · simp [h]; norm_num
  · simp [h]; norm_num
  · simp [h]; norm_num
  · simp [h]; norm_num
  · simp [h]; norm_num
  · simp [h]; norm_num
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_pos h]
    norm_num

private def pathVert (n : ℕ) (hn : 6 ≤ n) (k : ℕ) (hk : k ≤ n - 5) : Fin n :=
  if h0 : k = 0 then ⟨0, by omega⟩
  else if h1 : k = n - 5 then ⟨3, by omega⟩
  else ⟨k + 5, by omega⟩

private lemma pathVert_step_edge {n : ℕ} (hn : 6 ≤ n) (k : ℕ) (hk : k < n - 5) :
    isPathEdge n (pathVert n hn k (le_of_lt hk)).1 (pathVert n hn (k + 1) hk).1 := by
  unfold pathVert isPathEdge
  by_cases hk0 : k = 0
  · subst hk0
    have h10 : ¬ (0 + 1 = 0) := by omega
    by_cases hn6 : n = 6
    · subst hn6
      have h11 : (0 + 1 : ℕ) = 6 - 5 := rfl
      rw [dif_pos rfl, dif_neg h10, dif_pos h11]
      left; exact ⟨rfl, rfl⟩
    · have h1n : ¬ (0 + 1 = n - 5) := by omega
      rw [dif_pos rfl, dif_neg h10, dif_neg h1n]
      left; dsimp; rw [if_neg hn6]; exact ⟨rfl, rfl⟩
  · have hkn : ¬ (k = n - 5) := by omega
    have hk10 : ¬ (k + 1 = 0) := by omega
    by_cases hk1 : k + 1 = n - 5
    · rw [dif_neg hk0, dif_neg hkn, dif_neg hk10, dif_pos hk1]
      right; right; dsimp; exact ⟨by omega, by omega, rfl⟩
    · rw [dif_neg hk0, dif_neg hkn, dif_neg hk10, dif_neg hk1]
      right; left; dsimp; exact ⟨by omega, by omega, by omega⟩

private lemma pathVert_inj {n : ℕ} (hn : 6 ≤ n)
    {k₁ k₂ : ℕ} (h1 : k₁ ≤ n - 5) (h2 : k₂ ≤ n - 5)
    (heq : pathVert n hn k₁ h1 = pathVert n hn k₂ h2) : k₁ = k₂ := by
  have hv := congrArg Fin.val heq
  unfold pathVert at hv
  split_ifs at hv <;> dsimp at hv <;> omega

private lemma prism_comb_bound (a b c : ℕ) (ha : a ≤ 3) (hb : b ≤ 3)
    (h0 : ¬ (a = 0 ∧ b = 0)) (h3 : ¬ (a = 3 ∧ b = 3))
    (h1 : a ≤ b + c) (h2 : b ≤ a + c) :
    4 ≤ a * (3 - a) + b * (3 - b) + 2 * c := by
  interval_cases a <;> interval_cases b <;> omega

private lemma card_inter_triple {α : Type*} [DecidableEq α] (S : Finset α)
    (x y z : α) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    (S ∩ {x, y, z}).card =
      (if x ∈ S then 1 else 0) + (if y ∈ S then 1 else 0) + (if z ∈ S then 1 else 0) := by
  have h : (S ∩ {x, y, z}).card = ∑ t ∈ ({x, y, z} : Finset α), if t ∈ S then 1 else 0 := by
    rw [Finset.sum_boole, Nat.cast_id]
    congr 1
    ext t
    simp [Finset.mem_filter, Finset.mem_inter, and_comm]
  rw [h, Finset.sum_insert (by simp [hxy, hxz]), Finset.sum_pair hyz]
  omega

private lemma path_crossing_exists (P : ℕ → Bool)
    {a b : ℕ} (hab : a ≤ b) (hdiff : P a ≠ P b) :
    ∃ k, a ≤ k ∧ k < b ∧ P k ≠ P (k + 1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => simp at hdiff
  | succ r ih =>
    by_cases hlast : P (a + r) = P (a + r + 1)
    · have hdiff' : P a ≠ P (a + r) := by rw [hlast]; exact hdiff
      obtain ⟨k, h1, h2, h3⟩ := ih (Nat.le_add_right a r) hdiff'
      exact ⟨k, h1, by omega, h3⟩
    · exact ⟨a + r, by omega, by omega, hlast⟩

private lemma prismX_sec {n : ℕ} (hn : 6 ≤ n) : SatisfiesSEC_cut (prismX n) := by
  intro S hSne hSnu
  have hcut_eq : cutVal (prismX n) S =
      (∑ p ∈ S ×ˢ Sᶜ, t1W p.1 p.2) + (∑ p ∈ S ×ˢ Sᶜ, t2W p.1 p.2) +
      (∑ p ∈ S ×ˢ Sᶜ, m14W p.1 p.2) + (∑ p ∈ S ×ˢ Sᶜ, m25W p.1 p.2) +
      (∑ p ∈ S ×ˢ Sᶜ, pathW n p.1 p.2) := by
    unfold cutVal prismX
    simp only [Finset.sum_product, Finset.sum_add_distrib]
  rw [hcut_eq]
  let T1 : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => i.1 < 3)
  let T2 : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => 3 ≤ i.1 ∧ i.1 < 6)
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let i2 : Fin n := ⟨2, by omega⟩
  let i3 : Fin n := ⟨3, by omega⟩
  let i4 : Fin n := ⟨4, by omega⟩
  let i5 : Fin n := ⟨5, by omega⟩
  have h01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
  have h02 : i0 ≠ i2 := by intro h; have := congrArg Fin.val h; dsimp [i0, i2] at this; omega
  have h12 : i1 ≠ i2 := by intro h; have := congrArg Fin.val h; dsimp [i1, i2] at this; omega
  have h34 : i3 ≠ i4 := by intro h; have := congrArg Fin.val h; dsimp [i3, i4] at this; omega
  have h35 : i3 ≠ i5 := by intro h; have := congrArg Fin.val h; dsimp [i3, i5] at this; omega
  have h45 : i4 ≠ i5 := by intro h; have := congrArg Fin.val h; dsimp [i4, i5] at this; omega
  have hT1_eq : T1 = {i0, i1, i2} := by
    ext i; simp only [T1, i0, i1, i2, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega
  have hT2_eq : T2 = {i3, i4, i5} := by
    ext i; simp only [T2, i3, i4, i5, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega
  have hT1_card : T1.card = 3 := by
    rw [hT1_eq, Finset.card_insert_of_notMem (by simp [h01, h02]), Finset.card_pair h12]
  have hT2_card : T2.card = 3 := by
    rw [hT2_eq, Finset.card_insert_of_notMem (by simp [h34, h35]), Finset.card_pair h45]
  let a : ℕ := (S ∩ T1).card
  let b : ℕ := (S ∩ T2).card
  have ha_le : a ≤ 3 := hT1_card ▸ Finset.card_le_card Finset.inter_subset_right
  have hb_le : b ≤ 3 := hT2_card ▸ Finset.card_le_card Finset.inter_subset_right
  have hScT1 : (Sᶜ ∩ T1).card = 3 - a := by
    have hdisj : Disjoint (S ∩ T1) (Sᶜ ∩ T1) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      exact (Finset.mem_compl.mp (Finset.mem_inter.mp hx2).1) (Finset.mem_inter.mp hx1).1
    have hun : (S ∩ T1) ∪ (Sᶜ ∩ T1) = T1 := by
      ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]; tauto
    have hc := Finset.card_union_of_disjoint hdisj
    rw [hun, hT1_card] at hc; omega
  have hScT2 : (Sᶜ ∩ T2).card = 3 - b := by
    have hdisj : Disjoint (S ∩ T2) (Sᶜ ∩ T2) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      exact (Finset.mem_compl.mp (Finset.mem_inter.mp hx2).1) (Finset.mem_inter.mp hx1).1
    have hun : (S ∩ T2) ∪ (Sᶜ ∩ T2) = T2 := by
      ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]; tauto
    have hc := Finset.card_union_of_disjoint hdisj
    rw [hun, hT2_card] at hc; omega
  have hsum_T1 : ∑ p ∈ S ×ˢ Sᶜ, t1W p.1 p.2 = (a * (3 - a) : ℕ) * (1 / 2 : ℚ) := by
    unfold t1W
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hf : (S ×ˢ Sᶜ).filter (fun p => p.1.1 < 3 ∧ p.2.1 < 3 ∧ p.1 ≠ p.2) = (S ∩ T1) ×ˢ (Sᶜ ∩ T1) := by
      ext ⟨x, y⟩
      simp only [T1, Finset.mem_filter, Finset.mem_product, Finset.mem_inter, Finset.mem_univ,
        true_and, Finset.mem_compl]
      exact ⟨fun ⟨⟨hx, hy⟩, h1, h2, _⟩ => ⟨⟨hx, h1⟩, ⟨hy, h2⟩⟩,
        fun ⟨⟨hx, h1⟩, ⟨hy, h2⟩⟩ => ⟨⟨hx, hy⟩, h1, h2, fun h => hy (h ▸ hx)⟩⟩
    rw [hf, Finset.card_product, hScT1]
  have hsum_T2 : ∑ p ∈ S ×ˢ Sᶜ, t2W p.1 p.2 = (b * (3 - b) : ℕ) * (1 / 2 : ℚ) := by
    unfold t2W
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hf : (S ×ˢ Sᶜ).filter (fun p => 3 ≤ p.1.1 ∧ p.1.1 < 6 ∧ 3 ≤ p.2.1 ∧ p.2.1 < 6 ∧ p.1 ≠ p.2) =
        (S ∩ T2) ×ˢ (Sᶜ ∩ T2) := by
      ext ⟨x, y⟩
      simp only [T2, Finset.mem_filter, Finset.mem_product, Finset.mem_inter, Finset.mem_univ,
        true_and, Finset.mem_compl]
      exact ⟨fun ⟨⟨hx, hy⟩, h1, h2, h3, h4, _⟩ => ⟨⟨hx, h1, h2⟩, ⟨hy, h3, h4⟩⟩,
        fun ⟨⟨hx, h1, h2⟩, ⟨hy, h3, h4⟩⟩ => ⟨⟨hx, hy⟩, h1, h2, h3, h4, fun h => hy (h ▸ hx)⟩⟩
    rw [hf, Finset.card_product, hScT2]
  have hm14_nn : ∀ p : Fin n × Fin n, 0 ≤ m14W p.1 p.2 := fun p => by unfold m14W; split_ifs <;> norm_num
  have hm25_nn : ∀ p : Fin n × Fin n, 0 ≤ m25W p.1 p.2 := fun p => by unfold m25W; split_ifs <;> norm_num
  have hpath_nn : ∀ p : Fin n × Fin n, 0 ≤ pathW n p.1 p.2 := fun p => by unfold pathW; split_ifs <;> norm_num
  have hsum_14 : (if decide (i1 ∈ S) ≠ decide (i4 ∈ S) then (1 : ℚ) else 0) ≤ ∑ p ∈ S ×ˢ Sᶜ, m14W p.1 p.2 := by
    split_ifs with hdiff
    · by_cases h1 : i1 ∈ S
      · have h4 : i4 ∉ S := fun h => hdiff (by simp [h1, h])
        have hv : m14W i1 i4 = 1 := by unfold m14W; rw [if_pos (Or.inl ⟨rfl, rfl⟩)]
        calc (1 : ℚ) = (fun p : Fin n × Fin n => m14W p.1 p.2) (i1, i4) := hv.symm
          _ ≤ ∑ p ∈ S ×ˢ Sᶜ, m14W p.1 p.2 :=
            Finset.single_le_sum (f := fun p : Fin n × Fin n => m14W p.1 p.2)
              (fun p _ => hm14_nn p) (Finset.mem_product.mpr ⟨h1, Finset.mem_compl.mpr h4⟩)
      · have h4 : i4 ∈ S := by by_contra h; exact hdiff (by simp [h1, h])
        have hv : m14W i4 i1 = 1 := by unfold m14W; rw [if_pos (Or.inr ⟨rfl, rfl⟩)]
        calc (1 : ℚ) = (fun p : Fin n × Fin n => m14W p.1 p.2) (i4, i1) := hv.symm
          _ ≤ ∑ p ∈ S ×ˢ Sᶜ, m14W p.1 p.2 :=
            Finset.single_le_sum (f := fun p : Fin n × Fin n => m14W p.1 p.2)
              (fun p _ => hm14_nn p) (Finset.mem_product.mpr ⟨h4, Finset.mem_compl.mpr h1⟩)
    · exact Finset.sum_nonneg (fun p _ => hm14_nn p)
  have hsum_25 : (if decide (i2 ∈ S) ≠ decide (i5 ∈ S) then (1 : ℚ) else 0) ≤ ∑ p ∈ S ×ˢ Sᶜ, m25W p.1 p.2 := by
    split_ifs with hdiff
    · by_cases h2 : i2 ∈ S
      · have h5 : i5 ∉ S := fun h => hdiff (by simp [h2, h])
        have hv : m25W i2 i5 = 1 := by unfold m25W; rw [if_pos (Or.inl ⟨rfl, rfl⟩)]
        calc (1 : ℚ) = (fun p : Fin n × Fin n => m25W p.1 p.2) (i2, i5) := hv.symm
          _ ≤ ∑ p ∈ S ×ˢ Sᶜ, m25W p.1 p.2 :=
            Finset.single_le_sum (f := fun p : Fin n × Fin n => m25W p.1 p.2)
              (fun p _ => hm25_nn p) (Finset.mem_product.mpr ⟨h2, Finset.mem_compl.mpr h5⟩)
      · have h5 : i5 ∈ S := by by_contra h; exact hdiff (by simp [h2, h])
        have hv : m25W i5 i2 = 1 := by unfold m25W; rw [if_pos (Or.inr ⟨rfl, rfl⟩)]
        calc (1 : ℚ) = (fun p : Fin n × Fin n => m25W p.1 p.2) (i5, i2) := hv.symm
          _ ≤ ∑ p ∈ S ×ˢ Sᶜ, m25W p.1 p.2 :=
            Finset.single_le_sum (f := fun p : Fin n × Fin n => m25W p.1 p.2)
              (fun p _ => hm25_nn p) (Finset.mem_product.mpr ⟨h5, Finset.mem_compl.mpr h2⟩)
    · exact Finset.sum_nonneg (fun p _ => hm25_nn p)
  -- Path crossings lower bound for ∑ p ∈ S ×ˢ Sᶜ, pathW n p.1 p.2
  let P : ℕ → Bool := fun k => if hk : k ≤ n - 5 then decide (pathVert n hn k hk ∈ S) else false
  let pathCross : Finset ℕ := (Finset.range (n - 5)).filter (fun k => P k ≠ P (k + 1))
  let pathEdgePair : ℕ → Fin n × Fin n := fun k =>
    if hk : k < n - 5 then
      if pathVert n hn k (le_of_lt hk) ∈ S then
        (pathVert n hn k (le_of_lt hk), pathVert n hn (k + 1) hk)
      else
        (pathVert n hn (k + 1) hk, pathVert n hn k (le_of_lt hk))
    else (i0, i0)
  have hpath_ge : (pathCross.card : ℚ) ≤ ∑ p ∈ S ×ˢ Sᶜ, pathW n p.1 p.2 := by
    let E_path : Finset (Fin n × Fin n) := pathCross.image pathEdgePair
    have hsub : E_path ⊆ S ×ˢ Sᶜ := by
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨k, hk, rfl⟩
      simp only [pathCross, Finset.mem_filter, Finset.mem_range] at hk
      have hklt : k < n - 5 := hk.1
      have hk1le : k + 1 ≤ n - 5 := hklt
      have hdiff : decide (pathVert n hn k (le_of_lt hklt) ∈ S) ≠
          decide (pathVert n hn (k + 1) hk1le ∈ S) := by
        simpa only [P, dif_pos (le_of_lt hklt), dif_pos hk1le] using hk.2
      dsimp only [pathEdgePair]; rw [dif_pos hklt]
      by_cases hks : pathVert n hn k (le_of_lt hklt) ∈ S
      · rw [if_pos hks]
        have hns : pathVert n hn (k + 1) hk1le ∉ S := fun h => hdiff (by simp [hks, h])
        exact Finset.mem_product.mpr ⟨hks, Finset.mem_compl.mpr hns⟩
      · rw [if_neg hks]
        have hs1 : pathVert n hn (k + 1) hk1le ∈ S := by
          by_contra hns; exact hdiff (by simp [hks, hns])
        exact Finset.mem_product.mpr ⟨hs1, Finset.mem_compl.mpr hks⟩
    have hinj : Set.InjOn pathEdgePair (pathCross : Set ℕ) := by
      intro k₁ hk₁ k₂ hk₂ heq
      simp only [pathCross, Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hk₁ hk₂
      have h1 : k₁ < n - 5 := hk₁.1
      have h2 : k₂ < n - 5 := hk₂.1
      dsimp only [pathEdgePair] at heq; rw [dif_pos h1, dif_pos h2] at heq
      split_ifs at heq with hs1 hs2 hs2
      · exact pathVert_inj hn (le_of_lt h1) (le_of_lt h2) (congrArg Prod.fst heq)
      · have ha := pathVert_inj hn (le_of_lt h1) h2 (congrArg Prod.fst heq)
        have hb := pathVert_inj hn h1 (le_of_lt h2) (congrArg Prod.snd heq)
        omega
      · have ha := pathVert_inj hn h1 (le_of_lt h2) (congrArg Prod.fst heq)
        have hb := pathVert_inj hn (le_of_lt h1) h2 (congrArg Prod.snd heq)
        omega
      · exact pathVert_inj hn (le_of_lt h1) (le_of_lt h2) (congrArg Prod.snd heq)
    have hval : ∀ q ∈ E_path, pathW n q.1 q.2 = 1 := by
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨k, hk, rfl⟩
      simp only [pathCross, Finset.mem_filter, Finset.mem_range] at hk
      have hklt : k < n - 5 := hk.1
      dsimp only [pathEdgePair]; rw [dif_pos hklt]
      split_ifs
      · unfold pathW; rw [if_pos (Or.inl (pathVert_step_edge hn k hklt))]
      · unfold pathW; rw [if_pos (Or.inr (pathVert_step_edge hn k hklt))]
    calc (pathCross.card : ℚ) = (E_path.card : ℚ) := by rw [Finset.card_image_of_injOn hinj]
      _ = ∑ q ∈ E_path, pathW n q.1 q.2 := by rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ ∑ p ∈ S ×ˢ Sᶜ, pathW n p.1 p.2 := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => hpath_nn p)
  have hP0 : P 0 = decide (i0 ∈ S) := by
    dsimp only [P]; rw [dif_pos (Nat.zero_le _)]; unfold pathVert; rw [dif_pos rfl]
  have hPn5 : P (n - 5) = decide (i3 ∈ S) := by
    dsimp only [P]; rw [dif_pos le_rfl]; unfold pathVert
    rw [dif_neg (show ¬ (n - 5 = 0) by omega), dif_pos rfl]
  have hnn_T1 : 0 ≤ ∑ p ∈ S ×ˢ Sᶜ, t1W p.1 p.2 := by rw [hsum_T1]; positivity
  have hnn_T2 : 0 ≤ ∑ p ∈ S ×ˢ Sᶜ, t2W p.1 p.2 := by rw [hsum_T2]; positivity
  have hnn_14 : 0 ≤ ∑ p ∈ S ×ˢ Sᶜ, m14W p.1 p.2 := Finset.sum_nonneg (fun p _ => hm14_nn p)
  have hnn_25 : 0 ≤ ∑ p ∈ S ×ˢ Sᶜ, m25W p.1 p.2 := Finset.sum_nonneg (fun p _ => hm25_nn p)
  by_cases htriv0 : a = 0 ∧ b = 0
  · rcases hSne with ⟨v, hvS⟩
    have hv6 : 6 ≤ v.1 := by
      by_contra hvlt; push Not at hvlt
      by_cases hv3 : v.1 < 3
      · have : 0 < a := Finset.card_pos.mpr ⟨v, Finset.mem_inter.mpr ⟨hvS, by simp [T1, hv3]⟩⟩; omega
      · have : 0 < b := Finset.card_pos.mpr ⟨v, Finset.mem_inter.mpr ⟨hvS, by simp [T2]; omega⟩⟩; omega
    have h0n : i0 ∉ S := fun h => by
      have : 0 < a := Finset.card_pos.mpr ⟨i0, Finset.mem_inter.mpr ⟨h, by simp [T1, i0]⟩⟩; omega
    have h3n : i3 ∉ S := fun h => by
      have : 0 < b := Finset.card_pos.mpr ⟨i3, Finset.mem_inter.mpr ⟨h, by simp [T2, i3]⟩⟩; omega
    let k0 : ℕ := v.1 - 5
    have hk0_lt : k0 < n - 5 := by omega
    have hPk0 : P k0 = true := by
      dsimp only [P]; rw [dif_pos (le_of_lt hk0_lt)]; unfold pathVert
      rw [dif_neg (show ¬ (k0 = 0) by omega), dif_neg (show ¬ (k0 = n - 5) by omega)]
      have hveq : (⟨k0 + 5, by omega⟩ : Fin n) = v := Fin.ext (by dsimp [k0]; omega)
      rw [hveq, decide_eq_true_iff]; exact hvS
    have hdiff1 : P 0 ≠ P k0 := by rw [hP0, hPk0, decide_eq_false h0n]; decide
    have hdiff2 : P k0 ≠ P (n - 5) := by rw [hPn5, hPk0, decide_eq_false h3n]; decide
    obtain ⟨k₁, _, hk1lt, hk1d⟩ := path_crossing_exists P (Nat.zero_le k0) hdiff1
    obtain ⟨k₂, hk2ge, hk2lt, hk2d⟩ := path_crossing_exists P (le_of_lt hk0_lt) hdiff2
    have h2card : 2 ≤ pathCross.card := by
      have hsub : ({k₁, k₂} : Finset ℕ) ⊆ pathCross := by
        intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hk1d⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hk2d⟩
      calc 2 = ({k₁, k₂} : Finset ℕ).card := (Finset.card_pair (by omega)).symm
        _ ≤ pathCross.card := Finset.card_le_card hsub
    have hge2 : (2 : ℚ) ≤ (pathCross.card : ℚ) := by exact_mod_cast h2card
    linarith
  · by_cases htriv3 : a = 3 ∧ b = 3
    · have hScne : Sᶜ.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro h
        apply hSnu
        ext x
        have hx : x ∉ Sᶜ := by rw [h]; simp
        simpa using hx
      rcases hScne with ⟨v, hvSc⟩
      have hvnotS : v ∉ S := Finset.mem_compl.mp hvSc
      have hv6 : 6 ≤ v.1 := by
        by_contra hvlt; push Not at hvlt
        by_cases hv3 : v.1 < 3
        · have : 0 < (Sᶜ ∩ T1).card := Finset.card_pos.mpr ⟨v, Finset.mem_inter.mpr ⟨hvSc, by simp [T1, hv3]⟩⟩; omega
        · have : 0 < (Sᶜ ∩ T2).card := Finset.card_pos.mpr ⟨v, Finset.mem_inter.mpr ⟨hvSc, by simp [T2]; omega⟩⟩; omega
      have h0in : i0 ∈ S := by
        by_contra h
        have : 0 < (Sᶜ ∩ T1).card := Finset.card_pos.mpr ⟨i0, Finset.mem_inter.mpr ⟨Finset.mem_compl.mpr h, by simp [T1, i0]⟩⟩; omega
      have h3in : i3 ∈ S := by
        by_contra h
        have : 0 < (Sᶜ ∩ T2).card := Finset.card_pos.mpr ⟨i3, Finset.mem_inter.mpr ⟨Finset.mem_compl.mpr h, by simp [T2, i3]⟩⟩; omega
      let k0 : ℕ := v.1 - 5
      have hk0_lt : k0 < n - 5 := by omega
      have hnotPk0 : P k0 = false := by
        dsimp only [P]; rw [dif_pos (le_of_lt hk0_lt)]; unfold pathVert
        rw [dif_neg (show ¬ (k0 = 0) by omega), dif_neg (show ¬ (k0 = n - 5) by omega)]
        have hveq : (⟨k0 + 5, by omega⟩ : Fin n) = v := Fin.ext (by dsimp [k0]; omega)
        rw [hveq, decide_eq_false hvnotS]
      have hdiff1 : P 0 ≠ P k0 := by rw [hP0, hnotPk0, decide_eq_true h0in]; decide
      have hdiff2 : P k0 ≠ P (n - 5) := by rw [hPn5, hnotPk0, decide_eq_true h3in]; decide
      obtain ⟨k₁, _, hk1lt, hk1d⟩ := path_crossing_exists P (Nat.zero_le k0) hdiff1
      obtain ⟨k₂, hk2ge, hk2lt, hk2d⟩ := path_crossing_exists P (le_of_lt hk0_lt) hdiff2
      have h2card : 2 ≤ pathCross.card := by
        have hsub : ({k₁, k₂} : Finset ℕ) ⊆ pathCross := by
          intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
          rcases hk with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hk1d⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hk2d⟩
        calc 2 = ({k₁, k₂} : Finset ℕ).card := (Finset.card_pair (by omega)).symm
          _ ≤ pathCross.card := Finset.card_le_card hsub
      have hge2 : (2 : ℚ) ≤ (pathCross.card : ℚ) := by exact_mod_cast h2card
      linarith
    · have hsum_03 : (if decide (i0 ∈ S) ≠ decide (i3 ∈ S) then (1 : ℚ) else 0) ≤ (pathCross.card : ℚ) := by
        split_ifs with hdiff
        · have hdiffP : P 0 ≠ P (n - 5) := by rw [hP0, hPn5]; exact hdiff
          obtain ⟨k₁, _, hk1lt, hk1d⟩ := path_crossing_exists P (Nat.zero_le (n - 5)) hdiffP
          have hmem : k₁ ∈ pathCross := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk1lt, hk1d⟩
          have h1 : 1 ≤ pathCross.card := Finset.card_pos.mpr ⟨k₁, hmem⟩
          exact_mod_cast h1
        · exact Nat.cast_nonneg _
      have ha_eq : a = (if i0 ∈ S then 1 else 0) + (if i1 ∈ S then 1 else 0) + (if i2 ∈ S then 1 else 0) := by
        dsimp only [a]; rw [hT1_eq]; exact card_inter_triple S i0 i1 i2 h01 h02 h12
      have hb_eq : b = (if i3 ∈ S then 1 else 0) + (if i4 ∈ S then 1 else 0) + (if i5 ∈ S then 1 else 0) := by
        dsimp only [b]; rw [hT2_eq]; exact card_inter_triple S i3 i4 i5 h34 h35 h45
      let c03 : ℕ := if decide (i0 ∈ S) ≠ decide (i3 ∈ S) then 1 else 0
      let c14 : ℕ := if decide (i1 ∈ S) ≠ decide (i4 ∈ S) then 1 else 0
      let c25 : ℕ := if decide (i2 ∈ S) ≠ decide (i5 ∈ S) then 1 else 0
      have hcomb_nat : 4 ≤ a * (3 - a) + b * (3 - b) + 2 * (c03 + c14 + c25) := by
        have hd0 : (if i0 ∈ S then 1 else 0) ≤ (if i3 ∈ S then 1 else 0) + c03 ∧
                   (if i3 ∈ S then 1 else 0) ≤ (if i0 ∈ S then 1 else 0) + c03 := by
          dsimp only [c03]
          by_cases h0 : i0 ∈ S <;> by_cases h3 : i3 ∈ S
          · rw [if_pos h0, if_pos h3]; omega
          · rw [if_pos h0, if_neg h3, decide_eq_true h0, decide_eq_false h3]; decide
          · rw [if_neg h0, if_pos h3, decide_eq_false h0, decide_eq_true h3]; decide
          · rw [if_neg h0, if_neg h3]; omega
        have hd1 : (if i1 ∈ S then 1 else 0) ≤ (if i4 ∈ S then 1 else 0) + c14 ∧
                   (if i4 ∈ S then 1 else 0) ≤ (if i1 ∈ S then 1 else 0) + c14 := by
          dsimp only [c14]
          by_cases h1 : i1 ∈ S <;> by_cases h4 : i4 ∈ S
          · rw [if_pos h1, if_pos h4]; omega
          · rw [if_pos h1, if_neg h4, decide_eq_true h1, decide_eq_false h4]; decide
          · rw [if_neg h1, if_pos h4, decide_eq_false h1, decide_eq_true h4]; decide
          · rw [if_neg h1, if_neg h4]; omega
        have hd2 : (if i2 ∈ S then 1 else 0) ≤ (if i5 ∈ S then 1 else 0) + c25 ∧
                   (if i5 ∈ S then 1 else 0) ≤ (if i2 ∈ S then 1 else 0) + c25 := by
          dsimp only [c25]
          by_cases h2 : i2 ∈ S <;> by_cases h5 : i5 ∈ S
          · rw [if_pos h2, if_pos h5]; omega
          · rw [if_pos h2, if_neg h5, decide_eq_true h2, decide_eq_false h5]; decide
          · rw [if_neg h2, if_pos h5, decide_eq_false h2, decide_eq_true h5]; decide
          · rw [if_neg h2, if_neg h5]; omega
        have hab_le : a ≤ b + (c03 + c14 + c25) ∧ b ≤ a + (c03 + c14 + c25) := by omega
        exact prism_comb_bound a b (c03 + c14 + c25) ha_le hb_le htriv0 htriv3 hab_le.1 hab_le.2
      have hcomb_q : (4 : ℚ) ≤ (a * (3 - a) : ℕ) + (b * (3 - b) : ℕ) +
          2 * ((if decide (i0 ∈ S) ≠ decide (i3 ∈ S) then (1 : ℚ) else 0) +
               (if decide (i1 ∈ S) ≠ decide (i4 ∈ S) then (1 : ℚ) else 0) +
               (if decide (i2 ∈ S) ≠ decide (i5 ∈ S) then (1 : ℚ) else 0)) := by
        have hq : (4 : ℚ) ≤ ((a * (3 - a) + b * (3 - b) + 2 * (c03 + c14 + c25) : ℕ) : ℚ) := by
          exact_mod_cast hcomb_nat
        have hc03 : (c03 : ℚ) = if decide (i0 ∈ S) ≠ decide (i3 ∈ S) then 1 else 0 := by dsimp [c03]; split_ifs <;> simp
        have hc14 : (c14 : ℚ) = if decide (i1 ∈ S) ≠ decide (i4 ∈ S) then 1 else 0 := by dsimp [c14]; split_ifs <;> simp
        have hc25 : (c25 : ℚ) = if decide (i2 ∈ S) ≠ decide (i5 ∈ S) then 1 else 0 := by dsimp [c25]; split_ifs <;> simp
        push_cast at hq ⊢
        rw [hc03, hc14, hc25] at hq
        exact hq
      linarith [hsum_T1, hsum_T2, hsum_03, hsum_14, hsum_25, hpath_ge]

lemma sep_strict_integrality_gap (n : ℕ) (hn : 6 ≤ n) :
    ∃ (x : Fin n → Fin n → ℚ) (H : Finset (Fin n)) (u v : Fin 3 → Fin n),
      IsSymmZero x ∧ InBox x ∧ SatisfiesDegree x ∧ SatisfiesSEC_cut x ∧
      Function.Injective u ∧ (∀ t, u t ∈ H) ∧ (∀ t, v t ∉ H) ∧
      (H.card : ℚ) + 1 < internalSum x H / 2 + ∑ t : Fin 3, x (u t) (v t) := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let i2 : Fin n := ⟨2, by omega⟩
  let v0 : Fin n := ⟨if n = 6 then 3 else 6, by split_ifs <;> omega⟩
  let v1 : Fin n := ⟨4, by omega⟩
  let v2 : Fin n := ⟨5, by omega⟩
  let H : Finset (Fin n) := {i0, i1, i2}
  let u : Fin 3 → Fin n := fun t => match t with | ⟨0, _⟩ => i0 | ⟨1, _⟩ => i1 | ⟨2, _⟩ => i2
  let v : Fin 3 → Fin n := fun t => match t with | ⟨0, _⟩ => v0 | ⟨1, _⟩ => v1 | ⟨2, _⟩ => v2
  have h01ne : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
  have h02ne : i0 ≠ i2 := by intro h; have := congrArg Fin.val h; dsimp [i0, i2] at this; omega
  have h12ne : i1 ≠ i2 := by intro h; have := congrArg Fin.val h; dsimp [i1, i2] at this; omega
  refine ⟨prismX n, H, u, v, (prismX_symm_box n).1, (prismX_symm_box n).2,
    prismX_degree hn, prismX_sec hn, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    fin_cases a <;> fin_cases b
    all_goals first | rfl | (have hv := congrArg Fin.val hab; dsimp [u, i0, i1, i2] at hv; omega)
  · intro t; fin_cases t <;> simp [H, u]
  · intro t
    fin_cases t
    · change v0 ∉ H
      simp only [H, Finset.mem_insert, Finset.mem_singleton, not_or, Fin.ext_iff]
      change (if n = 6 then 3 else 6) ≠ 0 ∧ (if n = 6 then 3 else 6) ≠ 1 ∧ (if n = 6 then 3 else 6) ≠ 2
      split_ifs <;> omega
    · change v1 ∉ H
      simp only [H, Finset.mem_insert, Finset.mem_singleton, not_or, Fin.ext_iff]
      change (4 : ℕ) ≠ 0 ∧ (4 : ℕ) ≠ 1 ∧ (4 : ℕ) ≠ 2
      omega
    · change v2 ∉ H
      simp only [H, Finset.mem_insert, Finset.mem_singleton, not_or, Fin.ext_iff]
      change (5 : ℕ) ≠ 0 ∧ (5 : ℕ) ≠ 1 ∧ (5 : ℕ) ≠ 2
      omega
  · have hHcard : H.card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [h01ne, h02ne]), Finset.card_pair h12ne]
    have hval_t1 : ∀ x y : Fin n, x.1 < 3 → y.1 < 3 → x ≠ y → prismX n x y = 1 / 2 := by
      intro x y hx hy hne
      unfold prismX t1W t2W m14W m25W pathW isPathEdge
      rw [if_pos ⟨hx, hy, hne⟩, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg]
      · norm_num
      · rintro ((⟨_, hb⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩) | (⟨_, hb⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩)) <;>
          (try split_ifs at hb) <;> omega
    have h01 : prismX n i0 i1 = 1 / 2 := hval_t1 i0 i1 (by norm_num [i0]) (by norm_num [i1]) h01ne
    have h02 : prismX n i0 i2 = 1 / 2 := hval_t1 i0 i2 (by norm_num [i0]) (by norm_num [i2]) h02ne
    have h12 : prismX n i1 i2 = 1 / 2 := hval_t1 i1 i2 (by norm_num [i1]) (by norm_num [i2]) h12ne
    have hintH : internalSum (prismX n) H = 3 := by
      unfold internalSum
      simp only [H, Finset.sum_insert (show i0 ∉ ({i1, i2} : Finset (Fin n)) by simp [h01ne, h02ne]),
        Finset.sum_pair h12ne, (prismX_symm_box n).1.2, h01, h02, h12,
        (prismX_symm_box n).1.1 i1 i0, (prismX_symm_box n).1.1 i2 i0, (prismX_symm_box n).1.1 i2 i1]
      norm_num
    have htooth0 : prismX n i0 v0 = 1 := by
      have hv0_ge : 3 ≤ v0.1 ∧ v0.1 ≠ 4 ∧ v0.1 ≠ 5 := by dsimp [v0]; split_ifs <;> omega
      unfold prismX t1W t2W m14W m25W pathW isPathEdge
      rw [if_neg (by omega), if_neg (by simp [i0]), if_neg (by simp [i0]), if_neg (by simp [i0]),
        if_pos (Or.inl (Or.inl ⟨rfl, rfl⟩))]
      norm_num
    have htooth1 : prismX n i1 v1 = 1 := by
      unfold prismX t1W t2W m14W m25W pathW isPathEdge
      rw [if_neg (by simp [v1]), if_neg (by simp [i1]), if_pos (Or.inl ⟨rfl, rfl⟩),
        if_neg (by simp [i1]), if_neg]
      · norm_num
      · rintro ((⟨h, _⟩ | ⟨h, _, _⟩ | ⟨_, h, _⟩) | (⟨h, _⟩ | ⟨h, _, _⟩ | ⟨_, h, _⟩)) <;>
          simp [i1, v1] at h <;> omega
    have htooth2 : prismX n i2 v2 = 1 := by
      unfold prismX t1W t2W m14W m25W pathW isPathEdge
      rw [if_neg (by simp [v2]), if_neg (by simp [i2]), if_neg (by simp [i2]),
        if_pos (Or.inl ⟨rfl, rfl⟩), if_neg]
      · norm_num
      · rintro ((⟨h, _⟩ | ⟨h, _, _⟩ | ⟨_, h, _⟩) | (⟨h, _⟩ | ⟨h, _, _⟩ | ⟨_, h, _⟩)) <;>
          simp [i2, v2] at h <;> omega
    have hteeth : ∑ t : Fin 3, prismX n (u t) (v t) = 3 := by
      rw [Fin.sum_univ_three]
      change prismX n i0 v0 + prismX n i1 v1 + prismX n i2 v2 = 3
      rw [htooth0, htooth1, htooth2]
      norm_num
    rw [hHcard, hintH, hteeth]
    norm_num

end Part4_SubdividedPrismGap

end OMA.P_mo_501687

open OMA.S_mo_501687 OMA.P_mo_501687

theorem OMA.solution : type_of% @OMA.S_mo_501687.main :=
  ⟨⟨fun _ _ hsym hdeg =>
      ⟨dfj_total_sum hdeg,
       dfj_cut_add_internal hdeg,
       dfj_sec_cut_iff_int hdeg,
       dfj_cut_compl hsym,
       dfj_cut_singleton_or_cosingleton hsym hdeg⟩,
    dfj_nontrivial_sec_count⟩,
   ⟨fun _ σ hn hcyc => singleCycle_feasible σ hn hcyc,
    deg_not_sec_of_ge_six⟩,
   fun _ _ x H u v hsym hbox hint hdeg hu_inj huH hvH =>
     edmonds_blossom_ineq x H u v hsym hbox hint hdeg hu_inj huH hvH,
   sep_strict_integrality_gap⟩
