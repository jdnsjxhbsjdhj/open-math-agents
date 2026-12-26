import OMAStatements.S_arxiv_1907_13343

-- Reduction arxiv-1907.13343.R1 of Fractal classes of matroids
-- Credit: @SirMacke
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- The conjecture is a density limit over isomorphism classes. This file reduces it to two labelled
-- counting bounds whose exponents are separated at n^3 / 4.
--   H1 (open core): the matroids on Fin n all of whose proper minors are K-representable
--      number at least 2 ^ ((1/4 + ε) n^3) for some fixed ε > 0. There is no quotient, no excluded
--      minor and no limit left in this statement.
--   H2 (known, cf. P. Nelson, Almost all matroids are nonrepresentable, arXiv:1605.04288):
--      the K-representable matroids on Fin n number at most 2 ^ ((1/4 + δ) n^3) for every δ > 0.

namespace OMA.R_arxiv_1907_13343_R1

open OMA.S_arxiv_1907_13343

universe u

def H1 : Prop :=
  ∀ (K : Type) [Field K] [Infinite K], ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in Filter.atTop,
    (2 : ℝ) ^ ((1 / 4 + ε) * (n : ℝ) ^ 3) ≤
      (Nat.card {M : Matroid (Fin n) // M.E = Set.univ ∧
        ∀ N : Matroid (Fin n), N.IsStrictMinor M → representable K N} : ℝ)

def H2 : Prop :=
  ∀ (K : Type) [Field K] [Infinite K], ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in Filter.atTop,
    (Nat.card {M : Matroid (Fin n) // M.E = Set.univ ∧ representable K M} : ℝ) ≤
      (2 : ℝ) ^ ((1 / 4 + δ) * (n : ℝ) ^ 3)

theorem finite_matroids {n : ℕ} (P : Matroid (Fin n) → Prop) :
    Finite {M : Matroid (Fin n) // M.E = Set.univ ∧ P M} := by
  have h : {M : Matroid (Fin n) | M.E = Set.univ}.Finite :=
    Matroid.finite_setOfPred_matroid' Set.finite_univ
  exact (h.subset (fun M hM => hM.1) : {M : Matroid (Fin n) | M.E = Set.univ ∧ P M}.Finite)

theorem mapEquiv_refl {n : ℕ} (M : Matroid (Fin n)) : M.mapEquiv (Equiv.refl _) = M := by
  refine Matroid.ext_indep (by simp) ?_
  intro I _
  simp

theorem mapEquiv_trans {n : ℕ} (M : Matroid (Fin n)) (e f : Equiv.Perm (Fin n)) :
    (M.mapEquiv e).mapEquiv f = M.mapEquiv (e.trans f) := by
  refine Matroid.ext_indep (by simp [Set.image_image]) ?_
  intro I _
  simp [Set.image_image]

/-- Every isomorphism class on n labelled points has at most n! members. -/
theorem card_le_classCount {n : ℕ} (P : Matroid (Fin n) → Prop) :
    Nat.card {M : Matroid (Fin n) // M.E = Set.univ ∧ P M} ≤ n.factorial * classCount n P := by
  classical
  have := finite_matroids P
  let r : {M : Matroid (Fin n) // M.E = Set.univ ∧ P M} →
      {M : Matroid (Fin n) // M.E = Set.univ ∧ P M} → Prop :=
    fun M N => ∃ e : Equiv.Perm (Fin n), M.val.mapEquiv e = N.val
  have hr : Equivalence r := by
    refine ⟨fun M => ⟨Equiv.refl _, mapEquiv_refl _⟩, ?_, ?_⟩
    · rintro M N ⟨e, he⟩
      refine ⟨e.symm, ?_⟩
      rw [← he, mapEquiv_trans, Equiv.self_trans_symm, mapEquiv_refl]
    · rintro M N L ⟨e, he⟩ ⟨f, hf⟩
      exact ⟨e.trans f, by rw [← mapEquiv_trans, he, hf]⟩
  have hex : ∀ M, ∃ e : Equiv.Perm (Fin n), (Quot.out (Quot.mk r M)).val.mapEquiv e = M.val := by
    intro M
    have h : Quot.mk r (Quot.out (Quot.mk r M)) = Quot.mk r M := Quot.out_eq _
    exact (hr.eqvGen_iff).1 (Quot.eqvGen_exact h)
  choose e he using hex
  have hinj : Function.Injective (fun M => (e M, Quot.mk r M)) := by
    intro M N h
    have h1 : e M = e N := congrArg Prod.fst h
    have h2 : Quot.mk r M = Quot.mk r N := congrArg Prod.snd h
    apply Subtype.ext
    rw [← he M, ← he N, h1, h2]
  have hc := Nat.card_le_card_of_injective _ hinj
  rw [Nat.card_prod, Nat.card_perm, Nat.card_fin] at hc
  exact hc

theorem classCount_le_card {n : ℕ} (P : Matroid (Fin n) → Prop) :
    classCount n P ≤ Nat.card {M : Matroid (Fin n) // M.E = Set.univ ∧ P M} := by
  have := finite_matroids P
  exact Nat.card_le_card_of_surjective _ Quot.mk_surjective

/-- A matroid all of whose proper minors are representable is representable or an excluded minor. -/
theorem card_split (K : Type*) [Field K] (n : ℕ) :
    Nat.card {M : Matroid (Fin n) // M.E = Set.univ ∧
        ∀ N : Matroid (Fin n), N.IsStrictMinor M → representable K N} ≤
      Nat.card {M : Matroid (Fin n) // M.E = Set.univ ∧ representable K M} +
      Nat.card {M : Matroid (Fin n) // M.E = Set.univ ∧ excludedMinor K M} := by
  classical
  have := finite_matroids (n := n) (representable K)
  have := finite_matroids (n := n) (excludedMinor K)
  rw [← Nat.card_sum]
  let f : {M : Matroid (Fin n) // M.E = Set.univ ∧
        ∀ N : Matroid (Fin n), N.IsStrictMinor M → representable K N} →
      {M : Matroid (Fin n) // M.E = Set.univ ∧ representable K M} ⊕
      {M : Matroid (Fin n) // M.E = Set.univ ∧ excludedMinor K M} :=
    fun M => if h : representable K M.val then Sum.inl ⟨M.val, M.2.1, h⟩
      else Sum.inr ⟨M.val, M.2.1, h, M.2.2⟩
  refine Nat.card_le_card_of_injective f ?_
  intro M N h
  apply Subtype.ext
  by_cases hM : representable K M.val <;> by_cases hN : representable K N.val <;>
    simp [f, hM, hN] at h <;> exact h

theorem factorial_le_two_pow (n : ℕ) : (n.factorial : ℝ) ≤ (2 : ℝ) ^ (n ^ 2) := by
  have h1 : n.factorial ≤ n ^ n := Nat.factorial_le_pow n
  have h2 : n ^ n ≤ (2 ^ n) ^ n := Nat.pow_le_pow_left (Nat.lt_two_pow_self).le n
  have h3 : n.factorial ≤ 2 ^ (n ^ 2) := by
    calc n.factorial ≤ (2 ^ n) ^ n := h1.trans h2
      _ = 2 ^ (n ^ 2) := by rw [← pow_mul, sq]
  exact_mod_cast h3

/-- The numerical heart: the gap between the two exponents beats the factor n!. -/
theorem ratio_bound {m x P Q F f A B : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hx : 0 ≤ x) (hm : 0 ≤ m) (hB : 0 < B)
    (hmP : m ≤ P) (hPB : P ≤ B) (hAF : A ≤ F) (hF : F ≤ P + Q) (hQ : Q ≤ f * x)
    (hf : f ≤ (2 : ℝ) ^ (n ^ 2)) (hA : B * (2 : ℝ) ^ (n ^ 2 + n) ≤ A) :
    1 - (1 / 2 : ℝ) ^ (n - 1) ≤ x / (m + x) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  set s : ℝ := (2 : ℝ) ^ ((k + 1) ^ 2) with hs
  have hs1 : 1 ≤ s := one_le_pow₀ (by norm_num)
  have ht1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  have hexp : (2 : ℝ) ^ ((k + 1) ^ 2 + (k + 1)) = s * (2 * 2 ^ k) := by
    rw [pow_add, pow_succ (2 : ℝ) k]; ring
  rw [hexp] at hA
  have hst : 1 ≤ s * 2 ^ k := one_le_mul_of_one_le_of_one_le hs1 ht1
  have hfx : f * x ≤ s * x := mul_le_mul_of_nonneg_right hf hx
  have key : B * (s * 2 ^ k) ≤ s * x := by nlinarith
  have hspos : 0 < s := by linarith
  have key2 : B * 2 ^ k ≤ x := by
    have : s * (B * 2 ^ k) ≤ s * x := by linarith [key]
    exact le_of_mul_le_mul_left this hspos
  have hmx : m * 2 ^ k ≤ x :=
    (mul_le_mul_of_nonneg_right (hmP.trans hPB) (by positivity)).trans key2
  have hxpos : 0 < x := lt_of_lt_of_le (by positivity) key2
  rw [le_div_iff₀ (by linarith)]
  have hu : (1 / 2 : ℝ) ^ k * 2 ^ k = 1 := by rw [← mul_pow]; norm_num
  have hu0 : 0 < (1 / 2 : ℝ) ^ k := by positivity
  have h3 : m ≤ (1 / 2 : ℝ) ^ k * x := by
    calc m = (1 / 2 : ℝ) ^ k * (m * 2 ^ k) := by rw [mul_left_comm, hu, mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_left hmx hu0.le
  nlinarith [mul_nonneg hu0.le hm]

theorem finite_all_matroids (n : ℕ) : Finite (Matroid (Fin n)) := by
  have h : {M : Matroid (Fin n) | M.E ⊆ Set.univ}.Finite :=
    Matroid.finite_setOfPred_matroid Set.finite_univ
  exact Set.finite_univ_iff.1 (h.subset (fun M _ => Set.subset_univ M.E))

theorem indep_iff_of_hom {L K : Type*} [Field L] [Field K] (φ : L →+* K) {n : ℕ}
    (I : Set (Fin n)) (v : Fin n → Fin n → L) :
    LinearIndependent K (fun i : I => fun j => φ (v i j)) ↔
      LinearIndependent L (fun i : I => v i) := by
  letI : Algebra L K := φ.toAlgebra
  exact linearIndependent_algebraMap_comp_iff (R := L) (S := K) (v := fun i : I => v i)

/-- A countable subfield has a copy in the lowest universe. -/
theorem small_copy (K : Type u) [Field K] (F : Subfield K) (hF : Countable F) :
    ∃ (L : Type) (_ : Field L) (φ : L →+* K), ∀ x ∈ F, ∃ y, φ y = x := by
  have hsm : Small.{0} F := inferInstance
  refine ⟨Shrink.{0} F, inferInstance, F.subtype.comp (Shrink.ringEquiv F).toRingHom, ?_⟩
  intro x hx
  obtain ⟨y, hy⟩ := (Shrink.ringEquiv F).surjective ⟨x, hx⟩
  exact ⟨y, congrArg Subtype.val hy⟩

/-- Only countably many finite matroids exist, so an infinite field may be replaced by a countable
infinite subfield, placed in the lowest universe, without changing which of them are representable. -/
theorem descent (K : Type u) [Field K] [Infinite K] :
    ∃ (L : Type) (_ : Field L) (_ : Infinite L), ∀ (n : ℕ) (M : Matroid (Fin n)),
      representable K M ↔ representable L M := by
  classical
  have hfin := finite_all_matroids
  let J : Type := {p : Σ n : ℕ, Matroid (Fin n) // representable K p.2}
  have hJ : Countable J := inferInstance
  choose v hv using fun p : J => p.2
  let S : Set K := Set.range (Infinite.natEmbedding K) ∪
    Set.range (fun q : Σ p : J, Fin p.1.1 × Fin p.1.1 => v q.1 q.2.1 q.2.2)
  have hS : S.Countable := (Set.countable_range _).union (Set.countable_range _)
  have hF : Countable (Subfield.closure S) := by
    rw [← Cardinal.mk_le_aleph0_iff]
    refine (Subfield.cardinalMk_closure_le_max S).trans (max_le ?_ le_rfl)
    exact Cardinal.mk_le_aleph0_iff.2 hS.to_subtype
  obtain ⟨L, hL, φ, hφ⟩ := small_copy K _ hF
  have hlift : ∀ x ∈ S, ∃ y, φ y = x := fun x hx => hφ x (Subfield.subset_closure hx)
  have hLi : Infinite L := by
    choose g hg using fun k : ℕ => hlift (Infinite.natEmbedding K k) (Or.inl ⟨k, rfl⟩)
    refine Infinite.of_injective g ?_
    intro a b h
    apply (Infinite.natEmbedding K).injective
    rw [← hg a, ← hg b, h]
  refine ⟨L, hL, hLi, ?_⟩
  intro n M
  constructor
  · intro h
    let p : J := ⟨⟨n, M⟩, h⟩
    choose w hw using fun i j : Fin n => hlift (v p i j) (Or.inr ⟨⟨p, i, j⟩, rfl⟩)
    refine ⟨w, fun I hI => ?_⟩
    rw [← indep_iff_of_hom φ I w]
    simp only [hw]
    exact hv p I hI
  · rintro ⟨w, hw⟩
    exact ⟨fun i j => φ (w i j), fun I hI => (hw I hI).trans (indep_iff_of_hom φ I w).symm⟩

theorem exp_gap {ε : ℝ} (hε : 0 < ε) {n : ℕ} (hb : 4 / ε ≤ (n : ℝ)) :
    (2 : ℝ) ^ ((1 / 4 + ε / 2) * (n : ℝ) ^ 3) * (2 : ℝ) ^ (n ^ 2 + n) ≤
      (2 : ℝ) ^ ((1 / 4 + ε) * (n : ℝ) ^ 3) := by
  have e : (2 : ℝ) ^ (n ^ 2 + n) = (2 : ℝ) ^ (((n ^ 2 + n : ℕ) : ℝ)) :=
    (Real.rpow_natCast 2 _).symm
  rw [e, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  push_cast
  have h4 : 4 ≤ ε * n := by
    have := (div_le_iff₀ hε).1 hb
    linarith
  have hn2 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
    exact_mod_cast Nat.le_self_pow (by norm_num) n
  have h5 : 4 * (n : ℝ) ^ 2 ≤ ε * n * (n : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_right h4 (by positivity)
  have h6 : ε * n * (n : ℝ) ^ 2 = ε * (n : ℝ) ^ 3 := by ring
  linarith

theorem main_small (h1 : H1) (h2 : H2) (K : Type) [Field K] [Infinite K] :
    Filter.Tendsto (fun n : ℕ => (classCount n (excludedMinor K) : ℝ) /
      ((classCount n (representable K) : ℝ) + (classCount n (excludedMinor K) : ℝ)))
      Filter.atTop (nhds (1 : ℝ)) := by
  obtain ⟨ε, hε, hlow⟩ := h1 K
  have hup := h2 K (ε / 2) (by positivity)
  have hbig : ∀ᶠ n : ℕ in Filter.atTop, 4 / ε ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  have hlim : Filter.Tendsto (fun n : ℕ => 1 - (1 / 2 : ℝ) ^ (n - 1)) Filter.atTop (nhds 1) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).comp (Filter.tendsto_sub_atTop_nat 1)
    simpa using h.const_sub (1 : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds ?_ ?_
  · filter_upwards [hlow, hup, hbig, Filter.eventually_ge_atTop 1] with n hl hu hb hn
    refine ratio_bound (n := n) (A := (2 : ℝ) ^ ((1 / 4 + ε) * (n : ℝ) ^ 3))
      (B := (2 : ℝ) ^ ((1 / 4 + ε / 2) * (n : ℝ) ^ 3)) (f := (n.factorial : ℝ))
      (Q := (Nat.card {M : Matroid (Fin n) // M.E = Set.univ ∧ excludedMinor K M} : ℝ)) hn
      (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by positivity)
      (by exact_mod_cast classCount_le_card (n := n) (representable K)) hu hl
      (by exact_mod_cast card_split K n)
      (by exact_mod_cast card_le_classCount (n := n) (excludedMinor K))
      (factorial_le_two_pow n) ?_
    exact exp_gap hε hb
  · filter_upwards with n
    refine div_le_one_of_le₀ ?_ (by positivity)
    exact le_add_of_nonneg_left (Nat.cast_nonneg _)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1907_13343.main := by
  intro h1 h2 K _ _
  obtain ⟨L, hL, hLi, hKL⟩ := descent K
  have hr : ∀ n : ℕ, (representable K : Matroid (Fin n) → Prop) = representable L :=
    fun n => funext fun M => propext (hKL n M)
  have hx : ∀ n : ℕ, (excludedMinor K : Matroid (Fin n) → Prop) = excludedMinor L := by
    intro n
    funext M
    simp only [excludedMinor, hr n]
  simp only [hr, hx]
  exact main_small h1 h2 L

end OMA.R_arxiv_1907_13343_R1
