import OMAStatements.S_mo_97773

open OMA.S_mo_97773
open scoped BigOperators BoundedContinuousFunction

noncomputable section

private abbrev ind {G : Type*} [TopologicalSpace G] [DiscreteTopology G] (S : Set G) :
    G →ᵇ ℝ := BoundedContinuousFunction.indicator S (isClopen_discrete S)

private lemma ind_apply {G : Type*} [TopologicalSpace G] [DiscreteTopology G]
    (S : Set G) (x : G) [Decidable (x ∈ S)] : ind S x = if x ∈ S then 1 else 0 := by
  change S.indicator (fun _ => (1 : ℝ)) x = _
  split_ifs with h
  · exact Set.indicator_of_mem h _
  · exact Set.indicator_of_notMem h _

private lemma mean_mono {G : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G]
    (m : LeftInvariantMean G) {f g : G →ᵇ ℝ} (h : ∀ x, f x ≤ g x) :
    m.toFun f ≤ m.toFun g := by
  have H := m.nonneg' (g - f) (fun x => sub_nonneg.mpr (h x))
  rwa [map_sub, sub_nonneg] at H

private lemma mean_const {G : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G]
    (m : LeftInvariantMean G) (r : ℝ) :
    m.toFun (r • (1 : G →ᵇ ℝ)) = r := by
  simp [m.map_one']

private lemma mean_nonneg {G : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G]
    (m : LeftInvariantMean G) (S : Set G) : 0 ≤ m.onSet S := by
  classical
  exact m.nonneg' _ (fun x => by rw [ind_apply]; split <;> norm_num)

private lemma mean_set_mono {G : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G]
    (m : LeftInvariantMean G) {S T : Set G} (h : S ⊆ T) : m.onSet S ≤ m.onSet T := by
  classical
  apply mean_mono
  intro x
  by_cases hx : x ∈ S
  · rw [ind_apply, ind_apply, if_pos hx, if_pos (h hx)]
  · simp only [ind_apply, hx, if_false]
    split <;> norm_num

private lemma translate_ind {G : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G]
    (g : G) (S : Set G) :
    ind ((g * ·) '' S) = (ind S).compContinuous
      ⟨fun x => g⁻¹ * x, continuous_of_discreteTopology⟩ := by
  classical
  ext x
  have hx : x ∈ (g * ·) '' S ↔ g⁻¹ * x ∈ S := by
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa using hy
    · intro h
      exact ⟨_, h, by simp⟩
  change ind ((g * ·) '' S) x = ind S (g⁻¹ * x)
  rw [ind_apply, ind_apply, hx]

private lemma mean_translate {G : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G]
    (m : LeftInvariantMean G) (g : G) (S : Set G) :
    m.onSet ((g * ·) '' S) = m.onSet S := by
  exact (congrArg m.toFun (translate_ind g S)).trans (m.map_translate' g (ind S))

private lemma mean_fibers {G A : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G]
    [Fintype A] (m : LeftInvariantMean G) (c : G → A) (r : A → ℝ) :
    m.toFun (∑ a, r a • ind (c ⁻¹' {a})) = ∑ a, r a * m.onSet (c ⁻¹' {a}) := by
  classical
  simp [map_sum, LeftInvariantMean.onSet]

private lemma eval_fibers {G A : Type*} [TopologicalSpace G] [DiscreteTopology G]
    [Fintype A] (c : G → A) (r : A → ℝ) (x : G) :
    (∑ a, r a • ind (c ⁻¹' {a})) x = r (c x) := by
  classical
  simp only [BoundedContinuousFunction.sum_apply, BoundedContinuousFunction.smul_apply,
    smul_eq_mul, ind_apply, Set.mem_preimage, Set.mem_singleton_iff, mul_ite, mul_one, mul_zero]
  simp [Finset.sum_ite_eq]


private lemma mean_fibers_sum {G A : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G]
    [Fintype A] (m : LeftInvariantMean G) (c : G → A) :
    ∑ a, m.onSet (c ⁻¹' {a}) = 1 := by
  have h : (∑ a, (1 : ℝ) • ind (c ⁻¹' {a})) = (1 : G →ᵇ ℝ) := by
    ext x
    rw [eval_fibers]
    rfl
  have H := (mean_fibers m c (fun _ => 1)).symm
  rw [h, m.map_one'] at H
  simpa only [one_mul] using H

private lemma mean_fibers_indicator {G A I : Type*} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] [Fintype A] [DecidableEq I]
    (m : LeftInvariantMean G) (c : G → A) (b : A → I) (i : I) :
    m.onSet ((b ∘ c) ⁻¹' {i}) =
      ∑ a, (if b a = i then 1 else 0) * m.onSet (c ⁻¹' {a}) := by
  classical
  rw [← mean_fibers]
  apply congrArg m.toFun
  apply BoundedContinuousFunction.ext
  intro x
  rw [eval_fibers, ind_apply]
  by_cases h : b (c x) = i <;> simp only [Function.comp_apply, Set.mem_preimage,
    Set.mem_singleton_iff, h, if_true, if_false]

/-- A maximal packing by the translates of a set gives a finite cover by sets of small mean. -/
private lemma small_fibers {G : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G]
    [Infinite G] (k : ℕ) (hk : 0 < k) :
    ∃ c : G → Fin k × Fin k, ∀ (m : LeftInvariantMean G) a,
      m.onSet (c ⁻¹' {a}) ≤ 1 / (k : ℝ) := by
  classical
  let e : Fin k ↪ G := ⟨fun i => Infinite.natEmbedding G i.val,
    fun _ _ h => Fin.val_injective ((Infinite.natEmbedding G).injective h)⟩
  let P : Set (Set G) := {s | ∀ i j : Fin k, ∀ x ∈ s, ∀ y ∈ s, e i * x = e j * y → x = y}
  obtain ⟨S, hS, hmax⟩ := zorn_subset P (by
    intro C hC hchain
    refine ⟨⋃₀ C, ?_, fun s hs => Set.subset_sUnion_of_mem hs⟩
    intro i j x hx y hy he
    obtain ⟨X, hX, hx⟩ := Set.mem_sUnion.mp hx
    obtain ⟨Y, hY, hy⟩ := Set.mem_sUnion.mp hy
    rcases hchain.total hX hY with h | h
    · exact hC hY i j x (h hx) y hy he
    · exact hC hX i j x hx y (h hy) he)
  let T (a : Fin k × Fin k) := ((e a.1)⁻¹ * e a.2 * ·) '' S
  have hcover (x : G) : ∃ a, x ∈ T a := by
    by_contra! h
    have hx : x ∉ S := by
      intro hx
      let i : Fin k := ⟨0, hk⟩
      exact h (i, i) ⟨x, hx, by simp⟩
    have hins : insert x S ∈ P := by
      intro i j y hy z hz he
      rcases Set.mem_insert_iff.mp hy with rfl | hy <;>
        rcases Set.mem_insert_iff.mp hz with rfl | hz
      · rfl
      · exfalso
        exact h (i, j) ⟨z, hz, by
          change (e i)⁻¹ * e j * z = y
          rw [mul_assoc, ← he, inv_mul_cancel_left]⟩
      · exfalso
        exact h (j, i) ⟨y, ‹y ∈ S›, by
          change (e j)⁻¹ * e i * y = z
          rw [mul_assoc, he, inv_mul_cancel_left]⟩
      · exact hS i j y hy z hz he
    exact hx (hmax hins (Set.subset_insert x S) (Set.mem_insert x S))
  choose c hc using hcover
  have hpack (x : G) :
      (∑ i : Fin k, ind ((e i * ·) '' S)) x ≤ (1 : G →ᵇ ℝ) x := by
    rw [BoundedContinuousFunction.sum_apply]
    change (∑ i : Fin k, ind ((e i * ·) '' S) x) ≤ 1
    by_cases h : ∃ i : Fin k, x ∈ (e i * ·) '' S
    · obtain ⟨i, hi⟩ := h
      rw [Finset.sum_eq_single i]
      · simp only [ind_apply, if_pos hi, le_refl]
      · intro j _ hji
        rw [ind_apply, if_neg]
        intro hj
        obtain ⟨y, hy, hiy⟩ := hi
        obtain ⟨z, hz, hjz⟩ := hj
        have hyz := hS i j y hy z hz (hiy.trans hjz.symm)
        subst z
        exact hji (e.injective (mul_right_cancel (hjz.trans hiy.symm)))
      · simp
    · push Not at h
      simp only [ind_apply, h, if_false, Finset.sum_const_zero, zero_le_one]
  refine ⟨c, fun m a => ?_⟩
  have hmass := mean_mono m hpack
  rw [m.map_one', map_sum] at hmass
  change (∑ i : Fin k, m.onSet ((e i * ·) '' S)) ≤ 1 at hmass
  simp only [mean_translate, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hmass
  calc
    m.onSet (c ⁻¹' {a}) ≤ m.onSet (T a) := mean_set_mono m (fun x hx => by
      change c x = a at hx
      simpa only [hx] using hc x)
    _ = m.onSet S := mean_translate m _ _
    _ ≤ 1 / (k : ℝ) :=
      (le_div_iff₀ (by exact_mod_cast hk)).mpr (by simpa [mul_comm] using hmass)
/-- A choice with nonpositive cross term increases the squared error by at most
the squared size of one increment. -/
private lemma round_vectors {A I D : Type*} [Fintype I] [Nonempty I] [Fintype D]
    (p : A → I → ℝ) (hp : ∀ a i, 0 ≤ p a i) (hs : ∀ a, ∑ i, p a i = 1)
    (d : A → I → D → ℝ) (hd : ∀ a z, ∑ i, p a i * d a i z = 0)
    (B : A → ℝ) (hB : ∀ a i, ∑ z, (d a i z)^2 ≤ B a) (s : Finset A) :
    ∃ b : A → I, ∑ z, (∑ a ∈ s, d a (b a) z)^2 ≤ ∑ a ∈ s, B a := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => Classical.arbitrary I, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨b, hb⟩ := ih
    let e (z : D) : ℝ := ∑ x ∈ s, d x (b x) z
    let cross (i : I) := ∑ z, e z * d a i z
    obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ cross Finset.univ_nonempty
    have hc : ∑ l, p a l * cross l = 0 := by
      simp only [cross, Finset.mul_sum]
      rw [Finset.sum_comm]
      simp only [mul_left_comm (p a _) (e _), ← Finset.mul_sum, hd, mul_zero,
        Finset.sum_const_zero]
    have hi0 : cross i ≤ 0 := by
      calc
        cross i = ∑ l, p a l * cross i := by rw [← Finset.sum_mul, hs, one_mul]
        _ ≤ ∑ l, p a l * cross l :=
          Finset.sum_le_sum fun l hl => mul_le_mul_of_nonneg_left (hi l hl) (hp a l)
        _ = 0 := hc
    let b' (x : A) := if x = a then i else b x
    have hsum (z : D) : (∑ x ∈ insert a s, d x (b' x) z) = e z + d a i z := by
      rw [Finset.sum_insert ha, add_comm]
      simp only [b', if_pos rfl]
      congr 1
      apply Finset.sum_congr rfl
      intro x hx
      have hxne : x ≠ a := fun h => ha (h ▸ hx)
      simp only [if_neg hxne]
    refine ⟨b', ?_⟩
    simp only [hsum, Finset.sum_insert ha]
    have hsq :
        ∑ z, (e z + d a i z)^2 = (∑ z, (e z)^2) + 2 * cross i + ∑ z, (d a i z)^2 := by
      simp only [add_sq, Finset.sum_add_distrib, cross, Finset.mul_sum]
      congr 2
      apply Finset.sum_congr rfl
      intros
      ring
    rw [hsq]
    linarith [hB a i]

private lemma round_partition {A I J : Type*} [Fintype A] [Fintype I] [Nonempty I] [DecidableEq I] [Fintype J]
    (p : A → I → ℝ) (hp : ∀ a i, 0 ≤ p a i) (hs : ∀ a, ∑ i, p a i = 1)
    (w : A → J → ℝ) (δ : ℝ) (hw : ∀ a j, 0 ≤ w a j) (hwδ : ∀ a j, w a j ≤ δ)
    (hw1 : ∀ j, ∑ a, w a j = 1) :
    ∃ b : A → I, ∀ j i,
      ((∑ a, (if b a = i then 1 else 0) * w a j) - ∑ a, p a i * w a j)^2 ≤
        (Fintype.card I * Fintype.card J : ℝ) * δ := by
  classical
  let d (a : A) (l : I) (z : I × J) := ((if l = z.1 then 1 else 0) - p a z.1) * w a z.2
  have hp1 (a : A) (i : I) : p a i ≤ 1 := by
    rw [← hs a]
    exact Finset.single_le_sum (fun j _ => hp a j) (Finset.mem_univ i)
  have hd (a : A) (z : I × J) : ∑ l, p a l * d a l z = 0 := by
    simp only [d, ← mul_assoc, ← Finset.sum_mul, mul_sub, Finset.sum_sub_distrib,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, hs, one_mul, sub_self, zero_mul]
  let B (a : A) := ∑ z : I × J, δ * w a z.2
  have hB (a : A) (l : I) : ∑ z, (d a l z)^2 ≤ B a := by
    apply Finset.sum_le_sum
    intro z _
    have h : |(if l = z.1 then 1 else 0) - p a z.1| ≤ 1 := by
      rw [abs_le]
      split_ifs <;> constructor <;> linarith [hp a z.1, hp1 a z.1]
    have h' : |d a l z| ≤ w a z.2 := by
      dsimp only [d]
      rw [abs_mul, abs_of_nonneg (hw a z.2)]
      exact mul_le_of_le_one_left (hw a z.2) h
    calc
      (d a l z)^2 = |d a l z| * |d a l z| := by rw [← sq, sq_abs]
      _ ≤ w a z.2 * w a z.2 :=
        mul_le_mul h' h' (abs_nonneg _) (hw a z.2)
      _ ≤ δ * w a z.2 := mul_le_mul_of_nonneg_right (hwδ a z.2) (hw a z.2)
  obtain ⟨b, hb⟩ := round_vectors p hp hs d hd B hB Finset.univ
  have htotal : ∑ a, B a = (Fintype.card I * Fintype.card J : ℝ) * δ := by
    simp only [B]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hw1, mul_one, Finset.sum_const, Finset.card_univ,
      Fintype.card_prod, nsmul_eq_mul, Nat.cast_mul]
  refine ⟨b, fun j i => ?_⟩
  have H := Finset.single_le_sum (s := Finset.univ)
    (f := fun z : I × J => (∑ a, d a (b a) z)^2) (fun z _ => sq_nonneg _)
    (Finset.mem_univ (i, j))
  exact (by simpa only [d, sub_mul, Finset.sum_sub_distrib] using H.trans (hb.trans_eq htotal))

private lemma mean_toFun_injective {G : Type*} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] :
    Function.Injective (LeftInvariantMean.toFun (G := G)) := by
  intro ⟨f, hf, hf₁, hf₂⟩ ⟨g, hg, hg₁, hg₂⟩ h
  change f = g at h
  subst g
  rfl

/-- The expected score of another mean’s evaluation vector is lower by the
squared distance between the two evaluation vectors. -/
private lemma fractional_division {G I : Type*} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] [Fintype I] [Nonempty I] (μ : I → LeftInvariantMean G)
    (hμ : Function.Injective μ) :
    ∃ f : I → G →ᵇ ℝ,
      (∀ x, (fun i => f i x) ∈ stdSimplex ℝ I) ∧
      ∀ j l, l ≠ j → (μ j).toFun (f l) < (μ j).toFun (f j) := by
  classical
  have ht (a : I × I) : ∃ t : G →ᵇ ℝ,
      a.1 ≠ a.2 → (μ a.1).toFun t ≠ (μ a.2).toFun t := by
    by_cases h : a.1 = a.2
    · exact ⟨0, fun h' => (h' h).elim⟩
    · by_contra! hh
      apply h
      apply hμ
      apply mean_toFun_injective
      exact LinearMap.ext fun t => (hh t).2
  choose t ht using ht
  let v (i : I) (a : I × I) := (μ i).toFun (t a)
  let score (i : I) : G →ᵇ ℝ :=
    ∑ a, (2 * v i a) • t a - (∑ a, (v i a)^2) • (1 : G →ᵇ ℝ)
  have heval (j i : I) : (μ j).toFun (score i) =
      (∑ a, 2 * v i a * v j a) - ∑ a, (v i a)^2 := by
    simp only [score, map_sub, map_sum, map_smul, smul_eq_mul, v, (μ j).map_one', mul_one]
  have hscore (j l : I) (hl : l ≠ j) : (μ j).toFun (score l) < (μ j).toFun (score j) := by
    have H : 0 < ∑ a, (v l a - v j a)^2 := by
      have hh := ht (l, j) hl
      exact lt_of_lt_of_le (sq_pos_of_ne_zero (sub_ne_zero.mpr hh))
        (Finset.single_le_sum (f := fun a => (v l a - v j a)^2) (fun _ _ => sq_nonneg _)
          (Finset.mem_univ (l, j)))
    have heq : (μ j).toFun (score j) - (μ j).toFun (score l) =
        ∑ a, (v l a - v j a)^2 := by
      simp only [heval, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro a _
      ring
    exact sub_pos.mp (heq ▸ H)
  let q : ℝ := 1 / Fintype.card I
  have hcard : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos (α := I)
  have hq : 0 < q := by exact div_pos one_pos hcard
  have hqcard : (Fintype.card I : ℝ) * q = 1 := by
    rw [mul_comm]
    exact div_mul_cancel₀ 1 hcard.ne'
  let center : G →ᵇ ℝ := q • ∑ i, score i
  let g (i : I) := score i - center
  let B : ℝ := 1 + ∑ i, ‖g i‖
  have hB : 0 < B := by
    dsimp only [B]
    positivity
  let c : ℝ := q / B
  have hc : 0 < c := div_pos hq hB
  let f (i : I) := q • (1 : G →ᵇ ℝ) + c • g i
  refine ⟨f, fun x => ⟨fun i => ?_, ?_⟩, fun j l hl => ?_⟩
  · have hnorm : ‖g i‖ ≤ B := by
      apply le_trans (Finset.single_le_sum (fun j _ => norm_nonneg (g j)) (Finset.mem_univ i))
      dsimp only [B]
      linarith
    have hlow := BoundedContinuousFunction.neg_norm_le_apply (g i) x
    have hcB : c * B = q := div_mul_cancel₀ q hB.ne'
    change 0 ≤ q * 1 + c * g i x
    linarith [mul_le_mul_of_nonneg_left hnorm hc.le, mul_le_mul_of_nonneg_left hlow hc.le]
  · have hg : (∑ i, g i x) = 0 := by
      change ∑ i, (score i x - q * (∑ j, score j) x) = 0
      rw [BoundedContinuousFunction.sum_apply, Finset.sum_sub_distrib]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, hqcard,
        one_mul, sub_self]
    change ∑ i, (q * 1 + c * g i x) = 1
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hg]
    simp only [mul_one, mul_zero, add_zero, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_comm q, hqcard]
  · simp only [f, g, map_add, map_sub, map_smul, smul_eq_mul]
    exact add_lt_add_right (mul_lt_mul_of_pos_left (sub_lt_sub_right (hscore j l hl) _) hc) _

private lemma mean_approximation {G A : Type*} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] [Fintype A] (m : LeftInvariantMean G) (f : G →ᵇ ℝ)
    (c : G → A) (p : A → ℝ) (ε : ℝ) (h : ∀ x, |f x - p (c x)| ≤ ε) :
    |m.toFun f - ∑ a, p a * m.onSet (c ⁻¹' {a})| ≤ ε := by
  let g : G →ᵇ ℝ := ∑ a, p a • ind (c ⁻¹' {a})
  have hg (x : G) : g x = p (c x) := eval_fibers c p x
  have hlo := mean_mono m (f := (-ε) • (1 : G →ᵇ ℝ)) (g := f - g) (fun x => by
    change -ε * 1 ≤ f x - g x
    rw [mul_one, hg]
    exact (abs_le.mp (h x)).1)
  have hhi := mean_mono m (f := f - g) (g := ε • (1 : G →ᵇ ℝ)) (fun x => by
    change f x - g x ≤ ε * 1
    rw [mul_one, hg]
    exact (abs_le.mp (h x)).2)
  rw [map_sub, mean_const, mean_fibers] at hlo hhi
  exact abs_le.mpr ⟨hlo, hhi⟩

/-- Finitely many small fibers carrying almost constant probabilities can be
assigned to single recipients with arbitrarily small error in all the means. -/
private lemma approximate_division {G I : Type*} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] [Infinite G] [Fintype I] [Nonempty I] [DecidableEq I]
    (μ : I → LeftInvariantMean G) (f : I → G →ᵇ ℝ)
    (hf : ∀ x, (fun i => f i x) ∈ stdSimplex ℝ I) {ε : ℝ} (hε : 0 < ε) :
    ∃ b : G → I, ∀ j i, |(μ j).onSet (b ⁻¹' {i}) - (μ j).toFun (f i)| < ε := by
  classical
  let r := ε / 2
  have hr : 0 < r := half_pos hε
  obtain ⟨k, hk⟩ := exists_nat_gt ((Fintype.card I : ℝ)^2 / r^2)
  have hkpos : (0 : ℝ) < k := lt_of_le_of_lt (by positivity) hk
  obtain ⟨c, hc⟩ := small_fibers (G := G) k (by exact_mod_cast hkpos)
  let U (p : stdSimplex ℝ I) := Metric.ball (p : I → ℝ) r
  obtain ⟨s, hs⟩ := (isCompact_stdSimplex ℝ I).elim_finite_subcover U
    (fun _ => Metric.isOpen_ball) (by
      intro p hp
      exact Set.mem_iUnion.mpr ⟨⟨p, hp⟩, Metric.mem_ball_self hr⟩)
  have hcenter (x : G) : ∃ a : s, dist (fun i => f i x) (a.1 : I → ℝ) < r := by
    obtain ⟨p, hp⟩ := Set.mem_iUnion.mp (hs (hf x))
    obtain ⟨hp, hdist⟩ := Set.mem_iUnion.mp hp
    exact ⟨⟨p, hp⟩, hdist⟩
  choose v hv using hcenter
  let A := (Fin k × Fin k) × s
  let C (x : G) : A := (c x, v x)
  let p (a : A) (i : I) := (a.2.1 : I → ℝ) i
  let w (a : A) (j : I) := (μ j).onSet (C ⁻¹' {a})
  have hmass (a : A) (j : I) : w a j ≤ 1 / (k : ℝ) := by
    apply (mean_set_mono (μ j) (T := c ⁻¹' {a.1}) ?_).trans (hc (μ j) a.1)
    intro x hx
    exact congrArg Prod.fst (show C x = a from hx)
  obtain ⟨b, hb⟩ := round_partition p (fun a => a.2.1.2.1) (fun a => a.2.1.2.2)
    w (1 / (k : ℝ)) (fun a j => mean_nonneg (μ j) _) hmass
    (fun j => mean_fibers_sum (μ j) C)
  refine ⟨b ∘ C, fun j i => ?_⟩
  let M := (μ j).onSet ((b ∘ C) ⁻¹' {i})
  let P := ∑ a, p a i * w a j
  have hMP : |M - P| < r := by
    have H := hb j i
    rw [← mean_fibers_indicator (μ j) C b i] at H
    have hk' : (Fintype.card I : ℝ)^2 < (k : ℝ) * r^2 :=
      (div_lt_iff₀ (sq_pos_of_pos hr)).mp hk
    have hbound : (Fintype.card I * Fintype.card I : ℝ) * (1 / (k : ℝ)) < r^2 := by
      rw [mul_one_div, ← sq, div_lt_iff₀ hkpos, mul_comm (r^2)]
      exact hk'
    have h := sq_lt_sq.mp (H.trans_lt hbound)
    exact (abs_of_pos hr) ▸ h
  have hP : |(μ j).toFun (f i) - P| ≤ r := by
    apply mean_approximation (μ j) (f i) C (fun a => p a i) r
    intro x
    exact le_of_lt (by simpa only [Real.dist_eq] using (dist_pi_lt_iff hr).mp (hv x) i)
  change |M - (μ j).toFun (f i)| < ε
  calc
    |M - (μ j).toFun (f i)| ≤ |M - P| + |(μ j).toFun (f i) - P| := by
      simpa only [abs_sub_comm P] using abs_sub_le M P ((μ j).toFun (f i))
    _ < ε := by dsimp only [r] at hMP hP; linarith

theorem OMA.solution : type_of% @OMA.S_mo_97773.main := by
  classical
  intro G _ _ _ _ n hn μ hμ
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨f, hf, hstrict⟩ := fractional_division μ hμ
  let own (a : Fin n × Fin n) := (μ a.1).toFun (f a.1)
  let other (a : Fin n × Fin n) :=
    if a.2 = a.1 then own a - 1 else (μ a.1).toFun (f a.2)
  have hgap (a : Fin n × Fin n) : other a < own a := by
    dsimp only [other]
    split_ifs with h
    · linarith
    · exact hstrict a.1 a.2 h
  obtain ⟨ε, hε, hεgap⟩ := Pi.exists_forall_pos_add_lt hgap
  obtain ⟨b, hb⟩ := approximate_division μ f hf (half_pos hε)
  let K (i : Fin n) := b ⁻¹' {i}
  have hpref (j l : Fin n) (hl : l ≠ j) : (μ j).onSet (K l) < (μ j).onSet (K j) := by
    have ⟨_, hl'⟩ := abs_lt.mp (hb j l)
    have ⟨hj', _⟩ := abs_lt.mp (hb j j)
    have h := hεgap (j,l)
    simp only [other, own, hl, if_false] at h
    change (μ j).onSet (K l) < (μ j).onSet (K j)
    linarith
  refine ⟨K, fun i => ?_, fun i j hij => ?_, ?_, fun j l hl => (hpref j l hl).le⟩
  · by_cases hi : ∃ l : Fin n, l ≠ i
    · obtain ⟨l, hl⟩ := hi
      have hpos := (mean_nonneg (μ i) (K l)).trans_lt (hpref i l hl)
      by_contra! h
      rw [h] at hpos
      have hzero : ind (∅ : Set G) = 0 := by
        ext x
        rw [ind_apply, if_neg (Set.notMem_empty x)]
        rfl
      simp only [LeftInvariantMean.onSet, hzero, map_zero, lt_irrefl] at hpos
    · have h : b (1 : G) = i := by
        by_contra h
        exact hi ⟨b 1, h⟩
      exact ⟨1, h⟩
  · exact Set.disjoint_left.mpr fun x (hx : b x = i) (hy : b x = j) => hij (hx.symm.trans hy)
  · exact Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr ⟨b x, rfl⟩
