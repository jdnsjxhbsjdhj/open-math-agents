import OMAStatements.S_mo_506230

open OMA.S_mo_506230

namespace OMA.P506230

/-! ### Words -/

/-- All binary words of length `L`. -/
def W (L : ℕ) : Finset (List Bool) := (Finset.univ : Finset (List.Vector Bool L)).image (fun v => v.1)

theorem mem_W {L : ℕ} {w : List Bool} : w ∈ W L ↔ w.length = L := by
  constructor
  · intro h
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 h
    exact v.2
  · intro h
    exact Finset.mem_image.2 ⟨⟨w, h⟩, Finset.mem_univ _, rfl⟩

theorem card_W (L : ℕ) : (W L).card = 2 ^ L := by
  refine (Finset.card_image_of_injective _ (fun a b h => Subtype.ext h)).trans ?_
  exact (Finset.card_univ (α := List.Vector Bool L)).trans ((card_vector L).trans (by simp))

/-- Words of length `L` which extend `u`. -/
def Ext (u : List Bool) (L : ℕ) : Finset (List Bool) := (W (L - u.length)).image (fun v => u ++ v)

theorem card_Ext (u : List Bool) (L : ℕ) : (Ext u L).card = 2 ^ (L - u.length) := by
  unfold Ext
  rw [Finset.card_image_of_injective _ (List.append_right_injective u), card_W]

theorem mem_Ext {u : List Bool} {L : ℕ} (hu : u.length ≤ L) {w : List Bool} :
    w ∈ Ext u L ↔ w.length = L ∧ u <+: w := by
  constructor
  · intro h
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 h
    rw [mem_W] at hv
    refine ⟨?_, List.prefix_append u v⟩
    simp only [List.length_append]; omega
  · rintro ⟨h, v, rfl⟩
    refine Finset.mem_image.2 ⟨v, mem_W.2 ?_, rfl⟩
    simp only [List.length_append] at h; omega

theorem pow_sub_cast {l L : ℕ} (h : l ≤ L) : ((2 ^ (L - l) : ℕ) : ℝ) = 2 ^ L * (1 / 2 : ℝ) ^ l := by
  have h2 : (2 : ℝ) ^ L = 2 ^ (L - l) * 2 ^ l := by rw [← pow_add]; congr 1; omega
  rw [h2, mul_assoc, ← mul_pow]
  norm_num

/-- Kraft's inequality. -/
theorem kraft {ι : Type} [Fintype ι] (c : ι → List Bool) (hc : ∀ i j, c i <+: c j → i = j) :
    ∑ i, (1 / 2 : ℝ) ^ (c i).length ≤ 1 := by
  classical
  set L := Finset.univ.sup (fun i => (c i).length) with hL
  have hle : ∀ i, (c i).length ≤ L := fun i => Finset.le_sup (f := fun i => (c i).length) (Finset.mem_univ i)
  have hdis : ((Finset.univ : Finset ι) : Set ι).PairwiseDisjoint (fun i => Ext (c i) L) := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro w h1 h2
    rw [mem_Ext (hle _)] at h1 h2
    rcases List.prefix_or_prefix_of_prefix h1.2 h2.2 with h | h
    · exact hij (hc _ _ h)
    · exact hij (hc _ _ h).symm
  have hsub : Finset.univ.biUnion (fun i => Ext (c i) L) ⊆ W L := by
    intro w hw
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 hw
    exact mem_W.2 ((mem_Ext (hle i)).1 hi).1
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_biUnion hdis, card_W] at hcard
  simp only [card_Ext] at hcard
  have h3 : ((∑ i, 2 ^ (L - (c i).length) : ℕ) : ℝ) ≤ ((2 ^ L : ℕ) : ℝ) := by exact_mod_cast hcard
  rw [Nat.cast_sum, Finset.sum_congr rfl (fun i _ => pow_sub_cast (hle i)), ← Finset.mul_sum] at h3
  push_cast at h3
  have h4 : (0 : ℝ) < 2 ^ L := by positivity
  nlinarith

/-- The converse of Kraft's inequality. -/
theorem kraft_conv {ι : Type} (l : ι → ℕ) (s : Finset ι) :
    ∑ i ∈ s, (1 / 2 : ℝ) ^ l i ≤ 1 →
      ∃ c : ι → List Bool, (∀ i ∈ s, (c i).length = l i) ∧ ∀ i ∈ s, ∀ j ∈ s, c i <+: c j → i = j := by
  classical
  induction s using Finset.induction_on_max_value l with
  | empty => intro _; exact ⟨fun _ => [], by simp, by simp⟩
  | insert a s ha hmax ih =>
    intro hsum
    rw [Finset.sum_insert ha] at hsum
    have hpos : (0 : ℝ) < (1 / 2) ^ l a := by positivity
    obtain ⟨c, hc1, hc2⟩ := ih (by linarith)
    have hex : ∃ w ∈ W (l a), w ∉ s.biUnion (fun i => Ext (c i) (l a)) := by
      by_contra hcon
      push Not at hcon
      have h1 : (W (l a)).card ≤ ∑ i ∈ s, (Ext (c i) (l a)).card :=
        (Finset.card_le_card hcon).trans Finset.card_biUnion_le
      rw [card_W] at h1
      simp only [card_Ext] at h1
      have h2 : ((2 ^ l a : ℕ) : ℝ) ≤ ((∑ i ∈ s, 2 ^ (l a - (c i).length) : ℕ) : ℝ) := by exact_mod_cast h1
      have h3 : ((∑ i ∈ s, 2 ^ (l a - (c i).length) : ℕ) : ℝ) = 2 ^ l a * ∑ i ∈ s, (1 / 2 : ℝ) ^ l i := by
        rw [Nat.cast_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [hc1 i hi]
        exact pow_sub_cast (hmax i hi)
      rw [h3] at h2
      push_cast at h2
      have h4 : (0 : ℝ) < 2 ^ l a := by positivity
      have h5 : ∑ i ∈ s, (1 / 2 : ℝ) ^ l i < 1 := by linarith
      nlinarith
    obtain ⟨w, hw1, hw2⟩ := hex
    rw [mem_W] at hw1
    have hno : ∀ i ∈ s, ¬ c i <+: w := by
      intro i hi hp
      refine hw2 (Finset.mem_biUnion.2 ⟨i, hi, (mem_Ext ?_).2 ⟨hw1, hp⟩⟩)
      rw [hc1 i hi]; exact hmax i hi
    have hne : ∀ i ∈ s, i ≠ a := fun i hi h => ha (h ▸ hi)
    refine ⟨fun i => if i = a then w else c i, ?_, ?_⟩
    · intro i hi
      rcases Finset.mem_insert.1 hi with rfl | hi
      · simp [hw1]
      · simp [hne i hi, hc1 i hi]
    · intro i hi j hj hp
      rcases Finset.mem_insert.1 hi with rfl | hi' <;> rcases Finset.mem_insert.1 hj with rfl | hj'
      · rfl
      · exfalso
        simp only [if_true, if_neg (hne j hj')] at hp
        have h6 : w = c j := by
          apply hp.eq_of_length_le
          rw [hc1 j hj', hw1]; exact hmax j hj'
        exact hno j hj' (h6 ▸ List.prefix_refl _)
      · exfalso
        simp only [if_true, if_neg (hne i hi')] at hp
        exact hno i hi' hp
      · simp only [if_neg (hne i hi'), if_neg (hne j hj')] at hp
        exact hc2 i hi' j hj' hp

/-! ### Gibbs' inequality -/

theorem gibbs {ι : Type} [Fintype ι] (p : ι → ℝ) (l : ι → ℕ) (hp : IsDist p)
    (hl : ∑ i, (1 / 2 : ℝ) ^ l i ≤ 1) : H p ≤ Real.log 2 * ∑ i, p i * (l i : ℝ) := by
  have key : ∀ i, Real.negMulLog (p i) - Real.log 2 * (p i * (l i : ℝ)) ≤ (1 / 2 : ℝ) ^ l i - p i := by
    intro i
    have hr : (0 : ℝ) < (1 / 2) ^ l i := by positivity
    rcases (hp.1 i).eq_or_lt with h | h
    · rw [← h]; simp
    · have h1 := Real.log_le_sub_one_of_pos (div_pos hr h)
      rw [Real.log_div hr.ne' h.ne', Real.log_pow, one_div, Real.log_inv] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 h.le
      have h3 : p i * ((2 : ℝ)⁻¹ ^ l i / p i - 1) = (2 : ℝ)⁻¹ ^ l i - p i := by field_simp
      rw [h3] at h2
      rw [Real.negMulLog, one_div]
      linarith
  have h := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => key i)
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hp.2, ← Finset.mul_sum] at h
  unfold H
  linarith

/-! ### Machines -/

theorem K_spec {α : Type} (U : Machine α) (x : α) : ∃ u, U.run u = some x ∧ u.length = K U x := by
  have h : {n | ∃ u, U.run u = some x ∧ u.length = n}.Nonempty := by
    obtain ⟨u, hu⟩ := U.total x
    exact ⟨_, u, hu, rfl⟩
  exact Nat.sInf_mem h

theorem machine_kraft {α ι : Type} [Fintype ι] (U : Machine α) (x : ι → α) (hx : Function.Injective x) :
    ∑ i, (1 / 2 : ℝ) ^ K U (x i) ≤ 1 := by
  choose c hc1 hc2 using fun i => K_spec U (x i)
  have h := kraft c (fun i j hp => by
    have h1 := U.prefixFree (c i) (c j) (by rw [hc1]; simp) (by rw [hc1]; simp) hp
    have h2 := hc1 i
    rw [h1, hc1 j] at h2
    exact hx (Option.some.inj h2).symm)
  simpa only [hc2] using h

theorem lower {α ι : Type} [Fintype ι] (U : Machine α) (x : ι → α) (p : ι → ℝ) (hx : Function.Injective x)
    (hp : IsDist p) : H p ≤ Real.log 2 * meanK U x p :=
  gibbs p _ hp (machine_kraft U x hx)

theorem sum_work {ι : Type} [Fintype ι] (p : ι → ℝ) (hp : IsDist p) (τ : ℝ) (n : ℕ) (l : ι → ℝ) :
    ∑ i, p i * (τ * Real.log 2 * ((n : ℝ) - l i)) = τ * (n * Real.log 2 - Real.log 2 * ∑ i, p i * l i) := by
  have h : ∀ i, p i * (τ * Real.log 2 * ((n : ℝ) - l i)) =
      τ * Real.log 2 * n * p i - τ * Real.log 2 * (p i * l i) := fun i => by ring
  rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hp.2]
  ring

theorem work_eq {α ι : Type} [Fintype ι] (U : Machine α) (x : ι → α) (p : ι → ℝ) (hp : IsDist p) (τ : ℝ) (n : ℕ) :
    work τ n U x p = τ * (n * Real.log 2 - Real.log 2 * meanK U x p) :=
  sum_work p hp τ n _

theorem exists_machine {ι : Type} [Fintype ι] (l : ι → ℕ) (hl : ∑ i, (1 / 2 : ℝ) ^ l i ≤ 1) :
    ∃ U : Machine ι, ∀ i, K U i ≤ l i := by
  classical
  obtain ⟨c, hc1, hc2⟩ := kraft_conv l Finset.univ hl
  have hinj : ∀ i j, c i = c j → i = j := fun i j h =>
    hc2 i (Finset.mem_univ _) j (Finset.mem_univ _) (h ▸ List.prefix_refl _)
  have hrun : ∀ i, (if h : ∃ j, c j = c i then some h.choose else none) = some i := by
    intro i
    have h : ∃ j, c j = c i := ⟨i, rfl⟩
    rw [dif_pos h, hinj _ _ h.choose_spec]
  refine ⟨⟨fun u => if h : ∃ i, c i = u then some h.choose else none, ?_, fun i => ⟨c i, hrun i⟩⟩, ?_⟩
  · intro u v hu hv huv
    have h1 : ∃ i, c i = u := by
      by_contra h; exact hu (dif_neg h)
    have h2 : ∃ i, c i = v := by
      by_contra h; exact hv (dif_neg h)
    obtain ⟨i, rfl⟩ := h1
    obtain ⟨j, rfl⟩ := h2
    rw [hc2 i (Finset.mem_univ _) j (Finset.mem_univ _) huv]
  · intro i
    exact Nat.sInf_le ⟨c i, hrun i, hc1 i (Finset.mem_univ _)⟩

theorem upper {ι : Type} [Fintype ι] (p : ι → ℝ) (hp : IsDist p) (h0 : ∀ i, 0 < p i) :
    ∃ U : Machine ι, Real.log 2 * meanK U id p < H p + Real.log 2 := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : ∀ i, p i ≤ 1 := fun i => hp.2 ▸ Finset.single_le_sum (fun j _ => hp.1 j) (Finset.mem_univ i)
  let l : ι → ℕ := fun i => ⌈-Real.log (p i) / Real.log 2⌉₊
  have hla : ∀ i, -Real.log (p i) ≤ Real.log 2 * l i := by
    intro i
    have := Nat.le_ceil (-Real.log (p i) / Real.log 2)
    rw [div_le_iff₀ hl2] at this
    rw [mul_comm]; exact this
  have hlb : ∀ i, Real.log 2 * l i < -Real.log (p i) + Real.log 2 := by
    intro i
    have hn : 0 ≤ -Real.log (p i) / Real.log 2 :=
      div_nonneg (by have := Real.log_nonpos (h0 i).le (h1 i); linarith) hl2.le
    have := Nat.ceil_lt_add_one hn
    have h3 := mul_lt_mul_of_pos_left this hl2
    have h4 : Real.log 2 * (-Real.log (p i) / Real.log 2 + 1) = -Real.log (p i) + Real.log 2 := by
      field_simp
    rw [h4] at h3; exact h3
  have hk : ∑ i, (1 / 2 : ℝ) ^ l i ≤ 1 := by
    refine le_trans (Finset.sum_le_sum fun i _ => ?_) hp.2.le
    have hr : (0 : ℝ) < (1 / 2) ^ l i := by positivity
    rw [← Real.log_le_log_iff hr (h0 i), Real.log_pow, one_div, Real.log_inv]
    have := hla i
    linarith
  obtain ⟨U, hU⟩ := exists_machine l hk
  refine ⟨U, ?_⟩
  have hne : (Finset.univ : Finset ι).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have := hp.2
    rw [h] at this; simp at this
  have hsum : ∑ i, p i * (Real.log 2 * (K U i : ℝ)) < ∑ i, (Real.negMulLog (p i) + p i * Real.log 2) := by
    refine Finset.sum_lt_sum_of_nonempty hne fun i _ => ?_
    have h5 : (K U i : ℝ) ≤ l i := by exact_mod_cast hU i
    have h6 : Real.log 2 * (K U i : ℝ) < -Real.log (p i) + Real.log 2 :=
      (mul_le_mul_of_nonneg_left h5 hl2.le).trans_lt (hlb i)
    have h7 := mul_lt_mul_of_pos_left h6 (h0 i)
    rw [Real.negMulLog]
    linarith
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, hp.2, one_mul] at hsum
  have h8 : Real.log 2 * meanK U id p = ∑ i, p i * (Real.log 2 * (K U i : ℝ)) := by
    unfold meanK
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by simp only [id]; ring
  rw [h8]; exact hsum

/-! ### The uncertainty relation for a unit vector -/

section MU

variable {ι : Type} [Fintype ι]

/-- The function `a * |a| ^ z`. -/
noncomputable def tw (a z : ℂ) : ℂ := a * Complex.exp (z * (Real.log ‖a‖ : ℝ))

theorem norm_tw (a z : ℂ) : ‖tw a z‖ = ‖a‖ * Real.exp (z.re * Real.log ‖a‖) := by
  rw [tw, norm_mul, Complex.norm_exp]
  simp [Complex.mul_re]

theorem norm_tw_zero (a z : ℂ) (hz : z.re = 0) : ‖tw a z‖ = ‖a‖ := by
  rw [norm_tw, hz]; simp

theorem norm_tw_one (a z : ℂ) (hz : z.re = 1) : ‖tw a z‖ = ‖a‖ ^ 2 := by
  rw [norm_tw, hz, one_mul]
  by_cases h : a = 0
  · simp [h]
  · rw [Real.exp_log (norm_pos_iff.2 h)]; ring

theorem norm_comb (e : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) (x : ι → ℂ) (hx : ∑ i, ‖x i‖ ^ 2 = 1) :
    ‖∑ i, x i • e i‖ = 1 := by
  have h := e.orthonormal.inner_sum x x Finset.univ
  have h2 : ∑ i, (starRingEnd ℂ) (x i) * x i = 1 := by
    have : ∀ i, (starRingEnd ℂ) (x i) * x i = ((‖x i‖ ^ 2 : ℝ) : ℂ) := fun i => by
      rw [Complex.conj_mul']; push_cast; rfl
    rw [Finset.sum_congr rfl fun i _ => this i, ← Complex.ofReal_sum, hx]; simp
  rw [h2, inner_self_eq_norm_sq_to_K] at h
  have h3 : ‖∑ i, x i • e i‖ ^ 2 = 1 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_pow, Complex.ofReal_one]
    exact h
  nlinarith [norm_nonneg (∑ i, x i • e i)]

/-- The interpolating function. -/
noncomputable def FF (e f : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) (v : EuclideanSpace ℂ ι) (z : ℂ) : ℂ :=
  ∑ j, ∑ i, tw (inner ℂ v (f j)) z * inner ℂ (f j) (e i) * tw (inner ℂ (e i) v) z

theorem FF_eq (e f : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) (v : EuclideanSpace ℂ ι) (z : ℂ) : FF e f v z =
    inner ℂ (∑ j, (starRingEnd ℂ) (tw (inner ℂ v (f j)) z) • f j) (∑ i, tw (inner ℂ (e i) v) z • e i) := by
  rw [sum_inner]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_smul_left, inner_smul_right, Complex.conj_conj]
  ring

theorem FF_zero_line (e f : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) (v : EuclideanSpace ℂ ι) (hv : ‖v‖ = 1) (z : ℂ) (hz : z.re = 0) :
    ‖FF e f v z‖ ≤ 1 := by
  rw [FF_eq]
  refine (norm_inner_le_norm _ _).trans ?_
  rw [norm_comb f, norm_comb e, one_mul]
  · simp only [norm_tw_zero _ _ hz]
    rw [e.sum_sq_norm_inner_right, hv]; norm_num
  · simp only [RCLike.norm_conj, norm_tw_zero _ _ hz]
    rw [f.sum_sq_norm_inner_left, hv]; norm_num

theorem FF_one_line (e f : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) (v : EuclideanSpace ℂ ι) (hv : ‖v‖ = 1) (c : ℝ)
    (hc : ∀ i j, ‖inner ℂ (f j) (e i)‖ ≤ c) (z : ℂ) (hz : z.re = 1) : ‖FF e f v z‖ ≤ c := by
  have h1 : ‖FF e f v z‖ ≤ ∑ j, ∑ i, ‖inner ℂ v (f j)‖ ^ 2 * c * ‖inner ℂ (e i) v‖ ^ 2 := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun i _ => ?_))
    rw [norm_mul, norm_mul, norm_tw_one _ _ hz, norm_tw_one _ _ hz]
    gcongr
    exact hc i j
  refine h1.trans (le_of_eq ?_)
  simp only [← Finset.mul_sum, ← Finset.sum_mul]
  rw [e.sum_sq_norm_inner_right, f.sum_sq_norm_inner_left, hv]; norm_num

theorem FF_diff (e f : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) (v : EuclideanSpace ℂ ι) : Differentiable ℂ (FF e f v) := by
  unfold FF tw
  fun_prop

theorem FF_bdd (e f : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) (v : EuclideanSpace ℂ ι) :
    BddAbove ((norm ∘ FF e f v) '' Complex.HadamardThreeLines.verticalClosedStrip 0 1) := by
  refine ⟨∑ j, ∑ i, (‖inner ℂ v (f j)‖ * Real.exp |Real.log ‖inner ℂ v (f j)‖|) * ‖inner ℂ (f j) (e i)‖ *
    (‖inner ℂ (e i) v‖ * Real.exp |Real.log ‖inner ℂ (e i) v‖|), ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  have hz' : 0 ≤ z.re ∧ z.re ≤ 1 := hz
  have ht : ∀ a : ℂ, ‖tw a z‖ ≤ ‖a‖ * Real.exp |Real.log ‖a‖| := by
    intro a
    rw [norm_tw]
    gcongr
    calc z.re * Real.log ‖a‖ ≤ z.re * |Real.log ‖a‖| := by
          gcongr
          · exact hz'.1
          · exact le_abs_self _
      _ ≤ 1 * |Real.log ‖a‖| := by gcongr; exact hz'.2
      _ = _ := one_mul _
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => (norm_sum_le _ _).trans
    (Finset.sum_le_sum fun i _ => ?_))
  rw [norm_mul, norm_mul]
  gcongr
  · exact ht _
  · exact ht _

theorem FF_interp (e f : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) (v : EuclideanSpace ℂ ι) (hv : ‖v‖ = 1) (c : ℝ) (hc0 : 0 < c)
    (hc : ∀ i j, ‖inner ℂ (f j) (e i)‖ ≤ c) (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    (FF e f v t).re ≤ Real.exp (t * Real.log c) := by
  have h := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip₀₁' (FF e f v) (z := (t : ℂ))
    (a := 1) (b := c) (by exact ⟨by simpa using h0, by simpa using h1⟩) (FF_diff e f v).diffContOnCl (FF_bdd e f v)
    (fun z hz => FF_zero_line e f v hv z hz) (fun z hz => FF_one_line e f v hv c hc z hz)
  rw [Real.one_rpow, one_mul, Complex.ofReal_re, Real.rpow_def_of_pos hc0, mul_comm] at h
  exact (Complex.re_le_norm _).trans h

theorem FF_deriv (e f : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) (v : EuclideanSpace ℂ ι) :
    HasDerivAt (FF e f v) (∑ j, ∑ i, inner ℂ v (f j) * inner ℂ (f j) (e i) * inner ℂ (e i) v *
      ((Real.log ‖inner ℂ v (f j)‖ : ℝ) + (Real.log ‖inner ℂ (e i) v‖ : ℝ) : ℂ)) 0 := by
  have ht : ∀ a : ℂ, HasDerivAt (tw a) (a * (Real.log ‖a‖ : ℝ)) 0 := by
    intro a
    have h := (((hasDerivAt_id (0 : ℂ)).mul_const ((Real.log ‖a‖ : ℝ) : ℂ)).cexp).const_mul a
    exact h.congr_deriv (by simp)
  have ht0 : ∀ a : ℂ, tw a 0 = a := fun a => by simp [tw]
  unfold FF
  refine HasDerivAt.fun_sum fun j _ => HasDerivAt.fun_sum fun i _ => ?_
  have h := ((ht (inner ℂ v (f j))).mul_const (inner ℂ (f j) (e i))).mul (ht (inner ℂ (e i) v))
  refine h.congr_deriv ?_
  rw [ht0, ht0]; ring

theorem negMulLog_sq (r : ℝ) : Real.negMulLog (r ^ 2) = -2 * (r ^ 2 * Real.log r) := by
  rw [Real.negMulLog, Real.log_pow]; push_cast; ring

theorem FF_deriv_val (e f : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) (v : EuclideanSpace ℂ ι) :
    (∑ j, ∑ i, inner ℂ v (f j) * inner ℂ (f j) (e i) * inner ℂ (e i) v *
      ((Real.log ‖inner ℂ v (f j)‖ : ℝ) + (Real.log ‖inner ℂ (e i) v‖ : ℝ) : ℂ)) =
    ((-(1 / 2) * (H (fun i => ‖inner ℂ (e i) v‖ ^ 2) + H (fun j => ‖inner ℂ (f j) v‖ ^ 2)) : ℝ) : ℂ) := by
  have hsq : ∀ u : EuclideanSpace ℂ ι, inner ℂ v u * inner ℂ u v = ((‖inner ℂ u v‖ ^ 2 : ℝ) : ℂ) := by
    intro u
    rw [← inner_conj_symm v u, Complex.conj_mul']; push_cast; rfl
  have hn : ∀ u : EuclideanSpace ℂ ι, ‖inner ℂ v u‖ = ‖inner ℂ u v‖ := fun u => norm_inner_symm _ _
  have h1 : (∑ j, ∑ i, inner ℂ v (f j) * inner ℂ (f j) (e i) * inner ℂ (e i) v * ((Real.log ‖inner ℂ v (f j)‖ : ℝ) : ℂ))
      = ∑ j, ((‖inner ℂ (f j) v‖ ^ 2 * Real.log ‖inner ℂ (f j) v‖ : ℝ) : ℂ) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    have : ∀ i, inner ℂ v (f j) * inner ℂ (f j) (e i) * inner ℂ (e i) v * ((Real.log ‖inner ℂ v (f j)‖ : ℝ) : ℂ)
        = (inner ℂ v (f j) * ((Real.log ‖inner ℂ v (f j)‖ : ℝ) : ℂ)) * (inner ℂ (f j) (e i) * inner ℂ (e i) v) :=
      fun i => by ring
    rw [Finset.sum_congr rfl fun i _ => this i, ← Finset.mul_sum, e.sum_inner_mul_inner, mul_right_comm, hsq, hn]
    push_cast; rfl
  have h2 : (∑ j, ∑ i, inner ℂ v (f j) * inner ℂ (f j) (e i) * inner ℂ (e i) v * ((Real.log ‖inner ℂ (e i) v‖ : ℝ) : ℂ))
      = ∑ i, ((‖inner ℂ (e i) v‖ ^ 2 * Real.log ‖inner ℂ (e i) v‖ : ℝ) : ℂ) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : ∀ j, inner ℂ v (f j) * inner ℂ (f j) (e i) * inner ℂ (e i) v * ((Real.log ‖inner ℂ (e i) v‖ : ℝ) : ℂ)
        = (inner ℂ v (f j) * inner ℂ (f j) (e i)) * (inner ℂ (e i) v * ((Real.log ‖inner ℂ (e i) v‖ : ℝ) : ℂ)) :=
      fun j => by ring
    rw [Finset.sum_congr rfl fun j _ => this j, ← Finset.sum_mul, f.sum_inner_mul_inner, ← mul_assoc, hsq]
    push_cast; rfl
  simp only [mul_add, Finset.sum_add_distrib]
  rw [h1, h2, ← Complex.ofReal_sum, ← Complex.ofReal_sum, ← Complex.ofReal_add]
  congr 1
  unfold H
  simp only [negMulLog_sq, ← Finset.mul_sum]
  ring

theorem mu_pure (e f : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) (v : EuclideanSpace ℂ ι) (hv : ‖v‖ = 1) (c : ℝ) (hc0 : 0 < c)
    (hc : ∀ i j, ‖inner ℂ (f j) (e i)‖ ≤ c) :
    -2 * Real.log c ≤ H (fun i => ‖inner ℂ (e i) v‖ ^ 2) + H (fun j => ‖inner ℂ (f j) v‖ ^ 2) := by
  set S := H (fun i => ‖inner ℂ (e i) v‖ ^ 2) + H (fun j => ‖inner ℂ (f j) v‖ ^ 2) with hS
  have hF := FF_deriv e f v
  rw [FF_deriv_val, ← hS] at hF
  have hF0 : FF e f v 0 = 1 := by
    have h := FF_eq e f v 0
    have ht0 : ∀ a : ℂ, tw a 0 = a := fun a => by simp [tw]
    have h1 : FF e f v 0 = ∑ j, inner ℂ v (f j) * inner ℂ (f j) v := by
      unfold FF
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [ht0, mul_assoc]
      rw [← Finset.mul_sum, e.sum_inner_mul_inner]
    rw [h1, f.sum_inner_mul_inner, inner_self_eq_norm_sq_to_K, hv]; simp
  have hre : HasDerivAt (fun t : ℝ => (FF e f v (t : ℂ)).re) (-(1 / 2) * S) 0 := by
    have h := HasDerivAt.real_of_complex (e := FF e f v) (z := 0) (by simpa using hF)
    simpa using h
  have hexp : HasDerivAt (fun t : ℝ => Real.exp (t * Real.log c)) (Real.log c) 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).mul_const (Real.log c)).exp
    simpa using h
  have hG := (hexp.sub hre).hasDerivWithinAt (s := Set.Ioi 0)
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)] at hG
  have hpos : 0 ≤ Real.log c - -(1 / 2) * S := by
    refine ge_of_tendsto hG ?_
    have hmem : Set.Ioc (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) := Ioc_mem_nhdsGT one_pos
    filter_upwards [hmem] with t ht
    rw [slope_def_field]
    refine div_nonneg ?_ (by linarith [ht.1])
    have := FF_interp e f v hv c hc0 hc t ht.1.le ht.2
    simp only [Pi.sub_apply, Complex.ofReal_zero, hF0, zero_mul, Real.exp_zero, Complex.one_re]
    linarith
  linarith

/-! ### Mixed states -/

theorem prob_dist (w : ι → ℝ) (ψ e : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) (hw : IsDist w) : IsDist (prob w ψ e) := by
  refine ⟨fun i => Finset.sum_nonneg fun k _ => mul_nonneg (hw.1 k) (by positivity), ?_⟩
  unfold prob
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum]
  rw [← hw.2]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [e.sum_sq_norm_inner_right, ψ.orthonormal.1 k]; norm_num

theorem prob_self (w : ι → ℝ) (ψ : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) : prob w ψ ψ = w := by
  classical
  funext i
  unfold prob
  rw [Finset.sum_eq_single i]
  · rw [inner_self_eq_norm_sq_to_K, ψ.orthonormal.1 i]; simp
  · intro k _ hk
    rw [ψ.orthonormal.2 hk.symm]; simp
  · intro h; exact absurd (Finset.mem_univ i) h

theorem vn_le (w : ι → ℝ) (ψ e : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) (hw : IsDist w) : H w ≤ H (prob w ψ e) := by
  have h : ∀ i, ∑ k, ‖inner ℂ (e i) (ψ k)‖ ^ 2 * Real.negMulLog (w k) ≤ Real.negMulLog (prob w ψ e i) := by
    intro i
    have h1 := Real.concaveOn_negMulLog.le_map_sum (t := Finset.univ) (w := fun k => ‖inner ℂ (e i) (ψ k)‖ ^ 2)
      (p := w) (fun k _ => by positivity)
      (by rw [ψ.sum_sq_norm_inner_left, e.orthonormal.1 i]; norm_num) (fun k _ => hw.1 k)
    simp only [smul_eq_mul] at h1
    refine h1.trans (le_of_eq ?_)
    congr 1
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun i _ => h i)
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [e.sum_sq_norm_inner_right, ψ.orthonormal.1 k]; norm_num

theorem mix_le (w : ι → ℝ) (ψ e : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) (hw : IsDist w) :
    ∑ k, w k * H (fun i => ‖inner ℂ (e i) (ψ k)‖ ^ 2) ≤ H (prob w ψ e) := by
  have h : ∀ i, ∑ k, w k * Real.negMulLog (‖inner ℂ (e i) (ψ k)‖ ^ 2) ≤ Real.negMulLog (prob w ψ e i) := by
    intro i
    have h1 := Real.concaveOn_negMulLog.le_map_sum (t := Finset.univ) (w := w)
      (p := fun k => ‖inner ℂ (e i) (ψ k)‖ ^ 2) (fun k _ => hw.1 k) hw.2
      (fun k _ => by simp only [Set.mem_Ici]; positivity)
    simp only [smul_eq_mul] at h1
    exact h1
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun i _ => h i)
  unfold H
  simp only [Finset.mul_sum]
  exact Finset.sum_comm

theorem mu_mixed (w : ι → ℝ) (ψ e f : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) (c : ℝ) (hw : IsDist w) (hc0 : 0 < c)
    (hc : ∀ i j, ‖inner ℂ (f j) (e i)‖ ≤ c) : -2 * Real.log c ≤ H (prob w ψ e) + H (prob w ψ f) := by
  refine le_trans ?_ (add_le_add (mix_le w ψ e hw) (mix_le w ψ f hw))
  rw [← Finset.sum_add_distrib]
  have h : -2 * Real.log c = ∑ k, w k * (-2 * Real.log c) := by rw [← Finset.sum_mul, hw.2, one_mul]
  rw [h]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (mu_pure e f (ψ k) (ψ.orthonormal.1 k) c hc0 hc) (hw.1 k)

end MU

theorem meanK_le {α ι : Type} [Fintype ι] (U : Machine α) (x : ι → α) (p : ι → ℝ) (hp : IsDist p) (L : ι → ℕ)
    (h : ∀ i, K U (x i) ≤ L i) : meanK U x p ≤ ∑ i, p i * (L i : ℝ) :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (by exact_mod_cast h i) (hp.1 i)

end OMA.P506230

open OMA.P506230

theorem OMA.solution : type_of% @OMA.S_mo_506230.main := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro α ι _ U x p hx hp
    have h := lower U x p hx hp
    refine ⟨h, fun τ n hτ => ?_⟩
    rw [work_eq U x p hp]
    exact mul_le_mul_of_nonneg_left (by linarith) hτ
  · intro ι _ p hp h0
    obtain ⟨U, hU⟩ := upper p hp h0
    refine ⟨U, hU, fun τ n hτ => ?_⟩
    rw [work_eq U id p hp, ← mul_sub]
    exact mul_lt_mul_of_pos_left (by linarith) hτ
  · intro ι _ p L hp hL
    refine ⟨?_, ?_, ?_⟩
    · by_contra h
      have := gibbs p L hp (not_lt.1 h)
      linarith
    · intro α U x hx h
      have h1 := lower U x p hx hp
      have h2 := mul_le_mul_of_nonneg_left (meanK_le U x p hp L h) hl2.le
      linarith
    · intro τ n hτ
      rw [sum_work p hp]
      exact mul_lt_mul_of_pos_left (by linarith) hτ
  · intro ι _ w ψ e f c hw hc0 hc
    have he := prob_dist w ψ e hw
    have hf := prob_dist w ψ f hw
    have hmu := mu_mixed w ψ e f c hw hc0 hc
    have hvn := vn_le w ψ e hw
    refine ⟨he, hvn, by rw [prob_self], hmu, ?_⟩
    intro α β U V x y hx hy
    have h1 := lower U x _ hx he
    have h2 := lower V y _ hy hf
    refine ⟨by linarith, ?_, ?_⟩
    · intro τ n hτ
      rw [work_eq U x _ he, work_eq V y _ hf, ← mul_add]
      exact ⟨mul_le_mul_of_nonneg_left (by linarith) hτ, mul_le_mul_of_nonneg_left (by linarith) hτ⟩
    · rintro L M hLM ⟨hL, hM⟩
      have h3 := mul_le_mul_of_nonneg_left (meanK_le U x _ he L hL) hl2.le
      have h4 := mul_le_mul_of_nonneg_left (meanK_le V y _ hf M hM) hl2.le
      linarith
