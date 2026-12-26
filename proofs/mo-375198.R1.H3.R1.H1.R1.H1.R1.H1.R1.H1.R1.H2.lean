import OMAReductions.R_mo_375198_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_375198_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2

open OMA.R_mo_375198_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1 Set

noncomputable section

private def IsReachSurface {S : Type} [TopologicalSpace S] {N : ℕ}
    (e : S → EuclideanSpace ℝ (Fin N))
    (P J : S → (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)))
    (K r₀ : ℝ) : Prop :=
  0 < K ∧ 0 < r₀ ∧
  Continuous e ∧ Function.Injective e ∧
  Continuous P ∧ Continuous J ∧
  (∀ x : S, ∃ e₁ e₂ : EuclideanSpace ℝ (Fin N),
    ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧ @inner ℝ _ _ e₁ e₂ = 0 ∧
    (∀ v, P x v = @inner ℝ _ _ v e₁ • e₁ + @inner ℝ _ _ v e₂ • e₂) ∧
    (∀ v, J x v = @inner ℝ _ _ v e₁ • e₂ - @inner ℝ _ _ v e₂ • e₁)) ∧
  (∀ x y : S, ‖(e y - e x) - P x (e y - e x)‖ ≤ K * ‖e y - e x‖ ^ 2) ∧
  (∀ x y : S, ‖P y - P x‖ ≤ K * ‖e y - e x‖) ∧
  (∀ x y : S, ‖J y - J x‖ ≤ K * ‖e y - e x‖) ∧
  (∀ x : S, ∀ w : EuclideanSpace ℝ (Fin N), P x w = w → ‖w‖ < r₀ →
    ∃ y : S, ‖e y - e x‖ < 2 * r₀ ∧ P x (e y - e x) = w)

lemma exists_max_separated_net
    {S : Type} [TopologicalSpace S] [CompactSpace S] [Nonempty S]
    {N : ℕ} {e : S → EuclideanSpace ℝ (Fin N)} (he : Continuous e)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (k : ℕ) (V : Fin k → S),
      0 < k ∧
      (∀ x : S, ∃ i : Fin k, ‖e x - e (V i)‖ < ε) ∧
      (∀ i j : Fin k, i ≠ j → ε / 2 ≤ ‖e (V i) - e (V j)‖) := by
  classical
  have hcov : (univ : Set S) ⊆ ⋃ x : S, {y : S | ‖e y - e x‖ < ε / 4} := by
    intro x _
    refine mem_iUnion.mpr ⟨x, ?_⟩
    simp [hε]
  have hopen : ∀ x : S, IsOpen {y : S | ‖e y - e x‖ < ε / 4} := fun x =>
    isOpen_lt ((he.sub continuous_const).norm) continuous_const
  obtain ⟨C, hC⟩ := isCompact_univ.elim_finite_subcover _ hopen hcov
  have hcard_le : ∀ A : Finset S,
      (∀ x ∈ A, ∀ y ∈ A, x ≠ y → ε / 2 ≤ ‖e x - e y‖) → A.card ≤ C.card := by
    intro A hsep
    have hchoose : ∀ x : S, ∃ c ∈ C, ‖e x - e c‖ < ε / 4 := by
      intro x
      have hx := hC (mem_univ x)
      simpa using hx
    let f : S → S := fun x => Classical.choose (hchoose x)
    have hf_mem : ∀ x, f x ∈ C := fun x => (Classical.choose_spec (hchoose x)).1
    have hf_dist : ∀ x, ‖e x - e (f x)‖ < ε / 4 := fun x => (Classical.choose_spec (hchoose x)).2
    refine Finset.card_le_card_of_injOn f (fun x _ => hf_mem x) ?_
    intro x hx y hy hxy
    by_contra hne
    have h1 := hsep x hx y hy hne
    have h2 : ‖e x - e y‖ ≤ ‖e x - e (f x)‖ + ‖e y - e (f y)‖ := by
      have hsub : e x - e y = (e x - e (f x)) - (e y - e (f y)) := by rw [hxy]; abel
      rw [hsub]
      exact norm_sub_le _ _
    linarith [hf_dist x, hf_dist y]
  let P : ℕ → Prop := fun n =>
    ∃ A : Finset S, A.card = n ∧ ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ε / 2 ≤ ‖e x - e y‖
  let k : ℕ := Nat.findGreatest P C.card
  have hP0 : P 0 := ⟨∅, rfl, by simp⟩
  have hPk : P k := Nat.findGreatest_spec (Nat.zero_le C.card) hP0
  obtain ⟨A, hAcard, hAsep⟩ := hPk
  have hmax : ∀ B : Finset S,
      (∀ x ∈ B, ∀ y ∈ B, x ≠ y → ε / 2 ≤ ‖e x - e y‖) → B.card ≤ k := by
    intro B hBsep
    exact Nat.le_findGreatest (hcard_le B hBsep) ⟨B, rfl, hBsep⟩
  have hk_pos : 0 < k := by
    obtain ⟨x₀⟩ := ‹Nonempty S›
    have h1 : ({x₀} : Finset S).card ≤ k := hmax {x₀} (by simp)
    simp only [Finset.card_singleton] at h1
    omega
  let eqv := A.equivFin.trans (finCongr hAcard)
  let V : Fin k → S := fun i => (eqv.symm i).1
  refine ⟨k, V, hk_pos, ?_, ?_⟩
  · intro x
    by_contra hfar
    push Not at hfar
    have hx_not : x ∉ A := by
      intro hxA
      have h := hfar (eqv ⟨x, hxA⟩)
      have hv : V (eqv ⟨x, hxA⟩) = x := by simp [V]
      rw [hv, sub_self, norm_zero] at h
      linarith
    have hsep_ins : ∀ y ∈ insert x A, ∀ z ∈ insert x A, y ≠ z → ε / 2 ≤ ‖e y - e z‖ := by
      intro y hy z hz hyz
      rcases Finset.mem_insert.mp hy with rfl | hyA
      · rcases Finset.mem_insert.mp hz with rfl | hzA
        · exact (hyz rfl).elim
        · have h := hfar (eqv ⟨z, hzA⟩)
          have hv : V (eqv ⟨z, hzA⟩) = z := by simp [V]
          rw [hv] at h
          linarith
      · rcases Finset.mem_insert.mp hz with rfl | hzA
        · have h := hfar (eqv ⟨y, hyA⟩)
          have hv : V (eqv ⟨y, hyA⟩) = y := by simp [V]
          rw [hv] at h
          rw [norm_sub_rev]
          linarith
        · exact hAsep y hyA z hzA hyz
    have hcard_ins : (insert x A).card ≤ k := hmax (insert x A) hsep_ins
    rw [Finset.card_insert_of_notMem hx_not, hAcard] at hcard_ins
    omega
  · intro i j hij
    have hne : V i ≠ V j := by
      intro heq
      apply hij
      apply eqv.symm.injective
      exact Subtype.ext heq
    exact hAsep (V i) (eqv.symm i).2 (V j) (eqv.symm j).2 hne

private lemma norm_sq_diff_eq {N : ℕ} (a b c d : EuclideanSpace ℝ (Fin N)) :
    (‖a - c‖ ^ 2 - ‖a - d‖ ^ 2) - (‖b - c‖ ^ 2 - ‖b - d‖ ^ 2) =
      2 * @inner ℝ _ _ (a - b) (d - c) := by
  rw [norm_sub_sq_real, norm_sub_sq_real, norm_sub_sq_real, norm_sub_sq_real]
  rw [inner_sub_left, inner_sub_right, inner_sub_right]
  ring

private def binIdx (r : ℝ) (Ng : ℕ) (hNg : 0 < Ng) (hr : 0 < r) (c : ℝ) : Fin Ng :=
  if h : 0 ≤ c ∧ c < 2 * r then
    ⟨Nat.floor (c / (2 * r) * (Ng : ℝ)), by
      have h2r : 0 < 2 * r := by linarith
      have hNg_r : (0 : ℝ) < Ng := by exact_mod_cast hNg
      have hq : c / (2 * r) < 1 := (div_lt_one h2r).mpr h.2
      have hlt : c / (2 * r) * (Ng : ℝ) < (Ng : ℝ) := by nlinarith
      exact (Nat.floor_lt (mul_nonneg (div_nonneg h.1 h2r.le) hNg_r.le)).mpr hlt⟩
  else ⟨0, hNg⟩

private lemma binIdx_close {r : ℝ} {Ng : ℕ} (hNg : 0 < Ng) (hr : 0 < r)
    {c₁ c₂ : ℝ} (h10 : 0 ≤ c₁) (h12 : c₁ < 2 * r) (h20 : 0 ≤ c₂) (h22 : c₂ < 2 * r)
    (hbeq : binIdx r Ng hNg hr c₁ = binIdx r Ng hNg hr c₂) :
    |c₁ - c₂| ≤ 2 * r / (Ng : ℝ) := by
  have h2r : 0 < 2 * r := by linarith
  have hNg_r : (0 : ℝ) < Ng := by exact_mod_cast hNg
  have heq : Nat.floor (c₁ / (2 * r) * (Ng : ℝ)) = Nat.floor (c₂ / (2 * r) * (Ng : ℝ)) := by
    have h1 : (binIdx r Ng hNg hr c₁).val = Nat.floor (c₁ / (2 * r) * (Ng : ℝ)) := by
      unfold binIdx; rw [dif_pos ⟨h10, h12⟩]
    have h2 : (binIdx r Ng hNg hr c₂).val = Nat.floor (c₂ / (2 * r) * (Ng : ℝ)) := by
      unfold binIdx; rw [dif_pos ⟨h20, h22⟩]
    rw [← h1, ← h2, hbeq]
  set n := Nat.floor (c₁ / (2 * r) * (Ng : ℝ))
  have hn1_lo : (n : ℝ) ≤ c₁ / (2 * r) * (Ng : ℝ) :=
    Nat.floor_le (mul_nonneg (div_nonneg h10 h2r.le) hNg_r.le)
  have hn1_hi : c₁ / (2 * r) * (Ng : ℝ) < (n : ℝ) + 1 := Nat.lt_floor_add_one _
  have hn2_lo : (n : ℝ) ≤ c₂ / (2 * r) * (Ng : ℝ) := by
    rw [heq]; exact Nat.floor_le (mul_nonneg (div_nonneg h20 h2r.le) hNg_r.le)
  have hn2_hi : c₂ / (2 * r) * (Ng : ℝ) < (n : ℝ) + 1 := by rw [heq]; exact Nat.lt_floor_add_one _
  have hdiff : |(c₁ - c₂) / (2 * r) * (Ng : ℝ)| ≤ 1 := by
    rw [abs_le]
    have hsub : (c₁ - c₂) / (2 * r) * (Ng : ℝ) =
        c₁ / (2 * r) * (Ng : ℝ) - c₂ / (2 * r) * (Ng : ℝ) := by ring
    rw [hsub]
    exact ⟨by linarith, by linarith⟩
  have hscale : |(c₁ - c₂) / (2 * r) * (Ng : ℝ)| = |c₁ - c₂| * ((Ng : ℝ) / (2 * r)) := by
    rw [abs_mul, abs_div, abs_of_pos h2r, abs_of_pos hNg_r]; ring
  rw [hscale] at hdiff
  have hinv : (0 : ℝ) < 2 * r / (Ng : ℝ) := div_pos h2r hNg_r
  have hmul := mul_le_mul_of_nonneg_right hdiff hinv.le
  have hcancel : |c₁ - c₂| * ((Ng : ℝ) / (2 * r)) * (2 * r / (Ng : ℝ)) = |c₁ - c₂| := by
    field_simp [hNg_r.ne', hr.ne']
  linarith

open scoped Classical in
private lemma bad_quad_card_le
    {S : Type} {N k M Ng : ℕ}
    (hM : 0 < M) (hNg : 0 < Ng)
    {e : S → EuclideanSpace ℝ (Fin N)}
    {P : S → (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))}
    {V : Fin k → S} {r δ Dmax : ℝ}
    (hr : 0 < r) (hδ : 0 < δ)
    (hstep : 16 * r * Dmax / (Ng : ℝ) < δ / (M : ℝ))
    (hV_le : ∀ i j : Fin k, ‖e (V i) - e (V j)‖ ≤ Dmax)
    (hframe : ∀ x : S, ∃ e₁ e₂ : EuclideanSpace ℝ (Fin N),
      ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧
      (∀ v, P x v = @inner ℝ _ _ v e₁ • e₁ + @inner ℝ _ _ v e₂ • e₂))
    (hloc_lip : ∀ x y₁ y₂ : S, ‖e y₁ - e x‖ < r → ‖e y₂ - e x‖ < r →
      ‖e y₂ - e y₁‖ ≤ 2 * ‖P x (e y₂ - e y₁)‖)
    {F : Finset S} (hF_cov : ∀ y : S, ∃ x ∈ F, ‖e y - e x‖ < r)
    (i₀ i₁ i₂ i₃ : Fin k)
    (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h03 : i₀ ≠ i₃)
    (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h23 : i₂ ≠ i₃) :
    let gridW : (Fin k → Fin M) → Fin k → ℝ :=
      fun a i => -(δ / 2) + ((a i).val : ℝ) * (δ / (M : ℝ))
    (Finset.univ.filter fun a : Fin k → Fin M =>
      ∃ x : S,
        ‖e x - e (V i₀)‖ ^ 2 + gridW a i₀ = ‖e x - e (V i₁)‖ ^ 2 + gridW a i₁ ∧
        ‖e x - e (V i₀)‖ ^ 2 + gridW a i₀ = ‖e x - e (V i₂)‖ ^ 2 + gridW a i₂ ∧
        ‖e x - e (V i₀)‖ ^ 2 + gridW a i₀ = ‖e x - e (V i₃)‖ ^ 2 + gridW a i₃).card ≤
      F.card * Ng ^ 2 * M ^ (k - 3) := by
  classical
  intro gridW
  set bad := Finset.univ.filter fun a : Fin k → Fin M =>
    ∃ x : S,
      ‖e x - e (V i₀)‖ ^ 2 + gridW a i₀ = ‖e x - e (V i₁)‖ ^ 2 + gridW a i₁ ∧
      ‖e x - e (V i₀)‖ ^ 2 + gridW a i₀ = ‖e x - e (V i₂)‖ ^ 2 + gridW a i₂ ∧
      ‖e x - e (V i₀)‖ ^ 2 + gridW a i₀ = ‖e x - e (V i₃)‖ ^ 2 + gridW a i₃
  let Srem : Finset (Fin k) := Finset.univ \ {i₁, i₂, i₃}
  have hSrem_card : Srem.card = k - 3 := by
    have hsub : ({i₁, i₂, i₃} : Finset (Fin k)) ⊆ Finset.univ := Finset.subset_univ _
    have h3 : ({i₁, i₂, i₃} : Finset (Fin k)).card = 3 := by simp [h12, h13, h23]
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_univ, Fintype.card_fin, h3]
  let e1 (x : S) := Classical.choose (hframe x)
  let e2 (x : S) := Classical.choose (Classical.choose_spec (hframe x))
  have hf_spec : ∀ x : S, ‖e1 x‖ = 1 ∧ ‖e2 x‖ = 1 ∧
      (∀ v, P x v = @inner ℝ _ _ v (e1 x) • e1 x + @inner ℝ _ _ v (e2 x) • e2 x) :=
    fun x => Classical.choose_spec (Classical.choose_spec (hframe x))
  let pickY (a : Fin k → Fin M) : S :=
    if h : ∃ x : S,
        ‖e x - e (V i₀)‖ ^ 2 + gridW a i₀ = ‖e x - e (V i₁)‖ ^ 2 + gridW a i₁ ∧
        ‖e x - e (V i₀)‖ ^ 2 + gridW a i₀ = ‖e x - e (V i₂)‖ ^ 2 + gridW a i₂ ∧
        ‖e x - e (V i₀)‖ ^ 2 + gridW a i₀ = ‖e x - e (V i₃)‖ ^ 2 + gridW a i₃
    then Classical.choose h else V i₀
  let pickC (y : S) : {x : S // x ∈ F} :=
    ⟨Classical.choose (hF_cov y), (Classical.choose_spec (hF_cov y)).1⟩
  let encode (a : Fin k → Fin M) :
      {x : S // x ∈ F} × Fin Ng × Fin Ng × (Srem → Fin M) :=
    let y := pickY a
    let xc := pickC y
    (xc,
     binIdx r Ng hNg hr (@inner ℝ _ _ (e y - e xc.1) (e1 xc.1) + r),
     binIdx r Ng hNg hr (@inner ℝ _ _ (e y - e xc.1) (e2 xc.1) + r),
     fun i => a i.1)
  have hinj : Set.InjOn encode (bad : Set (Fin k → Fin M)) := by
    intro a ha b hb hab
    have ha_ex := (Finset.mem_filter.mp ha).2
    have hb_ex := (Finset.mem_filter.mp hb).2
    have hya_eq :
        ‖e (pickY a) - e (V i₀)‖ ^ 2 + gridW a i₀ = ‖e (pickY a) - e (V i₁)‖ ^ 2 + gridW a i₁ ∧
        ‖e (pickY a) - e (V i₀)‖ ^ 2 + gridW a i₀ = ‖e (pickY a) - e (V i₂)‖ ^ 2 + gridW a i₂ ∧
        ‖e (pickY a) - e (V i₀)‖ ^ 2 + gridW a i₀ = ‖e (pickY a) - e (V i₃)‖ ^ 2 + gridW a i₃ := by
      dsimp [pickY]; rw [dif_pos ha_ex]; exact Classical.choose_spec ha_ex
    have hyb_eq :
        ‖e (pickY b) - e (V i₀)‖ ^ 2 + gridW b i₀ = ‖e (pickY b) - e (V i₁)‖ ^ 2 + gridW b i₁ ∧
        ‖e (pickY b) - e (V i₀)‖ ^ 2 + gridW b i₀ = ‖e (pickY b) - e (V i₂)‖ ^ 2 + gridW b i₂ ∧
        ‖e (pickY b) - e (V i₀)‖ ^ 2 + gridW b i₀ = ‖e (pickY b) - e (V i₃)‖ ^ 2 + gridW b i₃ := by
      dsimp [pickY]; rw [dif_pos hb_ex]; exact Classical.choose_spec hb_ex
    set ya := pickY a
    set yb := pickY b
    set xa := (pickC ya).1
    set xb := (pickC yb).1
    have hxa_dist : ‖e ya - e xa‖ < r := (Classical.choose_spec (hF_cov ya)).2
    have hxb_dist : ‖e yb - e xb‖ < r := (Classical.choose_spec (hF_cov yb)).2
    have hx_eq : xa = xb := congrArg (fun z => z.1.1) hab
    have hb1_eq : binIdx r Ng hNg hr (@inner ℝ _ _ (e ya - e xa) (e1 xa) + r) =
        binIdx r Ng hNg hr (@inner ℝ _ _ (e yb - e xb) (e1 xb) + r) :=
      congrArg (fun z => z.2.1) hab
    have hb2_eq : binIdx r Ng hNg hr (@inner ℝ _ _ (e ya - e xa) (e2 xa) + r) =
        binIdx r Ng hNg hr (@inner ℝ _ _ (e yb - e xb) (e2 xb) + r) :=
      congrArg (fun z => z.2.2.1) hab
    have hrem_eq : ∀ i : Srem, a i.1 = b i.1 := fun i =>
      congrFun (congrArg (fun z => z.2.2.2) hab) i
    rw [← hx_eq] at hxb_dist hb1_eq hb2_eq
    have hf := hf_spec xa
    have hinner_lt : ∀ (y : S) (u : EuclideanSpace ℝ (Fin N)),
        ‖e y - e xa‖ < r → ‖u‖ = 1 →
        0 ≤ @inner ℝ _ _ (e y - e xa) u + r ∧ @inner ℝ _ _ (e y - e xa) u + r < 2 * r := by
      intro y u hy hu
      have hcs := abs_real_inner_le_norm (e y - e xa) u
      rw [hu, mul_one, abs_le] at hcs
      exact ⟨by linarith, by linarith⟩
    have hc1a := hinner_lt ya (e1 xa) hxa_dist hf.1
    have hc1b := hinner_lt yb (e1 xa) hxb_dist hf.1
    have hc2a := hinner_lt ya (e2 xa) hxa_dist hf.2.1
    have hc2b := hinner_lt yb (e2 xa) hxb_dist hf.2.1
    have hd1 : |@inner ℝ _ _ (e ya - e yb) (e1 xa)| ≤ 2 * r / (Ng : ℝ) := by
      have hsub : @inner ℝ _ _ (e ya - e yb) (e1 xa) =
          (@inner ℝ _ _ (e ya - e xa) (e1 xa) + r) - (@inner ℝ _ _ (e yb - e xa) (e1 xa) + r) := by
        have : e ya - e yb = (e ya - e xa) - (e yb - e xa) := by abel
        rw [this, inner_sub_left]; ring
      rw [hsub]
      exact binIdx_close hNg hr hc1a.1 hc1a.2 hc1b.1 hc1b.2 hb1_eq
    have hd2 : |@inner ℝ _ _ (e ya - e yb) (e2 xa)| ≤ 2 * r / (Ng : ℝ) := by
      have hsub : @inner ℝ _ _ (e ya - e yb) (e2 xa) =
          (@inner ℝ _ _ (e ya - e xa) (e2 xa) + r) - (@inner ℝ _ _ (e yb - e xa) (e2 xa) + r) := by
        have : e ya - e yb = (e ya - e xa) - (e yb - e xa) := by abel
        rw [this, inner_sub_left]; ring
      rw [hsub]
      exact binIdx_close hNg hr hc2a.1 hc2a.2 hc2b.1 hc2b.2 hb2_eq
    have hPdist : ‖P xa (e yb - e ya)‖ ≤ 4 * r / (Ng : ℝ) := by
      rw [hf.2.2]
      calc ‖@inner ℝ _ _ (e yb - e ya) (e1 xa) • e1 xa +
            @inner ℝ _ _ (e yb - e ya) (e2 xa) • e2 xa‖
          ≤ ‖@inner ℝ _ _ (e yb - e ya) (e1 xa) • e1 xa‖ +
            ‖@inner ℝ _ _ (e yb - e ya) (e2 xa) • e2 xa‖ := norm_add_le _ _
        _ = |@inner ℝ _ _ (e yb - e ya) (e1 xa)| * ‖e1 xa‖ +
            |@inner ℝ _ _ (e yb - e ya) (e2 xa)| * ‖e2 xa‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        _ = |@inner ℝ _ _ (e ya - e yb) (e1 xa)| + |@inner ℝ _ _ (e ya - e yb) (e2 xa)| := by
            rw [hf.1, hf.2.1, mul_one, mul_one]
            have s1 : e yb - e ya = -(e ya - e yb) := by abel
            rw [s1, inner_neg_left, inner_neg_left, abs_neg, abs_neg]
        _ ≤ 2 * r / (Ng : ℝ) + 2 * r / (Ng : ℝ) := add_le_add hd1 hd2
        _ = 4 * r / (Ng : ℝ) := by ring
    have hed : ‖e ya - e yb‖ ≤ 8 * r / (Ng : ℝ) := by
      rw [norm_sub_rev]
      calc ‖e yb - e ya‖ ≤ 2 * ‖P xa (e yb - e ya)‖ := hloc_lip xa ya yb hxa_dist hxb_dist
        _ ≤ 2 * (4 * r / (Ng : ℝ)) := by linarith
        _ = 8 * r / (Ng : ℝ) := by ring
    have hi0_mem : i₀ ∈ Srem := by
      simp only [Srem, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
        Finset.mem_singleton, true_and, not_or]
      exact ⟨h01, h02, h03⟩
    have ha0 : a i₀ = b i₀ := hrem_eq ⟨i₀, hi0_mem⟩
    have hcoord_eq : ∀ (j : Fin k),
        ‖e ya - e (V i₀)‖ ^ 2 + gridW a i₀ = ‖e ya - e (V j)‖ ^ 2 + gridW a j →
        ‖e yb - e (V i₀)‖ ^ 2 + gridW b i₀ = ‖e yb - e (V j)‖ ^ 2 + gridW b j →
        a j = b j := by
      intro j hjeqa hjeqb
      have hw0 : gridW a i₀ = gridW b i₀ := by simp [gridW, ha0]
      have hdiff : gridW a j - gridW b j =
          (‖e ya - e (V i₀)‖ ^ 2 - ‖e ya - e (V j)‖ ^ 2) -
          (‖e yb - e (V i₀)‖ ^ 2 - ‖e yb - e (V j)‖ ^ 2) := by linarith
      rw [norm_sq_diff_eq] at hdiff
      have habs : |gridW a j - gridW b j| < δ / (M : ℝ) := by
        rw [hdiff, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        calc 2 * |@inner ℝ _ _ (e ya - e yb) (e (V j) - e (V i₀))|
            ≤ 2 * (‖e ya - e yb‖ * ‖e (V j) - e (V i₀)‖) :=
              mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by norm_num)
          _ ≤ 2 * ((8 * r / (Ng : ℝ)) * Dmax) := by
              gcongr
              exact hV_le j i₀
          _ = 16 * r * Dmax / (Ng : ℝ) := by ring
          _ < δ / (M : ℝ) := hstep
      have hgrid_sub : gridW a j - gridW b j =
          (((a j).val : ℝ) - ((b j).val : ℝ)) * (δ / (M : ℝ)) := by
        dsimp [gridW]; ring
      have hpos : 0 < δ / (M : ℝ) := div_pos hδ (by exact_mod_cast hM)
      rw [hgrid_sub, abs_mul, abs_of_pos hpos] at habs
      have hlt1 : |((a j).val : ℝ) - ((b j).val : ℝ)| < 1 :=
        lt_of_mul_lt_mul_right (by rwa [one_mul]) hpos.le
      have hlt1_int : |((a j).val : ℤ) - ((b j).val : ℤ)| < 1 := by exact_mod_cast hlt1
      rw [abs_lt] at hlt1_int
      apply Fin.ext
      omega
    funext i
    by_cases hi1 : i = i₁
    · rw [hi1]; exact hcoord_eq i₁ hya_eq.1 hyb_eq.1
    · by_cases hi2 : i = i₂
      · rw [hi2]; exact hcoord_eq i₂ hya_eq.2.1 hyb_eq.2.1
      · by_cases hi3 : i = i₃
        · rw [hi3]; exact hcoord_eq i₃ hya_eq.2.2 hyb_eq.2.2
        · have hi_mem : i ∈ Srem := by
            simp only [Srem, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
              Finset.mem_singleton, true_and, not_or]
            exact ⟨hi1, hi2, hi3⟩
          exact hrem_eq ⟨i, hi_mem⟩
  let cod : Finset ({x : S // x ∈ F} × Fin Ng × Fin Ng × (Srem → Fin M)) :=
    F.attach ×ˢ (Finset.univ ×ˢ (Finset.univ ×ˢ Finset.univ))
  have hmaps : ∀ a ∈ bad, encode a ∈ cod := fun a _ => by
    simp only [cod, Finset.mem_product, Finset.mem_attach, Finset.mem_univ, and_self]
  have hcard : bad.card ≤ cod.card := Finset.card_le_card_of_injOn encode hmaps hinj
  have hcod : cod.card = F.card * Ng ^ 2 * M ^ (k - 3) := by
    simp only [cod, Finset.card_product, Finset.card_attach, Finset.card_univ,
      Fintype.card_fin, Fintype.card_fun, Fintype.card_coe, hSrem_card]
    ring
  exact hcod ▸ hcard

lemma exists_generic_weights
    {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
    {N : ℕ} {e : S → EuclideanSpace ℝ (Fin N)}
    {P J : S → (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))}
    {K r₀ : ℝ} (hReach : IsReachSurface e P J K r₀)
    {k : ℕ} (V : Fin k → S) {δ : ℝ} (hδ : 0 < δ) :
    ∃ w : Fin k → ℝ,
      (∀ i : Fin k, |w i| < δ) ∧
      (∀ x : S, ∀ i₀ i₁ i₂ i₃ : Fin k,
        i₀ ≠ i₁ → i₀ ≠ i₂ → i₀ ≠ i₃ → i₁ ≠ i₂ → i₁ ≠ i₃ → i₂ ≠ i₃ →
        ¬ (‖e x - e (V i₀)‖ ^ 2 + w i₀ = ‖e x - e (V i₁)‖ ^ 2 + w i₁ ∧
           ‖e x - e (V i₀)‖ ^ 2 + w i₀ = ‖e x - e (V i₂)‖ ^ 2 + w i₂ ∧
           ‖e x - e (V i₀)‖ ^ 2 + w i₀ = ‖e x - e (V i₃)‖ ^ 2 + w i₃)) := by
  classical
  rcases hReach with ⟨hK, hr0, he_cont, _, _, _, hframe, hquad, hPlip, _, _⟩
  by_cases hk4 : k < 4
  · refine ⟨fun _ => 0, fun _ => by simpa using hδ, ?_⟩
    intro x i₀ i₁ i₂ i₃ h01 h02 h03 h12 h13 h23 _
    have h4 : ({i₀, i₁, i₂, i₃} : Finset (Fin k)).card = 4 := by
      simp [h01, h02, h03, h12, h13, h23]
    have hle : ({i₀, i₁, i₂, i₃} : Finset (Fin k)).card ≤ Fintype.card (Fin k) :=
      Finset.card_le_univ _
    simp only [Fintype.card_fin] at hle
    omega
  push Not at hk4
  let r : ℝ := min (r₀ / 4) (1 / (20 * K))
  have hr_pos : 0 < r := lt_min (by positivity) (by positivity)
  have hKr : 3 * K * r ≤ 1 / 2 := by
    have hr1 : r ≤ 1 / (20 * K) := min_le_right _ _
    have : 20 * K * r ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hr1 (by positivity : (0 : ℝ) ≤ 20 * K)
      rwa [mul_one_div_cancel (by positivity : 20 * K ≠ 0)] at this
    linarith
  have hcov : (univ : Set S) ⊆ ⋃ x : S, {y : S | ‖e y - e x‖ < r} := by
    intro x _; exact mem_iUnion.mpr ⟨x, by simp [hr_pos]⟩
  have hopen : ∀ x : S, IsOpen {y : S | ‖e y - e x‖ < r} := fun x =>
    isOpen_lt ((he_cont.sub continuous_const).norm) continuous_const
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover _ hopen hcov
  have hF_cov : ∀ y : S, ∃ x ∈ F, ‖e y - e x‖ < r := by
    intro y; simpa using hF (mem_univ y)
  have hloc_lip : ∀ x y₁ y₂ : S, ‖e y₁ - e x‖ < r → ‖e y₂ - e x‖ < r →
      ‖e y₂ - e y₁‖ ≤ 2 * ‖P x (e y₂ - e y₁)‖ := by
    intro x y₁ y₂ h1 h2
    set d := e y₂ - e y₁
    have hd_lt : ‖d‖ < 2 * r := by
      have hsub : e y₂ - e y₁ = (e y₂ - e x) - (e y₁ - e x) := by abel
      calc ‖d‖ = ‖(e y₂ - e x) - (e y₁ - e x)‖ := by rw [← hsub]
        _ ≤ ‖e y₂ - e x‖ + ‖e y₁ - e x‖ := norm_sub_le _ _
        _ < r + r := add_lt_add h2 h1
        _ = 2 * r := by ring
    have hnorm_diff : ‖d - P x d‖ ≤ (1 / 2) * ‖d‖ := by
      have hsplit : d - P x d = (d - P y₁ d) + (P y₁ - P x) d := by simp
      rw [hsplit]
      calc ‖(d - P y₁ d) + (P y₁ - P x) d‖
          ≤ ‖d - P y₁ d‖ + ‖(P y₁ - P x) d‖ := norm_add_le _ _
        _ ≤ K * ‖d‖ ^ 2 + ‖P y₁ - P x‖ * ‖d‖ :=
            add_le_add (hquad y₁ y₂) (ContinuousLinearMap.le_opNorm _ _)
        _ ≤ K * (2 * r * ‖d‖) + (K * ‖e y₁ - e x‖) * ‖d‖ := by
            refine add_le_add ?_ ?_
            · have : ‖d‖ ^ 2 ≤ 2 * r * ‖d‖ := by nlinarith [norm_nonneg d]
              exact mul_le_mul_of_nonneg_left this hK.le
            · exact mul_le_mul_of_nonneg_right (hPlip x y₁) (norm_nonneg d)
        _ ≤ K * (2 * r * ‖d‖) + (K * r) * ‖d‖ := by gcongr
        _ = (3 * K * r) * ‖d‖ := by ring
        _ ≤ (1 / 2) * ‖d‖ := mul_le_mul_of_nonneg_right hKr (norm_nonneg d)
    have htri : ‖d‖ ≤ ‖P x d‖ + ‖d - P x d‖ := by
      have : d = P x d + (d - P x d) := by abel
      conv_lhs => rw [this]
      exact norm_add_le _ _
    linarith
  let Dmax : ℝ := (∑ i : Fin k, ∑ j : Fin k, ‖e (V i) - e (V j)‖) + 1
  have hDmax_pos : 0 < Dmax := by
    have hnn : (0 : ℝ) ≤ ∑ i : Fin k, ∑ j : Fin k, ‖e (V i) - e (V j)‖ :=
      Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _))
    dsimp [Dmax]; linarith
  have hV_le_Dmax : ∀ i j : Fin k, ‖e (V i) - e (V j)‖ ≤ Dmax := by
    intro i j
    have h1 : ‖e (V i) - e (V j)‖ ≤ ∑ j' : Fin k, ‖e (V i) - e (V j')‖ :=
      Finset.single_le_sum (f := fun j' => ‖e (V i) - e (V j')‖)
        (fun j' _ => norm_nonneg _) (Finset.mem_univ j)
    have h2 : ∑ j' : Fin k, ‖e (V i) - e (V j')‖ ≤
        ∑ i' : Fin k, ∑ j' : Fin k, ‖e (V i') - e (V j')‖ :=
      Finset.single_le_sum (f := fun i' => ∑ j' : Fin k, ‖e (V i') - e (V j')‖)
        (fun i' _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _)) (Finset.mem_univ i)
    dsimp [Dmax]; linarith
  obtain ⟨A, hA_gt⟩ := exists_nat_gt (16 * r * Dmax / δ)
  have hA_pos : 0 < A := by
    have hpos : 0 < 16 * r * Dmax / δ := by positivity
    exact_mod_cast lt_trans hpos hA_gt
  let M : ℕ := k ^ 4 * F.card * A ^ 2 + 1
  have hM_pos : 0 < M := Nat.succ_pos _
  let Ng : ℕ := A * M
  have hNg_pos : 0 < Ng := Nat.mul_pos hA_pos hM_pos
  have hstep_bound : 16 * r * Dmax / (Ng : ℝ) < δ / (M : ℝ) := by
    have hM_r : (0 : ℝ) < M := by exact_mod_cast hM_pos
    have hA_r : (0 : ℝ) < A := by exact_mod_cast hA_pos
    have hNg_r : (Ng : ℝ) = (A : ℝ) * (M : ℝ) := by exact_mod_cast rfl
    rw [hNg_r, div_lt_div_iff₀ (by positivity) hM_r]
    have h1 : 16 * r * Dmax < (A : ℝ) * δ := (div_lt_iff₀ hδ).mp hA_gt
    nlinarith
  let gridW : (Fin k → Fin M) → Fin k → ℝ :=
    fun a i => -(δ / 2) + ((a i).val : ℝ) * (δ / (M : ℝ))
  have hgridW_bound : ∀ a : Fin k → Fin M, ∀ i : Fin k, |gridW a i| < δ := by
    intro a i
    have hM_r : (0 : ℝ) < M := by exact_mod_cast hM_pos
    have hlt : ((a i).val : ℝ) < (M : ℝ) := by exact_mod_cast (a i).isLt
    have hprod_nn : 0 ≤ ((a i).val : ℝ) * (δ / (M : ℝ)) := by positivity
    have hprod_lt : ((a i).val : ℝ) * (δ / (M : ℝ)) < δ := by
      have : ((a i).val : ℝ) * (δ / (M : ℝ)) < (M : ℝ) * (δ / (M : ℝ)) :=
        mul_lt_mul_of_pos_right hlt (div_pos hδ hM_r)
      rwa [mul_div_cancel₀ _ hM_r.ne'] at this
    rw [abs_lt]; dsimp [gridW]; exact ⟨by linarith, by linarith⟩
  let Tup4 := Fin k × Fin k × Fin k × Fin k
  let badSet (t : Tup4) : Finset (Fin k → Fin M) :=
    if t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2.1 ∧ t.1 ≠ t.2.2.2 ∧
       t.2.1 ≠ t.2.2.1 ∧ t.2.1 ≠ t.2.2.2 ∧ t.2.2.1 ≠ t.2.2.2 then
      Finset.univ.filter fun a => ∃ x : S,
        ‖e x - e (V t.1)‖ ^ 2 + gridW a t.1 = ‖e x - e (V t.2.1)‖ ^ 2 + gridW a t.2.1 ∧
        ‖e x - e (V t.1)‖ ^ 2 + gridW a t.1 = ‖e x - e (V t.2.2.1)‖ ^ 2 + gridW a t.2.2.1 ∧
        ‖e x - e (V t.1)‖ ^ 2 + gridW a t.1 = ‖e x - e (V t.2.2.2)‖ ^ 2 + gridW a t.2.2.2
    else ∅
  have hframe' : ∀ x : S, ∃ e₁ e₂ : EuclideanSpace ℝ (Fin N),
      ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧
      (∀ v, P x v = @inner ℝ _ _ v e₁ • e₁ + @inner ℝ _ _ v e₂ • e₂) := by
    intro x
    obtain ⟨e₁, e₂, h1, h2, _, hP, _⟩ := hframe x
    exact ⟨e₁, e₂, h1, h2, hP⟩
  have hbad_card : ∀ t : Tup4, (badSet t).card ≤ F.card * Ng ^ 2 * M ^ (k - 3) := by
    intro t
    dsimp only [badSet]
    split_ifs with hdist
    · exact bad_quad_card_le hM_pos hNg_pos hr_pos hδ hstep_bound hV_le_Dmax
        hframe' hloc_lip hF_cov t.1 t.2.1 t.2.2.1 t.2.2.2
        hdist.1 hdist.2.1 hdist.2.2.1 hdist.2.2.2.1 hdist.2.2.2.2.1 hdist.2.2.2.2.2
    · simp
  let allBad : Finset (Fin k → Fin M) := Finset.univ.biUnion badSet
  have hall_le : allBad.card ≤ k ^ 4 * (F.card * Ng ^ 2 * M ^ (k - 3)) := by
    calc allBad.card
        ≤ ∑ t ∈ (Finset.univ : Finset Tup4), (badSet t).card := Finset.card_biUnion_le
      _ ≤ ∑ _t ∈ (Finset.univ : Finset Tup4), (F.card * Ng ^ 2 * M ^ (k - 3)) :=
          Finset.sum_le_sum (fun t _ => hbad_card t)
      _ = Fintype.card Tup4 * (F.card * Ng ^ 2 * M ^ (k - 3)) := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      _ = k ^ 4 * (F.card * Ng ^ 2 * M ^ (k - 3)) := by
          have hT : Fintype.card Tup4 = k ^ 4 := by
            simp only [Tup4, Fintype.card_prod, Fintype.card_fin]; ring
          rw [hT]
  have hall_lt : allBad.card < (Finset.univ : Finset (Fin k → Fin M)).card := by
    have huniv : (Finset.univ : Finset (Fin k → Fin M)).card = M ^ k := by
      simp [Fintype.card_fun, Fintype.card_fin]
    rw [huniv]
    have hpow : M ^ 2 * M ^ (k - 3) = M ^ (k - 1) := by rw [← pow_add]; congr 1; omega
    have hpow2 : M * M ^ (k - 1) = M ^ k := by rw [← pow_succ']; congr 1; omega
    have hrew : k ^ 4 * (F.card * Ng ^ 2 * M ^ (k - 3)) =
        (k ^ 4 * F.card * A ^ 2) * M ^ (k - 1) := by
      have hNg2 : Ng ^ 2 = A ^ 2 * M ^ 2 := by dsimp [Ng]; ring
      rw [hNg2]
      calc k ^ 4 * (F.card * (A ^ 2 * M ^ 2) * M ^ (k - 3))
          = (k ^ 4 * F.card * A ^ 2) * (M ^ 2 * M ^ (k - 3)) := by ring
        _ = (k ^ 4 * F.card * A ^ 2) * M ^ (k - 1) := by rw [hpow]
    have hM_gt : k ^ 4 * F.card * A ^ 2 < M := Nat.lt_succ_self _
    have hpos : 0 < M ^ (k - 1) := pow_pos hM_pos _
    calc allBad.card ≤ (k ^ 4 * F.card * A ^ 2) * M ^ (k - 1) := hrew ▸ hall_le
      _ < M * M ^ (k - 1) := Nat.mul_lt_mul_of_pos_right hM_gt hpos
      _ = M ^ k := hpow2
  obtain ⟨a, _, ha_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hall_lt
  refine ⟨gridW a, hgridW_bound a, ?_⟩
  intro x i₀ i₁ i₂ i₃ h01 h02 h03 h12 h13 h23 htie
  apply ha_not
  rw [Finset.mem_biUnion]
  refine ⟨(i₀, i₁, i₂, i₃), Finset.mem_univ _, ?_⟩
  dsimp only [badSet]
  rw [if_pos ⟨h01, h02, h03, h12, h13, h23⟩, Finset.mem_filter]
  exact ⟨Finset.mem_univ _, x, htie⟩

end

end OMA.P_mo_375198_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2

theorem OMA.solution : OMA.R_mo_375198_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro S _ _ _ _ N e P J K r₀ hReach ε δ hε hδ
  obtain ⟨k, V, hk, hcov, hsep⟩ :=
    OMA.P_mo_375198_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2.exists_max_separated_net hReach.2.2.1 hε
  obtain ⟨w, hw_bound, hno4⟩ :=
    OMA.P_mo_375198_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2.exists_generic_weights hReach V hδ
  exact ⟨k, V, w, hk, hw_bound, hcov, hsep, hno4⟩
