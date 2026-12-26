import OMAStatements.S_mo_309920
import Mathlib

namespace OMA_Helpers

lemma banach {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X] (f : X → X)
    (h : ∀ p q, dist (f p) (f q) ≤ (1/2) * dist p q) : ∃! p, f p = p := by
  have hc : ContractingWith (1/2 : NNReal) f := by
    refine ⟨?_, LipschitzWith.of_dist_le_mul fun p q => ?_⟩
    · rw [← NNReal.coe_lt_coe]; norm_num
    · simpa using h p q
  exact ⟨hc.fixedPoint f, hc.fixedPoint_isFixedPt, fun y hy => hc.fixedPoint_unique hy⟩

lemma mixed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : E → ℝ)
    (hg : ContDiff ℝ 2 g) (hs : HasCompactSupport g) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z w a : E, |(g (z + a) - g z) - (g (w + a) - g w)| ≤ M * ‖a‖ * ‖z - w‖ := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (by norm_num)
  obtain ⟨C, hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport (hs.fderiv (𝕜 := ℝ)) h1 (by norm_num)
  have hd : Differentiable ℝ g := hg.differentiable (by norm_num)
  refine ⟨C, C.2, fun z w a => ?_⟩
  have key := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ) (s := Set.univ)
    (f := fun z => g (z + a) - g z) (f' := fun z => fderiv ℝ g (z + a) - fderiv ℝ g z)
    (C := C * ‖a‖) (x := w) (y := z) ?_ ?_ convex_univ trivial trivial
  · simpa using key
  · intro x _
    have := (hd (x + a)).hasFDerivAt.comp x ((hasFDerivAt_id x).add_const a)
    exact (this.sub (hd x).hasFDerivAt).hasFDerivWithinAt
  · intro x _
    have := hC.dist_le_mul (x + a) x
    simpa [dist_eq_norm] using this

section core
variable (G : ℝ → ℝ → ℝ → ℝ)
  (hM : ∀ x x' m c m' c', |(G x m c - G x m' c') - (G x' m c - G x' m' c')|
    ≤ (1/12) * max |m - m'| |c - c'| * |x - x'|)
  (h0 : ∀ x m c, 2 ≤ |x| → G x m c = 0)
include hM h0

lemma lipA (x m c m' c' : ℝ) : |G x m c - G x m' c'| ≤ (1/3) * max |m - m'| |c - c'| := by
  have hn : 0 ≤ max |m - m'| |c - c'| := le_max_of_le_left (abs_nonneg _)
  by_cases h : 2 ≤ |x|
  · rw [h0 _ _ _ h, h0 _ _ _ h]; simpa using hn
  · have h2 := hM x 2 m c m' c'
    rw [h0 2 m c (by norm_num), h0 2 m' c' (by norm_num)] at h2
    simp only [sub_zero] at h2
    have h3 : |x - 2| ≤ 4 := by
      have := abs_lt.1 (not_le.1 h)
      rw [abs_le]; constructor <;> linarith
    nlinarith

lemma exA (x s y : ℝ) : ∃! c, y = s * x + c + G x s c := by
  obtain ⟨c, hc, hu⟩ := banach (fun c => y - s * x - G x s c) (by
    intro p q
    have := lipA G hM h0 x s q s p
    simp only [sub_self, abs_zero, abs_nonneg, sup_of_le_right] at this
    rw [Real.dist_eq, Real.dist_eq, abs_sub_comm p q]
    have e : y - s * x - G x s p - (y - s * x - G x s q) = G x s q - G x s p := by ring
    rw [e]
    nlinarith [abs_nonneg (q - p)])
  have hc' : y - s * x - G x s c = c := hc
  refine ⟨c, by linarith, fun d hd => hu d ?_⟩
  have hd' : y = s * x + d + G x s d := hd
  show y - s * x - G x s d = d
  linarith

lemma exB' (x₁ x₂ y₁ y₂ : ℝ) (hx : x₁ ≠ x₂) (h1 : |x₁| ≤ 2) :
    ∃! p : ℝ × ℝ, y₁ = p.1 * x₁ + p.2 + G x₁ p.1 p.2 ∧ y₂ = p.1 * x₂ + p.2 + G x₂ p.1 p.2 := by
  have hd : x₁ - x₂ ≠ 0 := sub_ne_zero.2 hx
  let S : ℝ × ℝ → ℝ := fun p => ((y₁ - y₂) - (G x₁ p.1 p.2 - G x₂ p.1 p.2)) / (x₁ - x₂)
  have hS : ∀ p q, |S p - S q| ≤ (1/12) * dist p q := by
    intro p q
    have := hM x₁ x₂ q.1 q.2 p.1 p.2
    have e : S p - S q = ((G x₁ q.1 q.2 - G x₁ p.1 p.2) - (G x₂ q.1 q.2 - G x₂ p.1 p.2)) / (x₁ - x₂) := by
      simp only [S]; field_simp; ring
    rw [e, abs_div, div_le_iff₀ (abs_pos.2 hd), dist_comm, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    exact this
  have hiff : ∀ p : ℝ × ℝ, (S p, y₁ - x₁ * S p - G x₁ p.1 p.2) = p ↔
      (y₁ = p.1 * x₁ + p.2 + G x₁ p.1 p.2 ∧ y₂ = p.1 * x₂ + p.2 + G x₂ p.1 p.2) := by
    rintro ⟨m, c⟩
    have hs : S (m, c) = m ↔ (y₁ - y₂) - (G x₁ m c - G x₂ m c) = m * (x₁ - x₂) := by
      simp only [S]; rw [div_eq_iff hd]
    rw [Prod.mk.injEq, hs]
    constructor
    · rintro ⟨a, b⟩
      rw [hs.2 a] at b
      simp only at b ⊢
      constructor <;> linarith
    · rintro ⟨a, b⟩
      simp only at a b
      have a' : (y₁ - y₂) - (G x₁ m c - G x₂ m c) = m * (x₁ - x₂) := by linarith
      refine ⟨a', ?_⟩
      rw [hs.2 a']; simp only; linarith
  have := banach (fun p : ℝ × ℝ => (S p, y₁ - x₁ * S p - G x₁ p.1 p.2)) (by
    intro p q
    have a := hS p q
    have b := lipA G hM h0 x₁ p.1 p.2 q.1 q.2
    rw [← Real.dist_eq p.1, ← Real.dist_eq p.2, ← Prod.dist_eq] at b
    have hn : 0 ≤ dist p q := dist_nonneg
    have c : |x₁ * (S p - S q)| ≤ 2 * ((1/12) * dist p q) := by
      rw [abs_mul]; exact mul_le_mul h1 a (abs_nonneg _) (by norm_num)
    rw [Prod.dist_eq (x := (S p, _)), Real.dist_eq, Real.dist_eq]
    refine max_le (by simp only; linarith) ?_
    simp only
    rw [abs_le] at b c ⊢
    constructor <;> linarith [b.1, b.2, c.1, c.2])
  simpa only [hiff] using this

lemma exB (x₁ x₂ y₁ y₂ : ℝ) (hx : x₁ ≠ x₂) :
    ∃! p : ℝ × ℝ, y₁ = p.1 * x₁ + p.2 + G x₁ p.1 p.2 ∧ y₂ = p.1 * x₂ + p.2 + G x₂ p.1 p.2 := by
  by_cases h1 : |x₁| ≤ 2
  · exact exB' G hM h0 x₁ x₂ y₁ y₂ hx h1
  by_cases h2 : |x₂| ≤ 2
  · have := exB' G hM h0 x₂ x₁ y₂ y₁ hx.symm h2
    simpa only [and_comm] using this
  have hd : x₁ - x₂ ≠ 0 := sub_ne_zero.2 hx
  have e1 := fun m c => h0 x₁ m c (not_le.1 h1).le
  have e2 := fun m c => h0 x₂ m c (not_le.1 h2).le
  simp only [e1, e2, add_zero]
  refine ⟨((y₁ - y₂) / (x₁ - x₂), y₁ - (y₁ - y₂) / (x₁ - x₂) * x₁), ⟨by simp, ?_⟩, ?_⟩
  · simp only; field_simp; ring
  · rintro ⟨m, c⟩ ⟨a, b⟩
    simp only at a b
    have : m = (y₁ - y₂) / (x₁ - x₂) := by rw [eq_div_iff hd]; linarith
    rw [← this]
    ext <;> simp only
    linarith

lemma exC (hc : ∀ m c, Continuous fun x => G x m c) (m c m' c' : ℝ) (hm : m ≠ m') :
    ∃ x, m * x + c + G x m c = m' * x + c' + G x m' c' := by
  have hd : m - m' ≠ 0 := sub_ne_zero.2 hm
  set t := (c' - c) / (m - m') with ht
  have hN : 0 ≤ |t| := abs_nonneg t
  have a1 : (2:ℝ) ≤ |(|t| + 2)| := by rw [abs_of_nonneg (by linarith)]; linarith
  have a2 : (2:ℝ) ≤ |-(|t| + 2)| := by rwa [abs_neg]
  have hcont : Continuous fun x => x - t + (G x m c - G x m' c') / (m - m') :=
    (continuous_id.sub continuous_const).add (((hc m c).sub (hc m' c')).div_const _)
  obtain ⟨x, hx⟩ := mem_range_of_exists_le_of_exists_ge (c := (0:ℝ)) hcont
    ⟨-(|t| + 2), by simp only [h0 _ _ _ a2]; simp only [sub_self, zero_div]; linarith [neg_abs_le t]⟩
    ⟨|t| + 2, by simp only [h0 _ _ _ a1]; simp only [sub_self, zero_div]; linarith [le_abs_self t]⟩
  refine ⟨x, ?_⟩
  simp only [ht] at hx
  field_simp at hx
  linarith

open OMA.S_mo_309920 in
lemma plane (hc : ∀ m c, Continuous fun x => G x m c) :
    IsPlane (fun x m c => m * x + c + G x m c) := by
  constructor
  · rintro (⟨x, y⟩ | _ | s) (⟨x', y'⟩ | _ | s') hPQ
    · by_cases hx : x = x'
      · subst hx
        refine ⟨.inr (some x), ⟨rfl, rfl⟩, ?_⟩
        rintro (⟨m, c⟩ | _ | a) ⟨h, h'⟩
        · simp only [Inc] at h h'
          exact absurd (by rw [h, h']) hPQ
        · exact h.elim
        · simp only [Inc] at h; rw [h]
      · obtain ⟨p, hp, hu⟩ := exB G hM h0 x x' y y' hx
        refine ⟨.inl p, hp, ?_⟩
        rintro (q | _ | a) ⟨h, h'⟩
        · rw [hu q ⟨h, h'⟩]
        · exact h.elim
        · simp only [Inc] at h h'; exact absurd (h.trans h'.symm) hx
    · refine ⟨.inr (some x), ⟨rfl, trivial⟩, ?_⟩
      rintro (q | _ | a) ⟨h, h'⟩
      · exact h'.elim
      · exact h.elim
      · simp only [Inc] at h; rw [h]
    · obtain ⟨c, hp, hu⟩ := exA G hM h0 x s' y
      refine ⟨.inl (s', c), ⟨hp, rfl⟩, ?_⟩
      rintro (⟨m, d⟩ | _ | a) ⟨h, h'⟩
      · simp only [Inc] at h h'; subst h'; rw [hu d h]
      · exact h.elim
      · exact h'.elim
    · refine ⟨.inr (some x'), ⟨trivial, rfl⟩, ?_⟩
      rintro (q | _ | a) ⟨h, h'⟩
      · exact h.elim
      · exact h'.elim
      · simp only [Inc] at h'; rw [h']
    · exact absurd rfl hPQ
    · refine ⟨.inr none, ⟨trivial, trivial⟩, ?_⟩
      rintro (q | _ | a) ⟨h, h'⟩
      · exact h.elim
      · rfl
      · exact h'.elim
    · obtain ⟨c, hp, hu⟩ := exA G hM h0 x' s y'
      refine ⟨.inl (s, c), ⟨rfl, hp⟩, ?_⟩
      rintro (⟨m, d⟩ | _ | a) ⟨h, h'⟩
      · simp only [Inc] at h h'; subst h; rw [hu d h']
      · exact h'.elim
      · exact h.elim
    · refine ⟨.inr none, ⟨trivial, trivial⟩, ?_⟩
      rintro (q | _ | a) ⟨h, h'⟩
      · exact h'.elim
      · rfl
      · exact h.elim
    · refine ⟨.inr none, ⟨trivial, trivial⟩, ?_⟩
      rintro (q | _ | a) ⟨h, h'⟩
      · simp only [Inc] at h h'; exact absurd (by rw [h, h']) hPQ
      · rfl
      · exact h.elim
  · rintro (⟨m, c⟩ | _ | a) (⟨m', c'⟩ | _ | a') hlk
    · by_cases hm : m = m'
      · subst hm
        refine ⟨.inr (some m), ⟨rfl, rfl⟩, ?_⟩
        rintro (⟨x, y⟩ | _ | s) ⟨h, h'⟩
        · have e : c = c' := (exA G hM h0 x m y).unique h h'
          exact absurd (by rw [e]) hlk
        · exact h.elim
        · simp only [Inc] at h; rw [h]
      · obtain ⟨x, hx⟩ := exC G hM h0 hc m c m' c' hm
        refine ⟨.inl (x, m * x + c + G x m c), ⟨rfl, hx⟩, ?_⟩
        rintro (⟨z, y⟩ | _ | s) ⟨h, h'⟩
        · simp only [Inc] at h h'
          by_cases hz : z = x
          · subst hz; rw [h]
          · have := (exB G hM h0 z x y (m * x + c + G x m c) hz).unique
              (y₁ := (m, c)) (y₂ := (m', c')) ⟨h, rfl⟩ ⟨h', hx⟩
            exact absurd (by rw [this]) hlk
        · exact h.elim
        · simp only [Inc] at h h'; exact absurd (h.symm.trans h') hm
    · refine ⟨.inr (some m), ⟨rfl, trivial⟩, ?_⟩
      rintro (⟨x, y⟩ | _ | s) ⟨h, h'⟩
      · exact h'.elim
      · exact h.elim
      · simp only [Inc] at h; rw [h]
    · refine ⟨.inl (a', m * a' + c + G a' m c), ⟨rfl, rfl⟩, ?_⟩
      rintro (⟨x, y⟩ | _ | s) ⟨h, h'⟩
      · simp only [Inc] at h h'; subst h'; rw [h]
      · exact h.elim
      · exact h'.elim
    · refine ⟨.inr (some m'), ⟨trivial, rfl⟩, ?_⟩
      rintro (⟨x, y⟩ | _ | s) ⟨h, h'⟩
      · exact h.elim
      · exact h'.elim
      · simp only [Inc] at h'; rw [h']
    · exact absurd rfl hlk
    · refine ⟨.inr none, ⟨trivial, trivial⟩, ?_⟩
      rintro (⟨x, y⟩ | _ | s) ⟨h, h'⟩
      · exact h.elim
      · rfl
      · exact h'.elim
    · refine ⟨.inl (a, m' * a + c' + G a m' c'), ⟨rfl, rfl⟩, ?_⟩
      rintro (⟨x, y⟩ | _ | s) ⟨h, h'⟩
      · simp only [Inc] at h h'; subst h; rw [h']
      · exact h'.elim
      · exact h.elim
    · refine ⟨.inr none, ⟨trivial, trivial⟩, ?_⟩
      rintro (⟨x, y⟩ | _ | s) ⟨h, h'⟩
      · exact h'.elim
      · rfl
      · exact h.elim
    · refine ⟨.inr none, ⟨trivial, trivial⟩, ?_⟩
      rintro (⟨x, y⟩ | _ | s) ⟨h, h'⟩
      · simp only [Inc] at h h'; exact absurd (by rw [← h, ← h']) hlk
      · rfl
      · exact h.elim
end core

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_309920.main := by
  intro ψ hψ
  let χ : ContDiffBump (0 : ℝ × ℝ × ℝ × ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  let g : ℝ × ℝ × ℝ × ℝ → ℝ := fun z =>
    χ z * (z.2.1 ^ 2 * ψ (z.1 * z.2.1) z.2.2.1 (z.1 * z.2.2.2))
  have hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g := by
    have h1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun z : ℝ × ℝ × ℝ × ℝ => (z.1 * z.2.1, z.2.2.1, z.1 * z.2.2.2)) := by fun_prop
    have h2 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z : ℝ × ℝ × ℝ × ℝ => z.2.1 ^ 2) := by
      fun_prop
    exact χ.contDiff.mul (h2.mul (hψ.comp h1))
  have hs : HasCompactSupport g := χ.hasCompactSupport.mul_right
  have hz : ∀ z, 2 ≤ ‖z‖ → g z = 0 := by
    intro z h
    have : χ z = 0 := χ.zero_of_le_dist (by simpa using h)
    simp only [g, this, zero_mul]
  obtain ⟨M, hM0, hM⟩ := mixed g (by exact_mod_cast contDiff_infty.1 hg 2) hs
  have hpos : 0 < 12 * (M + 1) := by linarith
  set ε : ℝ := 1 / (12 * (M + 1)) with hε
  have hε0 : 0 < ε := by positivity
  have hεM : ε * M ≤ 1 / 12 := by
    rw [hε, div_mul_eq_mul_div, div_le_div_iff₀ hpos (by norm_num)]; linarith
  have hε1 : ε ≤ 1 := by
    rw [hε, div_le_one hpos]; linarith
  have hG : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun z : ℝ × ℝ × ℝ => ε * g (ε, z.1, z.2.1, z.2.2)) :=
    contDiff_const.mul (hg.comp (by fun_prop))
  refine ⟨ε, hε0, fun x m c => ε * g (ε, x, m, c), hG, ?_, ?_, ?_⟩
  · refine HasCompactSupport.intro (isCompact_closedBall (0 : ℝ × ℝ × ℝ) 2) fun z h => ?_
    have h' : 2 < ‖z‖ := by simpa using h
    have : 2 ≤ ‖((ε, z.1, z.2.1, z.2.2) : ℝ × ℝ × ℝ × ℝ)‖ := h'.le.trans (norm_snd_le (ε, z))
    simp only [hz _ this, mul_zero]
  · refine plane _ ?_ ?_ ?_
    · intro x x' m c m' c'
      have h := hM (ε, x, m', c') (ε, x', m', c') (0, 0, m - m', c - c')
      simp only [Prod.mk_add_mk, Prod.mk_sub_mk, add_zero, add_sub_cancel, sub_self] at h
      have n1 : ‖((0, 0, m - m', c - c') : ℝ × ℝ × ℝ × ℝ)‖ = max |m - m'| |c - c'| := by
        simp [Prod.norm_def]
      have n2 : ‖((0, x - x', 0) : ℝ × ℝ × ℝ × ℝ)‖ = |x - x'| := by
        simp [Prod.norm_def]
      rw [n1, n2] at h
      rw [← mul_sub, ← mul_sub, ← mul_sub, abs_mul, abs_of_pos hε0]
      have hn : 0 ≤ max |m - m'| |c - c'| * |x - x'| :=
        mul_nonneg (le_max_of_le_left (abs_nonneg _)) (abs_nonneg _)
      calc _ ≤ ε * (M * max |m - m'| |c - c'| * |x - x'|) := mul_le_mul_of_nonneg_left h hε0.le
        _ = (ε * M) * (max |m - m'| |c - c'| * |x - x'|) := by ring
        _ ≤ (1/12) * (max |m - m'| |c - c'| * |x - x'|) := mul_le_mul_of_nonneg_right hεM hn
        _ = _ := by ring
    · intro x m c h
      have : 2 ≤ ‖((ε, x, m, c) : ℝ × ℝ × ℝ × ℝ)‖ :=
        h.trans ((norm_fst_le (x, m, c)).trans (norm_snd_le (ε, x, m, c)))
      simp only [hz _ this, mul_zero]
    · intro m c
      exact hG.continuous.comp (by fun_prop : Continuous fun x : ℝ => (x, m, c))
  · intro x m c hx hm hc
    have h1 : χ (ε, x / ε, m, c / ε) = 1 := by
      apply χ.one_of_mem_closedBall
      have a1 : |x / ε| ≤ 1 := by rw [abs_div, abs_of_pos hε0, div_le_one hε0]; exact hx
      have a2 : |c / ε| ≤ 1 := by rw [abs_div, abs_of_pos hε0, div_le_one hε0]; exact hc
      have a3 : |ε| ≤ 1 := by rwa [abs_of_pos hε0]
      rw [mem_closedBall_zero_iff]
      simp only [Prod.norm_def, Real.norm_eq_abs]
      exact max_le a3 (max_le a1 (max_le hm a2))
    simp only [g, h1, mul_div_cancel₀ _ hε0.ne']
    field_simp
